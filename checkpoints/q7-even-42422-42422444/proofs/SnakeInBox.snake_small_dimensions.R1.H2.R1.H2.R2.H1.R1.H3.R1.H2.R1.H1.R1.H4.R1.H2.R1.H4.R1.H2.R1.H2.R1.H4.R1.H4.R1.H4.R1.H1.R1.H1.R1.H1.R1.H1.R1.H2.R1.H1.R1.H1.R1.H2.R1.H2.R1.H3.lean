import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s21502 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 688182) (lf 286725) (lf 286725)) (node (lf 136352328261784) (lf 1144019866924777536) (lf 136352328261784) (lf 136352328261784)) (node (lf 15369789635) (lf 936849886690279432) (lf 15369789635) (lf 15369789635)) (lf 3441009)) (node (node (lf 1207006483456303108) (lf 14630600794) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 97926090784102505085681668) (lf 7114244180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676941) (lf 101166882144304) (lf 15906676941) (lf 15906676941)) (lf 15301959780)) (node (node (lf 84122774184073) (lf 1008900881645305900) (lf 84122774184073) (lf 84122774184073)) (node (lf 113813212455107) (lf 1130496974085505032) (lf 113813212455107) (lf 113813212455107)) (node (lf 141303956300009) (lf 8560226106682844512324) (lf 141303956300009) (lf 141303956300009)) (lf 119856096428122)) (node (node (lf 58827831877675) (lf 864793387331960886) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308434414017740820) (lf 1103490771766001706) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195149) (lf 774704903452196892))) (node (node (node (lf 1335443) (lf 136351925076026) (lf 1335443) (lf 1335443)) (node (lf 9224218816401005428890) (lf 8486421118188385828936) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229124) (lf 738675010679635980) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391869)) (node (node (lf 1695889) (lf 17046683754) (lf 1695889) (lf 1695889)) (node (lf 1468229558448218178) (lf 1144039658134208596) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 958547) (lf 882795697253416996) (lf 958547) (lf 958547)) (lf 1035922481624170540)) (node (node (lf 1286173) (lf 105558753935412) (lf 1286173) (lf 1286173)) (node (lf 114912724082885) (lf 1103478675124649996) (lf 114912724082885) (lf 114912724082885)) (lf 2056379) (lf 94568200896536)) (node (node (lf 97318390292645) (lf 112157300195382) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120868889) (lf 114361558327376) (lf 8120868889) (lf 8120868889)) (lf 3375413) (lf 1008892084881096732))) (node (node (node (lf 11074084997) (lf 125357748158536) (lf 11074084997) (lf 11074084997)) (node (lf 139650863194286) (lf 8486511190180933402696) (lf 139650863194286) (lf 139650863194286)) (node (lf 1108013067185733798) (lf 1044936278015803404) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 83571944095768)) (node (node (lf 10403094675) (lf 94565113970732) (lf 10403094675) (lf 10403094675)) (node (lf 57729796874311) (lf 136347495776342) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023635) (lf 7453277332776530870314) (lf 2023635) (lf 2023635)) (lf 139647037456436)) (node (node (lf 2885984291) (lf 112157300195380) (lf 2885984291) (lf 2885984291)) (node (lf 14027448523) (lf 134701986791472) (lf 14027448523) (lf 14027448523)) (lf 1810621) (lf 83568655499288)) (node (node (lf 12819243183) (lf 1035947767908483126) (lf 12819243183) (lf 12819243183)) (node (lf 9224371956933029609626) (lf 675616919046422536) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3547567) (lf 11543167020))) (node (node (node (lf 145140366901257) (lf 15033172052) (lf 145140366901257) (lf 145140366901257)) (node (lf 13356277955) (lf 1008918473160179788) (lf 13356277955) (lf 13356277955)) (node (lf 1117020816129425608) (lf 7674593213570546450452) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1138742)) (node (node (lf 46732801122309) (lf 9150503889449974857772) (lf 46732801122309) (lf 46732801122309)) (node (lf 128106595147973) (lf 1144037459111002208) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523817079) (lf 936856486981271620) (lf 8523817079) (lf 8523817079)) (lf 109960223162440)) (node (node (lf 10773348923200854310916) (lf 139646433148980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 123709085556881) (lf 1103478676735262756) (lf 123709085556881) (lf 123709085556881)) (lf 17249018081) (lf 9150593950447406153752)) (node (node (lf 3959857203) (lf 102261695610938) (lf 3959857203) (lf 3959857203)) (node (lf 139652943790286) (lf 882790198487318536) (lf 139652943790286) (lf 139652943790286)) (lf 3359067) (lf 12885426228)))) (node (node (node (node (lf 1106053) (lf 15301640246) (lf 1106053) (lf 1106053)) (node (lf 1414197357163462698) (lf 1116998268757917760) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1876069) (lf 7305793433487435923464) (lf 1876069) (lf 1876069)) (lf 3391859)) (node (node (lf 112710479126669) (lf 126458870415456) (lf 112710479126669) (lf 112710479126669)) (node (lf 125907571876035) (lf 1026940568519524436) (lf 125907571876035) (lf 125907571876035)) (node (lf 876647) (lf 108864000409670) (lf 876647) (lf 876647)) (lf 16644104312)) (node (node (lf 828746454143238280) (lf 1035922479409578028) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8043708269824413548682) (lf 134702523547656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1153058410315284712) (lf 1117015861950873696)) (node (node (lf 102816082649251) (lf 900825483422728246) (lf 102816082649251) (lf 102816082649251)) (node (lf 5839167513) (lf 882802292242808880) (lf 5839167513) (lf 5839167513)) (lf 3244321) (lf 1026906483658752028))) (node (node (node (lf 1089541) (lf 12885606464) (lf 1089541) (lf 1089541)) (node (lf 12685107357) (lf 1008916274136907848) (lf 12685107357) (lf 12685107357)) (node (lf 9003074085041038983332) (lf 104463940550668) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506557)) (node (node (lf 1695879) (lf 94563637559340) (lf 1695879) (lf 1695879)) (node (lf 127007486189767) (lf 139646433312852) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007699) (lf 936856484968005700) (lf 1007699) (lf 1007699)) (lf 1144008872681259052)) (node (node (lf 990878240020267148) (lf 105560230330420) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121510062301381) (lf 1103472078591655956) (lf 121510062301381) (lf 121510062301381)) (lf 2056429) (lf 10201235480)) (node (node (lf 130304007577765) (lf 119852807913526) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120770585) (lf 134705745215592) (lf 8120770585) (lf 8120770585)) (lf 3506485) (lf 1116978477548601372))) (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (node (lf 106115691421881) (lf 8486529204579442917448) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121032807) (lf 891795199524126740) (lf 8121032807) (lf 8121032807)) (lf 10470088732)) (node (node (lf 12013723795) (lf 864785692092792876) (lf 12013723795) (lf 12013723795)) (node (lf 57729259986953) (lf 9150593986731289870426) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056371) (lf 882806693846089776) (lf 2056371) (lf 2056371)) (lf 9060401206)) (node (node (lf 12013838499) (lf 119852807913524) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 134703463186502) (lf 14966972619) (lf 14966972619)) (lf 141304358953183) (lf 900803493995544600)) (node (node (lf 1450033) (lf 1026943867054456886) (lf 1450033) (lf 1450033)) (node (lf 14832853197) (lf 6493884492663606050824) (lf 14832853197) (lf 14832853197)) (lf 3342661) (lf 112161729380396))) (node (node (node (lf 684626317392527492) (lf 16643981396) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 13624729795) (lf 1008918473831350348) (lf 13624729795) (lf 13624729795)) (node (lf 109412288167125515646877738) (lf 891813891221798932) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 13422878792)) (node (node (lf 83572884127876) (lf 1035922479140995116) (lf 83572884127876) (lf 83572884127876)) (node (lf 128106595147913) (lf 9372063007504822370404) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523800679) (lf 122059079745606) (lf 8523800679) (lf 8523800679)) (lf 109960491778120)) (node (node (lf 125355869642914) (lf 1117012562409111604) (lf 125355869642914) (lf 125355869642914)) (node (lf 1008921229322190992) (lf 1103489671851704356) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162371) (lf 105563585773596)) (node (node (lf 12550824083) (lf 8412697184591615311930) (lf 12550824083) (lf 12550824083)) (node (lf 141302345490641) (lf 828753600028393480) (lf 141302345490641) (lf 141302345490641)) (lf 3490139) (lf 704564)))) (node (node (node (node (lf 1597573) (lf 17046683702) (lf 1597573) (lf 1597573)) (node (lf 105016045559963) (lf 1008911876761583680) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076771388835266596) (lf 7674737322161552801800) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408249)) (node (node (lf 112711552966797) (lf 126459138850916) (lf 112711552966797) (lf 112711552966797)) (node (lf 125907571875973) (lf 1026943867054456916) (lf 125907571875973) (lf 125907571875973)) (node (lf 892977) (lf 14899724438) (lf 892977) (lf 892977)) (lf 94567060111404)) (node (node (lf 101165338640520) (lf 102258474139700) (lf 101165338640520) (lf 101165338640520)) (node (lf 1679437) (lf 1130511267736879112) (lf 1679437) (lf 1679437)) (lf 1153058410180968632) (lf 136348770959466)) (node (node (lf 837765199679471754) (lf 918844280247222326) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8120885321) (lf 936845487368699952) (lf 8120885321) (lf 8120885321)) (lf 3227943) (lf 85767678771228))) (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (node (lf 864795044787617948) (lf 1144024264971288648) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047274535) (lf 936833394284298252) (lf 7047274535) (lf 7047274535)) (lf 3408255)) (node (node (lf 11879456909) (lf 94565113954348) (lf 11879456909) (lf 11879456909)) (node (lf 1035941177416278150) (lf 1117012562409111638) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 679987) (lf 7674638258362913259556) (lf 679987) (lf 679987)) (lf 9060384820)) (node (node (lf 990895282651824268) (lf 109956934729780) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 121509793800333) (lf 138001058529300) (lf 121509793800333) (lf 121509793800333)) (lf 2105581) (lf 126454038577176)) (node (node (lf 6936768500368374268044) (lf 136347495596086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 190223699632202) (lf 1130531062973005892) (lf 190223699632202) (lf 190223699632202)) (lf 3359035) (lf 1035913683047989276))) (node (node (node (lf 1122439) (lf 123158993305676) (lf 1122439) (lf 1122439)) (node (lf 141300197695665) (lf 9371981927318366765128) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500738633) (lf 765696608980779028) (lf 66527500738633) (lf 66527500738633)) (lf 85771235786780)) (node (node (lf 7748434236364146507923) (lf 900814489111822380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7047028805) (lf 1035947768177016922) (lf 7047028805) (lf 7047028805)) (node (lf 9224480056518695862450) (lf 891817191635730480) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 123154631229494)) (node (node (lf 15235080355) (lf 7114227764) (lf 15235080355) (lf 15235080355)) (node (lf 6510223437) (lf 137999850618918) (lf 6510223437) (lf 6510223437)) (lf 1153061709118619870) (lf 1008889885857841176)) (node (node (lf 106114751766673) (lf 126450951569462) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832738461) (lf 738672811387944968) (lf 14832738461) (lf 14832738461)) (lf 3293511) (lf 123156845821996))) (node (node (node (lf 900803498022609030) (lf 15301640278) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15235375299) (lf 1035940071595622476) (lf 15235375299) (lf 15235375299)) (node (lf 7315742797) (lf 7674737328758622568468) (lf 7315742797) (lf 7315742797)) (lf 1106004)) (node (node (lf 83573018345606) (lf 1008900880974135340) (lf 83573018345606) (lf 83573018345606)) (node (lf 128107132035209) (lf 1144050653250650218) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798647) (lf 1044949475108126800) (lf 7986798647) (lf 7986798647)) (lf 9060401236)) (node (node (lf 161635054706722) (lf 1117015860944044084) (lf 161635054706722) (lf 161635054706722)) (node (lf 6107603027) (lf 1103509463061299236) (lf 6107603027) (lf 6107603027)) (lf 3318163) (lf 10469687324)) (node (node (lf 1387172460461703204) (lf 900825484228100160) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 140752589668560) (lf 828759097586614280) (lf 140752589668560) (lf 140752589668560)) (lf 3424613) (lf 15435874356)))) (node (node (node (node (lf 1597575) (lf 123157785346106) (lf 1597575) (lf 1597575)) (node (lf 102816351084699) (lf 1035933474525855808) (lf 102816351084699) (lf 102816351084699)) (node (lf 125909316706469) (lf 675621317361434636) (lf 125909316706469) (lf 125909316706469)) (lf 3539321)) (node (node (lf 7527046286980775231620) (lf 15435907174) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8412634141899923931268) (lf 1144037459110920276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726385) (lf 1044942875756658756) (lf 7315726385) (lf 7315726385)) (lf 94567060373548)) (node (node (lf 120409073885339) (lf 119852807667764) (lf 120409073885339) (lf 120409073885339)) (node (lf 44535388872717) (lf 1130517864806744072) (lf 44535388872717) (lf 44535388872717)) (lf 1007707) (lf 702645110525100056)) (node (node (lf 24741897609229) (lf 1144024264971190326) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120967253) (lf 134703329247300) (lf 8120967253) (lf 8120967253)) (lf 3457325) (lf 918820093004709916))) (node (node (node (lf 2483200005) (lf 112163608428616) (lf 2483200005) (lf 2483200005)) (node (lf 140200551866543) (lf 1117002666804428872) (lf 140200551866543) (lf 140200551866543)) (node (lf 1108013067185963206) (lf 7453277316283856453644) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 10201653272)) (node (node (lf 14027202705) (lf 918828887084285996) (lf 14027202705) (lf 14027202705)) (node (lf 4899528773) (lf 1117015860944044118) (lf 4899528773) (lf 4899528773)) (node (lf 2007251) (lf 7674728330355460833316) (lf 2007251) (lf 2007251)) (lf 123154631229492)) (node (node (lf 6510092313) (lf 1144024264971190324) (lf 6510092313) (lf 6510092313)) (node (lf 8707800064226900869260) (lf 1103509461987557396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007261) (lf 7379472332187444281368)) (node (node (lf 8707709974640019669132) (lf 7114244150) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610245001371) (lf 1103496271471706186) (lf 122610245001371) (lf 122610245001371)) (lf 3375425) (lf 981870487788011548))) (node (node (node (lf 1122313) (lf 136353133035596) (lf 1122313) (lf 1122313)) (node (lf 1153027620096901296) (lf 1035940071327039564) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 136904835915977) (lf 891797398547382292) (lf 136904835915977) (lf 136904835915977)) (lf 11543863340)) (node (node (lf 29139004497941) (lf 918828887621337132) (lf 29139004497941) (lf 29139004497941)) (node (lf 5436416009) (lf 1026943867457142880) (lf 5436416009) (lf 5436416009)) (node (lf 958517) (lf 114361961480272) (lf 958517) (lf 958517)) (lf 139647305891894)) (node (node (lf 29140078338083) (lf 123151745466420) (lf 29140078338083) (lf 29140078338083)) (node (lf 123709085573325) (lf 138001998102598) (lf 123709085573325) (lf 123709085573325)) (lf 1148555360443547838) (lf 1008889885857857560)) (node (node (lf 105564995960976) (lf 8043699252721969889338) (lf 105564995960976) (lf 105564995960976)) (node (lf 140202699612367) (lf 891795198718820360) (lf 140202699612367) (lf 140202699612367)) (lf 3342673) (lf 136350985551916))) (node (node (node (lf 1663115) (lf 17046683734) (lf 1663115) (lf 1663115)) (node (lf 46734412161093) (lf 9372062994310682837068) (lf 46734412161093) (lf 46734412161093)) (node (lf 892973) (lf 882795696984981540) (lf 892973) (lf 892973)) (lf 14630871130)) (node (node (lf 1677893641) (lf 8486484153190006341676) (lf 1677893641) (lf 1677893641)) (node (lf 1044949476249747592) (lf 134700241846280) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17114783975) (lf 936857586895552582) (lf 17114783975) (lf 17114783975)) (lf 9329000532)) (node (node (lf 126455045701766) (lf 1144039658134208564) (lf 126455045701766) (lf 126455045701766)) (node (lf 119860928987282) (lf 1103496269055787046) (lf 119860928987282) (lf 119860928987282)) (lf 3178761) (lf 126454307012636)) (node (node (lf 1396180759362289702) (lf 1008911876090396736) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 7181475939) (lf 8560081958509419560968) (lf 7181475939) (lf 7181475939)) (lf 3359083) (lf 12482723894))))) (node (node (node (node (node (lf 548869) (lf 704566) (lf 548869) (lf 548869)) (node (lf 16644513944) (lf 981890277923536960) (lf 16644513944) (lf 16644513944)) (node (lf 15369789603) (lf 122058139828232) (lf 15369789603) (lf 15369789603)) (lf 3457393)) (node (node (lf 1207006484530044932) (lf 136354072559706) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 97926681079912863791333380) (lf 136347495612500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676909) (lf 891809493309505584) (lf 15906676909) (lf 15906676909)) (lf 15436144742)) (node (node (lf 101715094462613) (lf 9150593961442522431532) (lf 101715094462613) (lf 101715094462613)) (node (lf 120410416455883) (lf 1103478674856214536) (lf 120410416455883) (lf 120410416455883)) (node (lf 141303956299961) (lf 999913479773749318) (lf 141303956299961) (lf 141303956299961)) (lf 1035951068658057312)) (node (node (lf 1342130966025822242) (lf 918836583665713206) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 6510272597) (lf 1103509463463952426) (lf 6510272597) (lf 6510272597)) (lf 3244301) (lf 8412490002516081475612))) (node (node (node (lf 1597587) (lf 139650460008506) (lf 1597587) (lf 1597587)) (node (lf 9224227823600260169882) (lf 9150503904843137646664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229092) (lf 747682209934393356) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3416479)) (node (node (lf 1433739) (lf 139654620758136) (lf 1433739) (lf 1433739)) (node (lf 1468229559387750471) (lf 126450951569492) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 974947) (lf 101166211088422) (lf 974947) (lf 974947)) (lf 94567060553772)) (node (node (lf 1946329101) (lf 105558888153140) (lf 1946329101) (lf 1946329101)) (node (lf 114912724082829) (lf 1103490769752735756) (lf 114912724082829) (lf 114912724082829)) (lf 1007725) (lf 10200973336)) (node (node (lf 97318390292621) (lf 1117004865827602486) (lf 97318390292621) (lf 97318390292621)) (node (lf 8120967241) (lf 134705745166440) (lf 8120967241) (lf 8120967241)) (lf 3391797) (lf 1026906483659014172))) (node (node (node (lf 13221568645) (lf 126457259802696) (lf 13221568645) (lf 13221568645)) (node (lf 139650796044462) (lf 1008916274808094792) (lf 139650796044462) (lf 139650796044462)) (node (lf 1108012517094375590) (lf 8560172032700990390284) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 83572212531224)) (node (node (lf 12013707411) (lf 1116987273641377836) (lf 12013707411) (lf 12013707411)) (node (lf 44535120453641) (lf 139646433312854) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023603) (lf 104465954062378) (lf 2023603) (lf 2023603)) (lf 139647305891892)) (node (node (lf 2886000675) (lf 1117004865827602484) (lf 2886000675) (lf 2886000675)) (node (lf 14027448519) (lf 16443179158) (lf 14027448519) (lf 14027448519)) (lf 9445858999802391134396) (lf 1026904284635496472)) (node (node (lf 11745452199) (lf 119853881704502) (lf 11745452199) (lf 11745452199)) (node (lf 9224362949183415074970) (lf 693631317555904520) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178821) (lf 102266124582956))) (node (node (node (lf 84122371432581) (lf 15301640276) (lf 84122371432581) (lf 84122371432581)) (node (lf 13624713411) (lf 112157300277324) (lf 13624713411) (lf 13624713411)) (node (lf 136355080093896) (lf 828759098391920660) (lf 136355080093896) (lf 136355080093896)) (lf 12483387450)) (node (node (lf 86321931657349) (lf 94563772039212) (lf 86321931657349) (lf 86321931657349)) (node (lf 110514274869385) (lf 9372063005305799114848) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121147495) (lf 122058945527876) (lf 8121147495) (lf 8121147495)) (lf 109960223178824)) (node (node (lf 125905692565667) (lf 1008926169741606964) (lf 125905692565667) (lf 125905692565667)) (node (lf 123709085524113) (lf 792723702625468452) (lf 123709085524113) (lf 123709085524113)) (lf 17249018049) (lf 94568469331996)) (node (node (lf 3557187603) (lf 1116994970223018042) (lf 3557187603) (lf 3557187603)) (node (lf 1843297) (lf 891797397742075912) (lf 1843297) (lf 1843297)) (lf 3391835) (lf 13422362676)))) (node (node (node (node (lf 1138821) (lf 15435874358) (lf 1138821) (lf 1138821)) (node (lf 172631513325618) (lf 8412697187890150195264) (lf 172631513325618) (lf 172631513325618)) (node (lf 57731139018789) (lf 7453367386077380771848) (lf 57731139018789) (lf 57731139018789)) (lf 3424627)) (node (node (lf 95118293049477) (lf 15033253984) (lf 95118293049477) (lf 95118293049477)) (node (lf 125907840311491) (lf 119853881704532) (lf 125907840311491) (lf 125907840311491)) (node (lf 1040491) (lf 114361558548560) (lf 1040491) (lf 1040491)) (lf 16644137080)) (node (node (lf 84122707067016) (lf 1116987273641803820) (lf 84122707067016) (lf 84122707067016)) (node (lf 927853687049044106) (lf 138001058430984) (lf 927853687049044106) (lf 927853687049044106)) (lf 9445854497302812360888) (lf 1144037459715145824)) (node (node (lf 6862972516324592599178) (lf 105558888153142) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510272585) (lf 1103490772168654896) (lf 6510272585) (lf 6510272585)) (lf 3195173) (lf 1116978477548339228))) (node (node (node (lf 872488965) (lf 119859653066816) (lf 872488965) (lf 872488965)) (node (lf 12953559213) (lf 1026930672914825288) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 882790198755753996) (lf 1892455) (lf 1892455)) (lf 3539325)) (node (node (lf 1695919) (lf 94563771777068) (lf 1695919) (lf 1695919)) (node (lf 927851487757353094) (lf 1144050653250650196) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007667) (lf 936857584479633478) (lf 1007667) (lf 1007667)) (lf 105562444922932)) (node (node (lf 990895282651873428) (lf 1116998268757737524) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 130306155323589) (lf 1103473178103300116) (lf 130306155323589) (lf 130306155323589)) (lf 2056413) (lf 10201251864)) (node (node (lf 130304007577741) (lf 123151745450038) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794139) (lf 1103490773510832196) (lf 1794139) (lf 1794139)) (lf 3522869) (lf 1144000075715477532))) (node (node (node (lf 11074183301) (lf 13690896460) (lf 11074183301) (lf 11074183301)) (node (lf 106115691389105) (lf 9150611991234194735176) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274569) (lf 936831195797913620) (lf 7047274569) (lf 7047274569)) (lf 10470121500)) (node (node (lf 14161207443) (lf 8043645201829859950636) (lf 14161207443) (lf 14161207443)) (node (lf 5436416069) (lf 9371954915616207143002) (lf 5436416069) (lf 5436416069)) (node (lf 1859795) (lf 891813893100847152) (lf 1859795) (lf 1859795)) (lf 9328836662)) (node (node (lf 15235063971) (lf 123151745450036) (lf 15235063971) (lf 15235063971)) (node (lf 14966972615) (lf 138002266505290) (lf 14966972615) (lf 14966972615)) (lf 141304358953151) (lf 900803494129762328)) (node (node (lf 4362477613) (lf 123152416636982) (lf 4362477613) (lf 4362477613)) (node (lf 14832853149) (lf 675621317092999176) (lf 14832853149) (lf 14832853149)) (lf 3162439) (lf 11543412780))) (node (node (node (lf 7379382255801213173892) (lf 17046683732) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 14161600707) (lf 9150593979034708475980) (lf 14161600707) (lf 14161600707)) (node (lf 1941613) (lf 936849887495585812) (lf 1941613) (lf 1941613)) (lf 13422911560)) (node (node (lf 85771907383428) (lf 94565114216492) (lf 85771907383428) (lf 85771907383428)) (node (lf 128107132035269) (lf 1117019159479009382) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523800663) (lf 1044943977549987910) (lf 8523800663) (lf 8523800663)) (lf 112159514853452)) (node (node (lf 125355399856260) (lf 1144034160575987764) (lf 125355399856260) (lf 125355399856260)) (node (lf 1008921229322158224) (lf 1103490771363348516) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3187075) (lf 109961632350236)) (node (node (lf 102266595197074) (lf 981886980462428218) (lf 102266595197074) (lf 102266595197074)) (node (lf 123709958095056) (lf 7305658325498614562824) (lf 123709958095056) (lf 123709958095056)) (lf 3514795) (lf 14630469684)))) (node (node (node (node (lf 1138823) (lf 105565599039546) (lf 1138823) (lf 1138823)) (node (lf 105015911276715) (lf 9150593972437638709312) (lf 105015911276715) (lf 105015911276715)) (node (lf 107598678076773038304034852) (lf 8560181037701221892104) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424633)) (node (node (lf 6346382602072256233604) (lf 15301689444) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 125907840311429) (lf 1035951066443415636) (lf 125907840311429) (lf 125907840311429)) (node (lf 860241) (lf 127556100735080) (lf 860241) (lf 860241)) (lf 94567328546860)) (node (node (lf 101165338624136) (lf 109955995058228) (lf 101165338624136) (lf 101165338624136)) (node (lf 44535388921925) (lf 1103490769484300296) (lf 44535388921925) (lf 44535388921925)) (lf 2056315) (lf 85772107743256)) (node (node (lf 1417261) (lf 109956800512054) (lf 1417261) (lf 1417261)) (node (lf 5839069209) (lf 1103496269726875696) (lf 5839069209) (lf 5839069209)) (lf 3309863) (lf 1116978477548355612))) (node (node (node (lf 1409392645) (lf 12885770304) (lf 1409392645) (lf 1409392645)) (node (lf 106115691405487) (lf 981894675970048072) (lf 106115691405487) (lf 106115691405487)) (node (lf 6912794663) (lf 7453223273088327909388) (lf 6912794663) (lf 6912794663)) (lf 3539327)) (node (node (lf 14026940557) (lf 1116987273641361452) (lf 14026940557) (lf 14026940557)) (node (lf 1035941177349128326) (lf 1144034160575987798) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 111830139851395718072385586) (lf 936849888569327652) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9328820276)) (node (node (lf 4362313753) (lf 981894675969933364) (lf 4362313753) (lf 4362313753)) (node (lf 130305886822541) (lf 936830094205911060) (lf 130305886822541) (lf 130305886822541)) (lf 2105565) (lf 10201415704)) (node (node (lf 8707709976289488486564) (lf 139646433132598) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1558312547387064394) (lf 1103496271203270726) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3391803) (lf 85769021210652))) (node (node (node (lf 1237127) (lf 125358016593996) (lf 1237127) (lf 1237127)) (node (lf 9445602264933595545776) (lf 1144024264971468872) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121032777) (lf 101165405732884) (lf 8121032777) (lf 8121032777)) (lf 1035913685531148316)) (node (node (lf 1220629) (lf 900814489246040108) (lf 1220629) (lf 1220629)) (node (lf 4899512329) (lf 9371981937213971415130) (lf 4899512329) (lf 4899512329)) (node (lf 991349) (lf 122058542809136) (lf 991349) (lf 991349)) (lf 126453166161974)) (node (node (lf 12013887651) (lf 136347495596084) (lf 12013887651) (lf 12013887651)) (node (lf 6510223433) (lf 93468824084522) (lf 6510223433) (lf 6510223433)) (lf 1153061709118619838) (lf 1026904284635758616)) (node (node (lf 105564995961004) (lf 136347495776310) (lf 105564995961004) (lf 105564995961004)) (node (lf 123710025195727) (lf 792716006916489224) (lf 123710025195727) (lf 123710025195727)) (lf 3457357) (lf 125355869110316))) (node (node (node (lf 1155211) (lf 15435874390) (lf 1155211) (lf 1155211)) (node (lf 8338874188302428700867) (lf 9371981929517390020684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315742765) (lf 8560226080294565445652) (lf 7315742765) (lf 7315742765)) (lf 1138772)) (node (node (lf 10201784454) (lf 1116987273641639980) (lf 10201784454) (lf 10201784454)) (node (lf 1044949476249747652) (lf 16443179131) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986667575) (lf 127558248497256) (lf 7986667575) (lf 7986667575)) (lf 9328836692)) (node (node (lf 1324114369164140578) (lf 1144037459110920244) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 6107619411) (lf 1103478676869480486) (lf 6107619411) (lf 6107619411)) (lf 3326211) (lf 119857237147676)) (node (node (lf 1387172460461703188) (lf 900825484362317888) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 140752589652176) (lf 855780695350837256) (lf 140752589652176) (lf 140752589652176)) (lf 3457381) (lf 868404)))) (node (node (node (node (lf 1204363) (lf 125356808634426) (lf 1204363) (lf 1204363)) (node (lf 9224227824150620029098) (lf 1116998268758081600) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 130307766132933) (lf 693635715870916620) (lf 130307766132933) (lf 130307766132933)) (lf 3187075)) (node (node (lf 1187979) (lf 136354877866086) (lf 1187979) (lf 1187979)) (node (lf 1026930679425286276) (lf 1035953265466703956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047094321) (lf 936857584211198022) (lf 7047094321) (lf 7047094321)) (lf 94567328809004)) (node (node (lf 981870491076804746) (lf 7113982004) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12249124497688531386436) (lf 138003608567816) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1007675) (lf 8412417942723020161048)) (node (node (lf 26941055082509) (lf 112155823800374) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510256153) (lf 134703463465030) (lf 6510256153) (lf 6510256153)) (lf 3211569) (lf 9150503880653881835548))) (node (node (node (lf 4630814725) (lf 13422461000) (lf 4630814725) (lf 4630814725)) (node (lf 105565935583406) (lf 981894677043822664) (lf 105565935583406) (lf 105565935583406)) (node (lf 1108013067185963174) (lf 882806691430170636) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 10201686040)) (node (node (lf 936845489248239752) (lf 94563637575724) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 57729259987013) (lf 1144037459110920278) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007219) (lf 8560172045895129923620) (lf 2007219) (lf 2007219)) (lf 126452897726516)) (node (node (lf 1297089473536032792) (lf 112155823800372) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8707854109071898132620) (lf 1130531059751780372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007229) (lf 774702704563159064)) (node (node (lf 8707709976289488437388) (lf 136347495612470) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410684874907) (lf 1103509465611436106) (lf 120410684874907) (lf 120410684874907)) (lf 3408193) (lf 9150593952646429409308))) (node (node (node (lf 145137145552900) (lf 139651667968076) (lf 145137145552900) (lf 145137145552900)) (node (lf 1597507) (lf 112157300260940) (lf 1597507) (lf 1597507)) (node (lf 136904835899593) (lf 909811797056897044) (lf 136904835899593) (lf 136904835899593)) (lf 1105972)) (node (node (lf 46731190542357) (lf 8265060173910305767468) (lf 46731190542357) (lf 46731190542357)) (node (lf 57729796874249) (lf 1035951066711900256) (lf 57729796874249) (lf 57729796874249)) (node (lf 2040053) (lf 14899724472) (lf 2040053) (lf 2040053)) (lf 102263910203450)) (node (node (lf 55528894341157) (lf 126450683002932) (lf 55528894341157) (lf 55528894341157)) (node (lf 123709085573321) (lf 138002266538058) (lf 123709085573321) (lf 123709085573321)) (lf 17249067257) (lf 1026904284635775000)) (node (node (lf 105564995944592) (lf 102260353433658) (lf 105564995944592) (lf 105564995944592)) (node (lf 123160269373646) (lf 936831194992607240) (lf 123160269373646) (lf 123160269373646)) (lf 3391829) (lf 139649520484396))) (node (node (node (lf 1155085) (lf 123159932829786) (lf 1155085) (lf 1155085)) (node (lf 55530505183301) (lf 119852807929940) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693645) (lf 936838892513525796) (lf 7315693645) (lf 7315693645)) (lf 15033491552)) (node (node (lf 204821) (lf 981879283881033772) (lf 204821) (lf 204821)) (node (lf 1663051) (lf 137998776729608) (lf 1663051) (lf 1663051)) (node (lf 139654621749478) (lf 7674737355146901635140) (lf 139654621749478) (lf 139654621749478)) (lf 136348770959444)) (node (node (lf 126455515504774) (lf 136347495776308) (lf 126455515504774) (lf 126455515504774)) (node (lf 5704933397) (lf 1103509463195516966) (lf 5704933397) (lf 5704933397)) (lf 3211529) (lf 10469851164)) (node (node (lf 136902151184537) (lf 1026926274868314176) (lf 136902151184537) (lf 136902151184537)) (node (lf 6778806339) (lf 104465953783816) (lf 6778806339) (lf 6778806339)) (lf 3441003) (lf 12885426230))))) (node (node (node (node (node (lf 548899) (lf 14630469686) (lf 548899) (lf 548899)) (node (lf 136352328261784) (lf 1008911876090413120) (lf 136352328261784) (lf 136352328261784)) (node (lf 15504007363) (lf 882809989696618504) (lf 15504007363) (lf 15504007363)) (lf 3482023)) (node (node (lf 95117487743109) (lf 139652607492186) (lf 95117487743109) (lf 95117487743109)) (node (lf 97926681115941660810297348) (lf 139646433149012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906480301) (lf 936845489583292464) (lf 15906480301) (lf 15906480301)) (lf 15436177510)) (node (node (lf 101715094462601) (lf 9371954890327439704108) (lf 101715094462601) (lf 101715094462601)) (node (lf 120410282221763) (lf 792708309462679560) (lf 120410282221763) (lf 120410282221763)) (node (lf 136905775456441) (lf 8560226107782356140102) (lf 136905775456441) (lf 136905775456441)) (lf 123154362876000)) (node (node (lf 102816082665643) (lf 102260219002934) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167561) (lf 134702523875376) (lf 5839167561) (lf 5839167561)) (lf 3326221) (lf 85767544537116))) (node (node (node (lf 1597603) (lf 112163071557696) (lf 1597603) (lf 1597603)) (node (lf 12953559227) (lf 109956934828104) (lf 12953559227) (lf 12953559227)) (node (lf 9003056068993060733092) (lf 765696608443908108) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3441021)) (node (node (lf 1695883) (lf 900814488306352172) (lf 1695883) (lf 1695883)) (node (lf 113812943986883) (lf 1144040757645852756) (lf 113812943986883) (lf 113812943986883)) (node (lf 974899) (lf 14899675290) (lf 974899) (lf 974899)) (lf 94567328989228)) (node (node (lf 86322065875085) (lf 1008911876090232884) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713566560397) (lf 1103496267310956556) (lf 112713566560397) (lf 112713566560397)) (lf 208915397509228) (lf 105563317338136)) (node (node (lf 130304007577771) (lf 1144026463994478646) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510157849) (lf 134703329296452) (lf 6510157849) (lf 6510157849)) (lf 3424565) (lf 1035913683047972892))) (node (node (node (lf 10000375941) (lf 13422641224) (lf 10000375941) (lf 10000375941)) (node (lf 1581121) (lf 9150593976835685220424) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 84672462880788) (lf 1908841) (lf 1908841)) (lf 83571944112152)) (node (node (lf 14161191059) (lf 1144008871808253996) (lf 14161191059) (lf 14161191059)) (node (lf 7047028807) (lf 1144050653250650198) (lf 7047028807) (lf 7047028807)) (node (lf 2056419) (lf 1044936280029069354) (lf 2056419) (lf 2056419)) (lf 109960223064118)) (node (node (lf 11208532131) (lf 1144026463994478644) (lf 11208532131) (lf 11208532131)) (node (lf 14966989007) (lf 16845881494) (lf 14966989007) (lf 14966989007)) (lf 2089087) (lf 1116976278525083672)) (node (node (lf 12819226795) (lf 1117012562409111606) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956382669815962) (lf 6051162634893771505672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195205) (lf 105564659515436))) (node (node (node (lf 110511187370117) (lf 15435874388) (lf 110511187370117) (lf 110511187370117)) (node (lf 14161584323) (lf 1117004865827684428) (lf 14161584323) (lf 14161584323)) (node (lf 136355080077512) (lf 7453277320681902964756) (lf 136355080077512) (lf 136355080077512)) (lf 12886007872)) (node (node (lf 702645114753925252) (lf 981879282807242796) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 128107132035271) (lf 9150621013826612281444) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121147479) (lf 1044942878038360132) (lf 8121147479) (lf 8121147479)) (lf 1035937874786959432)) (node (node (lf 125905692565637) (lf 1035947767908483124) (lf 125905692565637) (lf 125905692565637)) (node (lf 1008921229322191048) (lf 134702523777060) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17248821441) (lf 10469408796)) (node (node (lf 3959873587) (lf 1008908577555529786) (lf 3959873587) (lf 3959873587)) (node (lf 794705) (lf 6272631650169745866760) (lf 794705) (lf 794705)) (lf 3440987) (lf 13690830900)))) (node (node (node (node (lf 1204357) (lf 868406) (lf 1204357) (lf 1204357)) (node (lf 1414197357163462698) (lf 981890278997311552) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 107598678076773038304280644) (lf 7674728314962298044424) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3252619)) (node (node (lf 112710479093893) (lf 136354475212896) (lf 112710479093893) (lf 112710479093893)) (node (lf 125907840344261) (lf 1117012562409111636) (lf 125907840344261) (lf 125907840344261)) (node (lf 1040487) (lf 127555698081896) (lf 1040487) (lf 1040487)) (lf 17046757502)) (node (node (lf 101165338640532) (lf 1144008871808679980) (lf 101165338640532) (lf 101165338640532)) (node (lf 981897982156300426) (lf 134702926200840) (lf 981897982156300426) (lf 981897982156300426)) (lf 1153058410315284664) (lf 1144037459983581280)) (node (node (lf 783720904639398026) (lf 1026926274868150326) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8120967255) (lf 909823889604427824) (lf 8120967255) (lf 8120967255)) (lf 3162407) (lf 837755296490635292))) (node (node (node (lf 1409359877) (lf 123158187999296) (lf 1409359877) (lf 1409359877)) (node (lf 12953559197) (lf 109958277005384) (lf 12953559197) (lf 12953559197)) (node (lf 7047274595) (lf 891797398010511372) (lf 7047274595) (lf 7047274595)) (lf 3359103)) (node (node (lf 927837190414745734) (lf 1008900880973856812) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 8486430125394151096454) (lf 1008926169741606998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811091) (lf 7674611236765148987428) (lf 811091) (lf 811091)) (lf 109960223064116)) (node (node (lf 990895282651873420) (lf 918844280247222324) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 114912724033677) (lf 1103478675661520916) (lf 114912724033677) (lf 114912724033677)) (lf 2056381) (lf 123155503644696)) (node (node (lf 103915460010125) (lf 125351037141046) (lf 103915460010125) (lf 103915460010125)) (node (lf 1558312547387064394) (lf 1103496271069052996) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3359031) (lf 981870486714236956))) (node (node (node (lf 13221666949) (lf 13690912844) (lf 13221666949) (lf 13221666949)) (node (lf 141300197744825) (lf 1035937872572366920) (lf 141300197744825) (lf 141300197744825)) (node (lf 8121032805) (lf 738675011216506900) (lf 8121032805) (lf 8121032805)) (lf 774704907143184412)) (node (node (lf 12013756563) (lf 9150449846254446313516) (lf 12013756563) (lf 12013756563)) (node (lf 57729796874309) (lf 1026940568922259546) (lf 57729796874309) (lf 57729796874309)) (node (lf 1859763) (lf 936849889374634032) (lf 1859763) (lf 1859763)) (lf 119855827861558)) (node (node (lf 11476983971) (lf 125351037141044) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 134705744887912) (lf 1712209) (lf 1712209)) (lf 141304358756543) (lf 8265042148516679974936)) (node (node (lf 167130062790700) (lf 1117015860944044086) (lf 167130062790700) (lf 167130062790700)) (node (lf 15101305037) (lf 693635715602481160) (lf 15101305037) (lf 15101305037)) (lf 3211591) (lf 11543429164))) (node (node (node (lf 900799099506311300) (lf 14630469718) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15235342531) (lf 1026932872340865100) (lf 15235342531) (lf 15235342531)) (node (lf 893035) (lf 1044936278552674324) (lf 893035) (lf 893035)) (lf 13691314252)) (node (node (lf 85772108734596) (lf 1116987273641623596) (lf 85772108734596) (lf 85772108734596)) (node (lf 114912455598217) (lf 1144040757645885542) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523800631) (lf 936859785516154954) (lf 8523800631) (lf 8523800631)) (lf 1008918476045942860)) (node (node (lf 125355869642884) (lf 1035951066443415604) (lf 125355869642884) (lf 125355869642884)) (node (lf 1008921229187940496) (lf 1103492970386636836) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3195139) (lf 112160655638556)) (node (node (lf 29140480991253) (lf 1144016568390074426) (lf 29140480991253) (lf 29140480991253)) (node (lf 140752589668572) (lf 8560036922513145774088) (lf 140752589668572) (lf 140752589668572)) (lf 3375461) (lf 15033172020)))) (node (node (node (node (lf 1204359) (lf 112162668904506) (lf 1204359) (lf 1204359)) (node (lf 105015911276699) (lf 9371954901322555981888) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108474425541) (lf 8560199052099731406856) (lf 128108474425541) (lf 128108474425541)) (lf 3449251)) (node (node (lf 7526974222789667537028) (lf 136354743648356) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1026932878649893058) (lf 123152416637012) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 860209) (lf 891820488425783364) (lf 860209) (lf 860209)) (lf 837764097751072812)) (node (node (lf 102814874558611) (lf 5637586996) (lf 102814874558611) (lf 102814874558611)) (node (lf 44535388921869) (lf 1130512367248523272) (lf 44535388921869) (lf 44535388921869)) (lf 1040507) (lf 7526974227183351070744)) (node (node (lf 26941055131685) (lf 109956934729782) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120885273) (lf 936845487771353136) (lf 8120885273) (lf 8120885273)) (lf 3195179) (lf 8412580074508629049372))) (node (node (node (lf 2483134469) (lf 136352327729216) (lf 2483134469) (lf 2483134469)) (node (lf 140200686117051) (lf 1008916274136924232) (lf 140200686117051) (lf 140200686117051)) (node (lf 128108608643271) (lf 7674584201973245181964) (lf 128108608643271) (lf 128108608643271)) (lf 702645113813434392)) (node (node (lf 11879456905) (lf 1144008871808237612) (lf 11879456905) (lf 11879456905)) (node (lf 1646665) (lf 1026943867054456918) (lf 1646665) (lf 1646665)) (node (lf 2023669) (lf 1044936279626416164) (lf 2023669) (lf 2023669)) (lf 9328836660)) (node (node (lf 6509797401) (lf 1008916274136809524) (lf 6509797401) (lf 6509797401)) (node (lf 8707854109071898132676) (lf 1103496267847827476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2105533) (lf 136349643374616)) (node (node (lf 8707655931444491223180) (lf 123151745466422) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610245066955) (lf 1103509465343000646) (lf 122610245066955) (lf 122610245066955)) (lf 3522875) (lf 1116978477548617756))) (node (node (node (lf 1368199) (lf 126457528238156) (lf 1368199) (lf 1368199)) (node (lf 1153027620231151800) (lf 112155958083660) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835916005) (lf 104463940616212) (lf 136904835916005) (lf 136904835916005)) (lf 85771235967004)) (node (node (lf 29139004465171) (lf 900814490588217388) (lf 29139004465171) (lf 29139004465171)) (node (lf 57729259970569) (lf 1117012562409242714) (lf 57729259970569) (lf 57729259970569)) (node (lf 958565) (lf 7305793455477668479024) (lf 958565) (lf 958565)) (lf 136348502523958)) (node (node (lf 15235113123) (lf 139646433132596) (lf 15235113123) (lf 15235113123)) (node (lf 1513262256791060552) (lf 138000119054378) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 9445881521099733975230) (lf 83569997938712)) (node (node (lf 97318457409680) (lf 139646433312822) (lf 97318457409680) (lf 97318457409680)) (node (lf 140202833862875) (lf 101165137199112) (lf 140202833862875) (lf 140202833862875)) (lf 3490125) (lf 126455380754476))) (node (node (node (lf 1269899) (lf 868438) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 1117004865827848268) (lf 1613893) (lf 1613893)) (node (lf 893029) (lf 108861987143750) (lf 893029) (lf 893029)) (lf 1106006)) (node (node (lf 10134634630) (lf 1144008871808516140) (lf 10134634630) (lf 10134634630)) (node (lf 936859236700815496) (lf 1130480481410842632) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114800375) (lf 891820491110137924) (lf 17114800375) (lf 17114800375)) (lf 123154362794068)) (node (node (lf 95668720124038) (lf 125351439925300) (lf 95668720124038) (lf 95668720124038)) (node (lf 14698569923) (lf 1103489671985922086) (lf 14698569923) (lf 14698569923)) (lf 3482023) (lf 123155772080156)) (node (node (lf 11363716796102272647188) (lf 9150503900445091135552) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1859683) (lf 7231916385199915925512) (lf 1859683) (lf 1859683)) (lf 3506533) (lf 16643981364)))) (node (node (node (node (lf 1335435) (lf 126456320278586) (lf 1335435) (lf 1335435)) (node (lf 9224227824150620029082) (lf 1144019866924957760) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132901) (lf 891795198987255820) (lf 130307766132901) (lf 130307766132901)) (lf 3219847)) (node (node (lf 1187975) (lf 139653412798566) (lf 1187975) (lf 1187975)) (node (lf 1026932878448541828) (lf 125351439925332) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1657384043480219696) (lf 122059079467078) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 94567328825388)) (node (node (lf 981886983818403978) (lf 139646432886836) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12249124497688531386380) (lf 1103509461182251016) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2089211) (lf 702645111867277336)) (node (node (lf 11068532857727317475340) (lf 112155958018102) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8120868937) (lf 114361558278224) (lf 8120868937) (lf 8120868937)) (lf 3244337) (lf 85767679016988))) (node (node (node (lf 9463472261) (lf 13422477384) (lf 9463472261) (lf 9463472261)) (node (lf 139650863194298) (lf 9150566955237920948296) (lf 139650863194298) (lf 139650863194298)) (node (lf 1044962122311188646) (lf 909828289194442764) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 774702707851493400)) (node (node (lf 1204243) (lf 94563771793452) (lf 1204243) (lf 1204243)) (node (lf 40136939708425) (lf 125351439925334) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056439) (lf 7674737337554715590692) (lf 2056439) (lf 2056439)) (lf 9329000500)) (node (node (lf 1335331) (lf 112155958018100) (lf 1335331) (lf 1335331)) (node (lf 8707854107422429315212) (lf 16845586582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941725) (lf 9150359763266782461976)) (node (node (lf 11879702699) (lf 139646433148982) (lf 11879702699) (lf 11879702699)) (node (lf 9224371956933029675210) (lf 1103509466014089296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473729) (lf 9372062967922403770396))) (node (node (node (lf 1188989885655097348) (lf 704596) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 4765294659) (lf 1117004865827668044) (lf 4765294659) (lf 4765294659)) (node (lf 136355080093924) (lf 936833394821169172) (lf 136355080093924) (lf 136355080093924)) (lf 1138740)) (node (node (lf 46732801155093) (lf 8412634126500250615852) (lf 46732801155093) (lf 46732801155093)) (node (lf 7047028745) (lf 9371981940512506298464) (lf 7047028745) (lf 7047028745)) (node (lf 2007269) (lf 891820490707484740) (lf 2007269) (lf 2007269)) (lf 102263910219834)) (node (node (lf 55528894275589) (lf 7114244148) (lf 55528894275589) (lf 55528894275589)) (node (lf 123709085556937) (lf 138002669191248) (lf 123709085556937) (lf 123709085556937)) (lf 17249067233) (lf 83569997955096)) (node (node (lf 1466419) (lf 981886979388637242) (lf 1466419) (lf 1466419)) (node (lf 139653010940122) (lf 122055858126856) (lf 139653010940122) (lf 139653010940122)) (lf 3490133) (lf 442420))) (node (node (node (lf 42334217805837) (lf 125358956118106) (lf 42334217805837) (lf 42334217805837)) (node (lf 55531042054213) (lf 123151745466452) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693613) (lf 101166211055654) (lf 7315693613) (lf 7315693613)) (lf 15033524320)) (node (node (lf 1677893641) (lf 9150566939844758159404) (lf 1677893641) (lf 1677893641)) (node (lf 58829040083011) (lf 137999045165064) (lf 58829040083011) (lf 58829040083011)) (node (lf 2039929) (lf 999907982081310788) (lf 2039929) (lf 2039929)) (lf 123154362794070)) (node (node (lf 1035923583015338118) (lf 139646433312820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734814781461) (lf 1103478677137915946) (lf 46734814781461) (lf 46734814781461)) (lf 3227913) (lf 136349911810076)) (node (node (lf 12886417560) (lf 105560230494272) (lf 12886417560) (lf 12886417560)) (node (lf 7181492323) (lf 882806691161735176) (lf 7181492323) (lf 7181492323)) (lf 3457387) (lf 13422362678))))) (node (node (node (node (node (lf 1161964990027153412) (lf 15033172022) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1531963) (lf 1026926274868330560) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 891817188951375880) (lf 15504007331) (lf 15504007331)) (lf 3359091)) (node (node (lf 95118293082253) (lf 125359358771296) (lf 95118293082253) (lf 95118293082253)) (node (lf 112713432342723) (lf 1008926169741606996) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307430383788) (lf 107764488781892) (lf 130307430383788) (lf 130307430383788)) (lf 1138794)) (node (node (lf 101715094446217) (lf 1026915280154820652) (lf 101715094446217) (lf 101715094446217)) (node (lf 120410416439491) (lf 1130500272620437512) (lf 120410416439491) (lf 120410416439491)) (lf 141303956185273) (lf 123154631311456)) (node (node (lf 102815948431523) (lf 1026922976333217846) (lf 102815948431523) (lf 102815948431523)) (node (lf 8120885333) (lf 1103489672657010736) (lf 8120885333) (lf 8120885333)) (lf 3211553) (lf 85767678754844))) (node (node (node (lf 7158066364012550996100) (lf 12885590080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12685107373) (lf 981894675970031688) (lf 12685107373) (lf 12685107373)) (node (lf 9003074083391570215076) (lf 101165405667340) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473789)) (node (node (lf 1433735) (lf 918828887084269612) (lf 1433735) (lf 1433735)) (node (lf 127007083520195) (lf 136347495776340) (lf 127007083520195) (lf 127007083520195)) (node (lf 1007715) (lf 891820488694218820) (lf 1007715) (lf 1007715)) (lf 1116987274916986924)) (node (node (lf 846763051944411276) (lf 1026926274868150324) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 130305886871693) (lf 1103509461450686476) (lf 130305886871693) (lf 130305886871693)) (lf 2105595) (lf 112160387203096)) (node (node (lf 95119232770189) (lf 5772050486) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120967193) (lf 134703463514182) (lf 8120967193) (lf 8120967193)) (lf 3473717) (lf 85769021194268))) (node (node (node (lf 11074117765) (lf 136352864600136) (lf 11074117765) (lf 11074117765)) (node (lf 21475369008) (lf 9371954905720602493000) (lf 21475369008) (lf 21475369008)) (node (lf 7047274597) (lf 101165137297428) (lf 7047274597) (lf 7047274597)) (lf 1116976279532273688)) (node (node (lf 10403111059) (lf 7379562415175108132908) (lf 10403111059) (lf 10403111059)) (node (lf 4899528713) (lf 1008926170412744794) (lf 4899528713) (lf 4899528713)) (node (lf 2056403) (lf 104465954111536) (lf 2056403) (lf 2056403)) (lf 9328820278)) (node (node (lf 11476967587) (lf 5772050484) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 134703328968772) (lf 13893198023) (lf 13893198023)) (lf 210015244730486) (lf 83568655515672)) (node (node (lf 12819226791) (lf 1144034160575987766) (lf 12819226791) (lf 12819226791)) (node (lf 15101305051) (lf 6272523563778688778248) (lf 15101305051) (lf 15101305051)) (lf 3227973) (lf 109962706092076))) (node (node (node (lf 110511187435657) (lf 868436) (lf 110511187435657) (lf 110511187435657)) (node (lf 15235326147) (lf 1144026463994560588) (lf 15235326147) (lf 15235326147)) (node (lf 7181262891) (lf 7674638249566820237332) (lf 7181262891) (lf 7181262891)) (lf 12886040640)) (node (node (lf 85772108734610) (lf 1008900880974118956) (lf 85772108734610) (lf 85772108734610)) (node (lf 114912455614601) (lf 1117018059967381604) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121147447) (lf 936857586492899398) (lf 8121147447) (lf 8121147447)) (lf 109960223342664)) (node (node (lf 94569074278532) (lf 119853881704500) (lf 94569074278532) (lf 94569074278532)) (node (lf 941365585509941392) (lf 134702926430244) (lf 941365585509941392) (lf 941365585509941392)) (lf 1157564758855778496) (lf 10469425180)) (node (node (lf 12550824099) (lf 1116994970223034426) (lf 12550824099) (lf 12550824099)) (node (lf 123710025212113) (lf 6493992579054663139336) (lf 123710025212113) (lf 123710025212113)) (lf 3473755) (lf 688180)))) (node (node (node (node (lf 1335429) (lf 16643981366) (lf 1335429) (lf 1335429)) (node (lf 105016045559987) (lf 9371927879724791709760) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076773038304280612) (lf 8560172030501967134728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375481)) (node (node (lf 112711552835717) (lf 139653010145376) (lf 112711552835717) (lf 112711552835717)) (node (lf 112713432342661) (lf 1144034160575987796) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523702375) (lf 108864403062854) (lf 8523702375) (lf 8523702375)) (lf 17046790270)) (node (node (lf 828746454143238280) (lf 9372062976718496792620) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 981897982089117834) (lf 1103489669972656136) (lf 981897982089117834) (lf 981897982089117834)) (lf 1121531563521933496) (lf 1144040758518464614)) (node (node (lf 837765199746654346) (lf 1116998268757737526) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6510272537) (lf 1103492971191943216) (lf 6510272537) (lf 6510272537)) (lf 3211559) (lf 85767544553500))) (node (node (node (lf 2483101701) (lf 125357211287616) (lf 2483101701) (lf 2483101701)) (node (lf 12684992669) (lf 1117002666804412488) (lf 12684992669) (lf 12684992669)) (node (lf 7047274567) (lf 909811796520026124) (lf 7047274567) (lf 7047274567)) (lf 3383707)) (node (node (lf 9731940489) (lf 1026915279751774252) (lf 9731940489) (lf 9731940489)) (node (lf 1035937878814244998) (lf 119853881704534) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811059) (lf 828759099465662500) (lf 811059) (lf 811059)) (lf 112159514787892)) (node (node (lf 8117414155484147122316) (lf 109956800512052) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 130306155323533) (lf 134702523645972) (lf 130306155323533) (lf 130306155323533)) (lf 2105589) (lf 125354526933016)) (node (node (lf 130303739076749) (lf 7114227766) (lf 130303739076749) (lf 130303739076749)) (node (lf 190223699632210) (lf 1103509465208782916) (lf 190223699632210) (lf 190223699632210)) (lf 3408183) (lf 1008892084881113116))) (node (node (node (lf 13221798021) (lf 119860458373196) (lf 13221798021) (lf 13221798021)) (node (lf 106115557171377) (lf 9150620998433449492552) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258185) (lf 747682210471264276) (lf 7047258185) (lf 7047258185)) (lf 85771235524636)) (node (node (lf 14161240211) (lf 7527172396562072010796) (lf 14161240211) (lf 14161240211)) (node (lf 44535120437257) (lf 9371972930014716657754) (lf 44535120437257) (lf 44535120437257)) (node (lf 1728691) (lf 1044936280431722544) (lf 1728691) (lf 1728691)) (lf 123154362794038)) (node (node (lf 12013854883) (lf 126450682986548) (lf 12013854883) (lf 12013854883)) (node (lf 5436448841) (lf 134701181517860) (lf 5436448841) (lf 5436448841)) (lf 140204310257855) (lf 83568655761432)) (node (node (lf 106114751783085) (lf 1144037459110920246) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101304989) (lf 7674512142180183867400) (lf 15101304989) (lf 15101304989)) (lf 3227975) (lf 119858310889516))) (node (node (node (lf 900803497552822404) (lf 15033172054) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 14161633475) (lf 9150611993433217990732) (lf 14161633475) (lf 14161633475)) (node (lf 7315742821) (lf 7674728321559367811092) (lf 7315742821) (lf 7315742821)) (lf 13691347020)) (node (node (lf 83573018345606) (lf 1144008871808499756) (lf 83573018345606) (lf 83573018345606)) (node (lf 128106595131529) (lf 9372063008604333998182) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798679) (lf 1044946176573243466) (lf 7986798679) (lf 7986798679)) (lf 112159515033676)) (node (node (lf 1368103) (lf 123152416636980) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 1103496268921569316) (lf 5839167571) (lf 5839167571)) (lf 3293443) (lf 10469670940)) (node (node (lf 1387137825643986964) (lf 9372062984415078187066) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1153045214564942032) (lf 6494019600652427411464) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391845) (lf 15301640244)))) (node (node (node (node (lf 1335431) (lf 12482936890) (lf 1335431) (lf 1335431)) (node (lf 105015911211163) (lf 1026926275271098432) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474425509) (lf 8560226073697495678984) (lf 128108474425509) (lf 128108474425509)) (lf 3473785)) (node (node (lf 7527046280383705464964) (lf 139653278580836) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 918844288368394372) (lf 1117015860944044116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 663601) (lf 936856484699570244) (lf 663601) (lf 663601)) (lf 900814492534374444)) (node (node (lf 120407060603027) (lf 5771804724) (lf 120407060603027) (lf 120407060603027)) (node (lf 42336231399437) (lf 1103496267042521096) (lf 42336231399437) (lf 42336231399437)) (lf 1007723) (lf 702645110390882328)) (node (node (lf 26941055131661) (lf 109958276907062) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510256201) (lf 1103509463866605616) (lf 6510256201) (lf 6510256201)) (lf 3244331) (lf 900805693018800156))) (node (node (node (lf 4630618117) (lf 139650862661696) (lf 4630618117) (lf 4630618117)) (node (lf 140200686117039) (lf 109958277021768) (lf 140200686117039) (lf 140200686117039)) (node (lf 128108608413863) (lf 828759097855049740) (lf 128108608413863) (lf 128108608413863)) (lf 702645114081869848)) (node (node (lf 14026940553) (lf 837764092583657516) (lf 14026940553) (lf 14026940553)) (node (lf 44535120453701) (lf 123152416637014) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007267) (lf 7305793448880598712356) (lf 2007267) (lf 2007267)) (lf 123154362794036)) (node (node (lf 6510092317) (lf 109958276907060) (lf 6510092317) (lf 6510092317)) (node (lf 8117504253868195217548) (lf 936830094608564244) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007277) (lf 139648178307096)) (node (node (lf 8707709976289488486540) (lf 125351037157430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122610245066907) (lf 936859781019861066) (lf 122610245066907) (lf 122610245066907)) (lf 3350935) (lf 1144000075715493916))) (node (node (node (lf 1630343) (lf 13691076684) (lf 1630343) (lf 1630343)) (node (lf 1153027620231151792) (lf 1008918473160163404) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 128108608659657) (lf 882790199292624916) (lf 128108608659657) (lf 128108608659657)) (lf 11543830572)) (node (node (lf 46732801122323) (lf 9150485875051465343020) (lf 46732801122323) (lf 46732801122323)) (node (lf 7047094345) (lf 1144034160576118874) (lf 7047094345) (lf 7047094345)) (node (lf 958549) (lf 108864403341382) (lf 958549) (lf 958549)) (lf 136348770959414)) (node (node (lf 1351717) (lf 119852807929908) (lf 1351717) (lf 1351717)) (node (lf 114912858317001) (lf 16845881498) (lf 114912858317001) (lf 114912858317001)) (lf 1153061709118423230) (lf 1116976278525345816)) (node (node (lf 864788446912544912) (lf 1144050653250650166) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 140202833862863) (lf 882787999464062984) (lf 140202833862863) (lf 140202833862863)) (lf 3178833) (lf 11543593004))) (node (node (node (lf 1400971) (lf 16643981398) (lf 1400971) (lf 1400971)) (node (lf 55530505150531) (lf 1144026463994724428) (lf 55530505150531) (lf 55530505150531)) (node (lf 893005) (lf 101166076837924) (lf 893005) (lf 893005)) (lf 14630838362)) (node (node (lf 1253401) (lf 8265123224305089069100) (lf 1253401) (lf 1253401)) (node (lf 1044945627757707400) (lf 1103463281693196296) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712130791) (lf 936856487383924804) (lf 16712130791) (lf 16712130791)) (lf 126453166162004)) (node (node (lf 1035923583015338118) (lf 1117018059967332404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569875) (lf 1103490771497566246) (lf 14698569875) (lf 14698569875)) (lf 3383707) (lf 125354795368476)) (node (node (lf 1387172460461588500) (lf 105558888316992) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6913040483) (lf 7305703361494888349704) (lf 6913040483) (lf 6913040483)) (lf 3539301) (lf 17046683700)))) (node (node (node (node (lf 1597579) (lf 12483117114) (lf 1597579) (lf 1597579)) (node (lf 9224227824150619963546) (lf 9372062987713613070400) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108474179749) (lf 936831195261042700) (lf 128108474179749) (lf 128108474179749)) (lf 3375485)) (node (node (lf 1433745) (lf 16643981418) (lf 1433745) (lf 1433745)) (node (lf 1026932878649892996) (lf 1117018059967332436) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 958563) (lf 1044949472826425424) (lf 958563) (lf 958563)) (lf 1008900883859898412)) (node (node (lf 981886983751221386) (lf 900825483422728244) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12249124497688531337228) (lf 1103472078054785036) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2056411) (lf 9150287705672744402968)) (node (node (lf 11068532859376786243596) (lf 1026932871938015286) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5704851481) (lf 134704134553680) (lf 5704851481) (lf 5704851481)) (lf 3309873) (lf 981870486714220572))) (node (node (node (lf 10000343173) (lf 123158724870216) (lf 10000343173) (lf 10000343173)) (node (lf 1144019871287689390) (lf 9371927884122838220872) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 9076843046387410583718) (lf 936849886958714892) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 83572212269080)) (node (node (lf 10134659219) (lf 1008900880973873196) (lf 10134659219) (lf 10134659219)) (node (lf 5436416071) (lf 1144039658134208598) (lf 5436416071) (lf 5436416071)) (node (lf 2023651) (lf 104465954029606) (lf 2023651) (lf 2023651)) (lf 136348502523956)) (node (node (lf 2617548835) (lf 1008918473160097844) (lf 2617548835) (lf 2617548835)) (node (lf 8707854109071898083468) (lf 138000119021610) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941693) (lf 83568521281560)) (node (node (lf 11879702695) (lf 1008926169741606966) (lf 11879702695) (lf 11879702695)) (node (lf 9224371956933029675162) (lf 134705745477736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522881) (lf 11543150636))) (node (node (node (lf 145140366778372) (lf 14630469716) (lf 145140366778372) (lf 145140366778372)) (node (lf 5033746499) (lf 1144026463994544204) (lf 5033746499) (lf 5033746499)) (node (lf 128108541542600) (lf 7674584206371291693076) (lf 128108541542600) (lf 128108541542600)) (lf 1105974)) (node (node (lf 46732801187861) (lf 918828889097732140) (lf 46732801187861) (lf 46732801187861)) (node (lf 114912455614661) (lf 1117015860944126048) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023543) (lf 909834889216999492) (lf 2023543) (lf 2023543)) (lf 102263910383674)) (node (node (lf 10773132750418740527108) (lf 136347495612468) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724066449) (lf 134705744920680) (lf 114912724066449) (lf 114912724066449)) (lf 17249067201) (lf 1116976278525362200)) (node (node (lf 3691421747) (lf 1008908577555513402) (lf 3691421747) (lf 3691421747)) (node (lf 139653010940110) (lf 1044917586049695752) (lf 139653010940110) (lf 139653010940110)) (lf 3539285) (lf 12482723892))) (node (node (node (lf 1206988891270258692) (lf 126458467762266) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 55531042086981) (lf 125351037157460) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315497005) (lf 936839992025153574) (lf 7315497005) (lf 7315497005)) (lf 15301927012)) (node (node (lf 204809) (lf 9371927868729675431980) (lf 204809) (lf 204809)) (node (lf 58829979623499) (lf 1103472077786349576) (lf 58829979623499) (lf 58829979623499)) (node (lf 1693419988264583272) (lf 8560181070686570725444) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1008926172358901850)) (node (node (lf 1400875) (lf 1144050653250650164) (lf 1400875) (lf 1400875)) (node (lf 5704818709) (lf 1103489672254357546) (lf 5704818709) (lf 5704818709)) (lf 3293449) (lf 7527046286976412385308)) (node (node (lf 16644571321) (lf 1116998268757901376) (lf 16644571321) (lf 16644571321)) (node (lf 15504023779) (lf 891813890416492552) (lf 15504023779) (lf 15504023779)) (lf 3408241) (lf 13690830902))))))
set_option maxRecDepth 524288 in
private def p21502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x136c69c4d3b89b634ea692c0b71a490c2603c8308813301cc04c409780e6025a211c4dd08450c2e03c830a82f301540bc417780aa05da0c8c0770321062e03b818a831b01dc0c645598a3a15622abc51d0aad154e28e8552843b148410e45518a3a15422aac51d0aa9142626d8508877f147c1df43c18a3e0f021e1c51f07850ef628f83bc855b015c15640f580a603d2035c05100d501c60288070812b01cc04a409380e6024a210c4dd084110a626e8428884b1374212442789ba109a036c05100d9142e26d850a8a1f136c287450d89b61432111c5210445087e290821e8437148410d4d1180ea344208dc07502350f1628f83c4855f015c15742b180ae0ac26a2c2691a8934b60208d2c9b4302dc6d5417d80aa05f258dc11f16352c6608f8b18962b047c58a4b11823e2c42583c11f160d2c0608f8b0095f7047c57d4af5823e2bd257ec11f15f9367e2ae85428b330cb41b341298c0a1662079c05301e5049e0948541024d0ace02b82b29a3712345684b5d833600d403f4b5b83722d6605881d896ab008c14e4b5180ea144a585c11f1615180e02a86029697009414e4b3f828a05aa40ec051008201b22b8c2e900d9144e05c84bd868a02b2187c021002e03d208fc51d0a42151c6cf85470a3e14742908b3f00f212f408f80231b6a0c3a25ec5470a3a148425e8da116a912f66cc8b510a3e2cfc6ac8b5905f6151c28984c5097a110c68d881d0faa36c4294856b0ae20b0c5ae4b3f8a8e147c2908b5b00ea047c0108dad16b6063c2898b3f08ce2d2a5adc5470a3a14846d08b5a9b3336642a34ddb8b9615e26ecc077037a02b2186c0790619375e2448ad29bab01e41874dd380aa06fc0564dd1814202ac0ea417b80aa05ea6e7c02b0105373605081d88b2f15f42cb4b5b96b6144a304c6230c1212ca6e5c261052d1836017805a8b8f18342e34dc9828e06da0d3c047034e371e0a381669b8b01fc02e8dc38afa160a6e0c373075d2d5e02a8b56968b134c5a245d99b0a030409845858bb216dc2c242ab80ae0d0c13082aa9b7f012c0744d7f89fe149430886230c4103c602980bf01e12d5e0df8602968b138427f46138c62178e31185e28b671854309454796ae063c5a245138a42207c28e88a10a2621d427585470c62188c2d98d7e8bb7188c2ed4dbd89b207840f94dbb89d6151a6dcc1e103e135fe10581e10fe518b6317862d1afd2d6e5aa846716b536de1b885d08b1b02bc2c640ef80a603ba59fcb55031e2cfa6d1cda30a3a1f6a6dac0ab048536ce44c848b1139164630685909b47122c3eb4d958b1215f6306857c8b6318bc2d84d9189b207c46be84fe93a312344e845818c3a160268dc51f16a22d6c2198d5916b1174625985251a36181a2bbc5770a8d165626985771afd164e2598d950bd9050e0a18db10306163c30e85948b1b01cc01e80928ae30d046c8456b8b1a164c2b585710af217446d1805e8b9f18342e74db1828605c26c8c0730a3e36426d7c51f0a3a0f826d6c1c50321063e03a818e9b5701046994da980fe166e0e685810c3a166a6d3c51d1066122c41b4da585ce10e22cfc5710b3d368e00182a09047071c0bac05502e92076290851d0302208c247881c9b4307141214d99838236626cfc1c70485365e6cb858c9b3b115c0b54d9b8c361632034c05100d114a629685290a4206dc0dd8077038a051c0c845cb8c36172a08ec07502393666290851d0485365e30d85789b2b18bc3034d938a4205b603b816c9b230c8c1864d4380f2350a6c7c5710b25063e290851f1b1d05b60e2818e82d305a4007816c9b1f031c08f4d8d8a42147404f82429b1701540e38603828a05d2037c05100dd15d62ba86029b13015c13082ae9b0f004401281669a4f010c69345778c5a15dc30fc61f0a4936162908d838a3e35c603a811e82a335c42d8414f829e05442684d81845a35a20f7c0d302ae07ba6bfc4e11ae935f630885a38c46168a6bdc14b004d35e627685469aef16e42d6c62f0b5935d628a85469ae718b46b8c62f0b41351e0f985a58a4a351c2d2460b8c1612ca6b7c51d09ea154a2f0c62f0bc135b6290821d043e079c0c64d6b8c2a16926b4c3d11acf02240964d65845a150a6b1c1c503150db60e1818c86cb0d94050836c9ac313b40fc4d5f801a008c14b41498292051c6ab4d5d843a355c03b8147038a06326adc2350439356603c834704d20c3a288c5610a21088629082270441355e29082209aab14742af8d538456150a6a8c0570555353e05280a9004d353623a8d4b89aa104c6a4c5250be2351e30a8624829705240a584d09a8b015c1a382aa9a870d241874d4180ae142427b82b29a7f03141bc4d3d879a0cea69dc5630a2134e627b850e9a6f008c0754d35879a0cfa699c05105e201b2698c4db0a2134be26d84f50a1934b602880b500d934ae02882ef00d9175e1aa85cb0c36175a694c3e907ce150a692c3431a49349e02880b705da01b2692c2e706d5348e29282470c42188c2dd4d2187a208bc2a14d1f87a2150a1d6c51905fe11c41d68d1d8a4a178468dc62f0c3d346626984ff081e18442f7c6230bdd345e29285990c0a189a68ac51905fe0eca689c35b06c602b2688c0cf0235343e23c8d0d83961272104c51b03ca08220bec14d038605f2685c51906e60eb2684c4770635341e1a7835314d5) (q (ReplayFast.packedGroup 6 0xf14353866103cb079437d84d71cda1c4234fc4f90aa51a6e22b84208cab13c41fe85d08c9b34bc12143c581ca029403a83c507b6329231fc0a30c6f00740ba43c58ac6039428680a500f201d426084f507be0f12106c20d0d8e0e1c365420d8c6e083434d87070df218dc34d80e50c7e1954325807300ea19342b2839d0dd21a761ae83f28cab18dc32a81e509a639b232ac6370d36039431f869d079a195403980750c9b1934377469d8e0e08360f28473041918fe5a9863f0da1190e1e8833a8c7f0794269851b014a028c009807300ea049c71180d30c7e07cc2d5852508fe190a34dc399071a1bca33ec3db0aad193603e8c268c6f039434d86370c9a006c00580750d2603ac06f8c528c6f2d4c1cc869e81cb039434586370cc619f434d83870d3919f63308e95049601cc03a867d024e30a4325467d81a639e405280a3002601d45a98e231d0a1bb433e4e95845601cc03b81b70362120c7434e93889a139c68c4e91881e3a3e2f985a69d1b077c0f94c4580e601d409346378c6e198a5a9c22d1ce91bae069812e8d03113434046b98b4a36e2106c181041918de072868b0c6e39e43258c2503021a1a328c3f9081d190e23986ee8c6f08b405280a3002601cc03a8e75024e388c069863f1b7a16ac375851b09a618da31fc6b907321aca072c1fb1d1a039231bc47f0a4903960fd80e50c6e194431f80df0c85194606d80d90d6518de31b864f01ba1942072c01b03f6002c0728b5300ea31122efc5ab0bbd3a36039801b001601d407481269b83002c00e816696a7006c07a420d8a3601dc03a820d16a63702745ce170371314630385f308193096039807700ea30940918c509d1306dc051809b03b13a1e005801d02d53a1623684770ddd3a0e28d85c09d0311b423c86a49cdb146c7364c2980e601d461446198b56186273fcd2d04b139f61b5833a9cf707846a34e798036002c0754e779b86373a376c1e509a6146c1cc8d470d651bae37683990dd539d60398075079e04b2618c123186139ce051809b03a931562ba86068c33186427f4c2998aa048c6144e718092025a737c863109609ec41d4e6d88e6060430f85b10419054e0a9815509a139ae29a852f0a4e079c26881551aad3936721822f01290da605c836898db31040198c6c8c5b11d4726460f8c5a183a734c371075d399e1fc84109ccb396c05680751aad398e0e58d228c2f15d430b4e6183fa143272fc371075939766e1807e9cb701dc0e280ac819b03346b84e59809e107c0b54e578aba15420c1c141032a060a72ac0ab014205dc007806c9ca7031c07a4d63842e071411d41db842e358a0e9c1db013e074a728c3d1012204c2727c7f5089a1fba6f7c2591bde0fca726c3f7081d392e2f7840e9c930f3c1f640ed8ac6150a073c0ed001a039a723c1c504810a7e0fd850c852b0a54008829e9c8b181c2ba849c9c8702cc04b4e4184c60a5a71fc1df0b5607c271ec4cd084d38ee2ee86249c73181c2fc846884cb132c2118421009e099414b4e37879604641df4e358806009a719c477063938c62018401004d38be11385429c5b051c0c64e2b8392095a714c3f908d1389e0e282170485389600681669c470f446c0822d015a01cc0964e2187920f0a70fc049012938761868dd504c634d270dc04b02d538661508ddb00bd385e26e816a9c2b0f3c0984e1380620af41508ddb00b9335616382d319a9384601e80949c1f01d41eb83d5015a005408d43f1890a0cf21dbc3b71a210fae1f8853307d5383605a8d2b808634aa705c0370632020a704c04501d1381e017805e9c0b0eac1ed426d868a0f7a135c26d04d61342701c1c1049637e2700c267052d37fe21582ae9bfb0d0c1564dfb86e20eca6fcc0b903b137de015805a9beb093c2a14df380ba370c0404d779aee091a6f8c1c103b137be0e085129bdb02fc07a4deb86960aca6f4c34b0561379e1308de5869635426f1c1e10419378604f823a9a6702dc6994ddf804a05aa6eec3431aa10b860f885a30b76091a0d7c41f05c106b60d781ad0a8537062d8861e9af309846a84d5d8b8a0c441414d5b8292059a6a0c4b30b4106d612e82a0836306d429f81b085c30984170829a9a6f35242084d098bc20eca317c41f02d118ae059832d012d18a6130829a8b2f165c02f426784ce099426846278ab634ba311c5d50c4918860088d368aef14542bb45958a2a165230ec4db1a81186e2908d5c8ae3015c2b846158096059a305c5151af118162908d5a88d3145c23443b18a320ec2208c4d5082117f61a88d0883eb13640fa41f389b207ca0fbc4d903ed0e0626b838083e313640f844ff89a613fa1d9c51907650ebe28c83ae841b146c106420b8a36082a209c4d50825103626a840c881f135420745f18c2a182a2f5c6150be1170631186208ad3186c2b445bf8b8216fa2dac5c10b6916ae2e085aa8bd317ac2f445dd8bd617722eac5eb0ba917e630285fc8ba718142e945f38c0a17ca259c62f0965172631785f88b6f16dc2e4456d8c3a15b22e2c61d0b89162e30e858a8a4b18ac29246258c521492310c6210a49181e31385248ae7189429244b38c0e12ca003c573000d15be2b780068adb15b400345698ad2001a6ddc0af007a01a26dcc4d91b7136b628c8dc09b5714546dd436d80ee0db26b1c0771ac5144626d85109a73) (ReplayFast.packedGroup 6 0x1e0e525844914911e060578e108eff1dfc3c1827f0f011bf620380268487090c12082251aad0db60a6836c8de31d8c3bb815b0ec9199633289f9070e284a332c383071a27fa31ec389071e0e5454b463580e201bc05080111aa1166623d840c86530ca437a838d0de10ca61cc83870df908460ef85d0823f084408f82c700a6014457d82b5057e0ae41628bdb17ae2f7c332859906522f045e98d1f17ba014c0288af915f6034c694810b1a5e03ec0918bd10c6a066c117863c97f30f440984bf788ea104a5f9cd8f02e12f660b384268b3302a404e85988653199475d80a9014e02746fc836706d6075419486fa85ab2f6416782d51a092f6667d82db19fd2f1616a8baa9693042c31c4249845204aa108c21100ae014c64d82d917b1084615a80a9014e027402b8053191231d46478c9d16922f141248211047e0f541b54b4980a6015c64e8b4917b2047c07c8051162a034c15a8d1f1a520f9c5fb810b17e604c431a4bf7823e2f645fb812300a6015c60e4bf78242015c04e80530012025419682d319290206091808097b3014402b805317b12fce054809d065e0d9a5f7c2c11d5d2f9e0cd808297cb0ffc2104bc984a237d25e3c18104112f1600a8d710452046a351c5ab03ed1a5627f8d7d03e51a4616282d118110fa616382d919cd066616982dd19fd047e0cc82c71d2e06641f482b500ae047c16982d90d2233ea08fc11f1c451996054809d1d6d047e0cc82d3023e015c0298c94823f027415a80a906ce3a5c75881990d2a0f9c1f4811f1d760cac2a186a3178a2f1c1178657039619925e3ceb1002a00240754bc5802a002411680ea8d47047c2a180570d4609241278cd08d47015c0298e7919051a561f482b500ae0b4c16c8cfd1a063ae41f643e9858e015c34a8ce905b20fa467346958ac215940ff41999d2e0ad402b805103321a5460882cb18121a442b2805100ae39e424b8bf68d2b014402982bf17b5183e3078b448d230fcc00c8009079a0a5a30acbff057e30020ccc05300a22f5415a80a9013a06641b3459b98260ae4607444185722fda0ccc19900ae014c0288bd900a6014415c8bd683333a5c7588e95178a0ad41958ebb1a52066400a8009002e185411780ea83333ac474b8e9506220cb419582b51d7606642cd80a7013a1a440ec805700a21102348ceb11d2e3a5419582b51d762f14694801500121a4411480ea8d230cb434a8eb1056a3aec1958e971d2a2f146948015001203ac11786908d3313d4284459b87d20f9c5e287070d321a8c2cd4bc5815236ba351c3e7002e1bec30a469980ae014434c8d29049e11065fc82c517ed066615a8ebb06560cb41888e971d623a541f483e700a2005c22081990e0e166c34c8d290492093c5f9469980a23664583459b848a1a54028805317ca2f4401a859b01051a560538051002e064c0c58bc9178a06545e34199802e3ac422082b51d760cac1968e971d2a029c02980511bf23af46948199044e1a5432b8be503362f4230cc6191d191a56029805117a5066675882b51d760cac74b8e951d7a34a40538df9002e11041968051002a0024075822f03161a440cc805117922f92348c6990d2a1a4435184d70a3636f423685a497cb014c0288bc09793065c0cd8be483332f245f3819917dd3af605385210a3a08fc2a34ebb8032002426e829a9d7300640048329052d3ade19583669d6b029c04e81d49d6712940f94eb180ae3ac40298c489a3f0ad468f4eb1858e01440298bca9d5f0aec6064ead87fe108a220c41f1c3510f622084bf087934be20f8d2e985b048c6164eab890a024419f4bcd8b4607c25e1cbcd02462f0a754c15b08fa104a753c015001203dc0748e8a9c3300140008e189d0b08a47424ea58062017414185c50af53a2e0298e8a9d47120c6aa4ea18906150a170c1df05c1384e12e8e129d3f35040f84e9d8c5a3a6e74781f09d3302a41ef4e978cea19ec1c186709d2b014c0288bdc9d17311c029805117a9311e07c8c468c67005400480e88b7f182c12385bf0c6539461178e509d0b0f2c08c812a9cf3029c04e81d89c830f2c2a14e2380ae014c6444d5380ae01546a5c3ff087d34be004801702d5347e054809d06d5331629d8e8a8ad715ac0b84cc3827e05c2652c03d015e01aa049c093012e314e1148d1e84e309c42684c27809a0a72065c0cb01e92d56057806c8f47012c213478986c20fba2fcc22f025a38540608d708bcf17e42f345c98b9216823a1c7430f121c6c06e87a28f13036406f87528e871d0c3c480db12991c46029805102151c1e29082250a851c0627c85508df715946a946f9807e01ba379c27d0ddf0fe420646ed879e0fba374c4d50c46352c2e0819b0bfe1272368c53f0a7a04b40958045012d1a6e1ff869a8d9717542fa46c7884610840278e408d7311fc03e86238c0e174c18f45fd8c4617f2148c22f090a02440db428985120a4401346a9801a2d5204cc04901311a9e26c86b88d4b1a1424486868c0317ac30046a188921a12326c4f70a17158c28543c58ae635ac0f8420d998a31040cb8cce83cb198c07283c50aca0794106850d0d4a13dc27a86a1091e1aa2106c0e50aca029403a820d0756143427a83e1194908360728565041a060403c80750e020f1c1e184c10a19083605180770c9a330a0f2c661041a079435343c5841a))) (q (ReplayFast.packedGroup 6 0x3d9a7d7cfaf072a0ea451a4faf8e9a0e443ac4fad83ce07a4013498b89ce13944c54fab843a130c7cb4d4789b2351a7d4cf170aa93e9e1a98d0e9f4b072c4854fa38a32145c56a4fa18a32145c5064f0d9e1a0cf27cfc33d1f3b02cc1b54f9b837a06327ccc4c30aa53e5e2af8cfc9d8b139427389b49cd704641148f8b060a15242a68e6b1d8a35b22aac55f046a15527cac26306153e4e26e852103ce100c2684f8188da3e027c8c46d08f223ea7c1c46d1f053e3e7c7847108e623827c7c90b08fe29d27c6c4550a1d237e23688de9e6f108479b84289dd712047754f8b89ba120462943b18a2e187c2f083b09acf052c0b346eb8a2a146456b419d9ace02b2094c4d90ae6181c6b5812903ea067403d86ea9f1307cc7c3c0d30255294e1cb8a529f0b112c7224d7d86a201f418e4d2f879635f469784811e713e0e23c890a9f0311e44864f7f8452272c7becf6302553dee17089ca91bf11dc23c88de9e63156c7984f7988f211d44834f7789c2139c4ea4f7583963d5a5a2cb45179b346430884af17993dce2528e9a9c7f056c71f4f7182b61f427b7c8fd1e5a27127b6c15b1eb93dae0ad87d89ed3145c2b94f679aae08740e2818c9c73087c0bf8e389ecb0b5c16882c519f53d8e0698e8c9ec3061c0dc4f5f871a2a027aec4d91c7d2a6e26c8a9b1e2623a2765cecb03193d6e1b988e29eb3342c5414f5782b60b827aacd0b15093d4e1b98a829ea3342c4a34f4f8a820f3c08d8d569e9b056c3e24f4b9a921bba765c4031d953d162d58f4498a714846294f49809e0a6a7a3c4730c493d1625281f09e871114789c15b1e253d0625a84b7087136be08d8241043d363e6d78d8e9e7f077c27884b29c6b10a421182931c693cf679589ae9df73bec5484e8f9d1e07da79dc38d128d3ce611483c902320efc26584cf0c36109c192812c9e6f133430d4f35870e0e7451a4f278a4208a408c8f269e673adc56f496d891e25b2798c4f50aa1104674d84109e5f0e1c4db4f2d82b63cae0ef81f09afb0f2c1148d7c84e309bc13846a38d461492794c38707322ad246ec46f11b9229e2398471114d34be6978229023204b2793c3bf0972150a71fce3f0a4929b6536847d08f6237a536c90708fe29b246ec47308e22372792c38d0f393c8e0ef8f1894ab0e3452a4f21839206ca502c66514093c7e1c389589e3b0e0c53245dd84fe037c31284a903e6177478dc4b107011726059809488d317242344f1982ae07c278bc4c30c0916a61a0830a895316a42d585dd0a4a12a41c04e679cce0e0276dc4711db53c56134834706151ebe1c387ae9e27145c1fc846f1a92103a067c26f019e353c6ea4e2f8a4238ba788c4f708853c3e27585769e1b37541a0833e9e1708ac076497789a613544bb46e7823e1b9a784c1bd03213c1e011801101d13c160108d709e070dbc2f84f0183be07d277fc28d1c213aee28a8eba86bf0d7c0564ef980323be277ec4db0ac2150a77dc38d14fd38a62378e289df302a46ea4ef78aba1c02774c55f0aa139ee28b83fd09c61824774415182a2378a2fac51b0bcf136473d44ad870212862ee85f4893f12b424f84a108d2179c1d944ad8c3e38e42f084ac9bf734746fd4ef589f2110a0aac155028e108a779cee712a13bc61c3839d146d3bbe1cc8eed870e2ada775c28d0d353b4611a8ed09d73145475c47b3870e1eca774c61109fd3b9e24589549d6717042b986111ad63acc27f4edf88aa0ffc76f4ee587ee111c23a8c5097cb11545f24ee39c760e02770caa907062b0a76fc4f7087128662468a189dbb1234551474b87361d2a76dc3fd1c710e8e1c683a314493b66755838512b13b5e008816a991332240884ed5889a3462769c1d103753b462af855681db136c0764ecf83be1952766c48915493b2e0a384269d93110c21d84591aa13b1e1a98a529d8b029c0134ec3872e0e0c51b4ec1851e0cfa75fc29302ca109a75ec4d309ae254a75dc44d1d7317043088b449d6f0e0c5604e398a2e38e2356c11f0d591b8608f86e08de7113c3794a2b94fe0e2c5154eb1945a3abe1c58a8093e70e5c1c189f29d570e5c1c189309d3b0b94221845c94730e5c1cc838314711d2e1cb83830e953a565ee87571cf30e343a74e67896207ca726c47515cd247627084e71239388e1cc8e198706257a6e2c4471d3917e61e785f8812714840494cc58a6e331263ac46f18e92f6e1a68bda97cf00d45f34bef85922fba0ccc2c703311bce23786f29b3300ac6e2408187963662019c033010138461e88eaa9beb11bc733462d888e18b26f6c0b31c9915c605a85708c0b08943024b1b80a2147c054851d07c22c6a34cc55b0d312d5601e8b549adf156c6b74d2f9a5e025c0078011031a02ac1854daf8a7a14c42a885570982085c1df456b886615aa256c4ad0765366608c83c09b1f14fc29e8d7d82320efc2678d569a5f027c050818d004a0c2a68fc21704ad340e22a850899fb08d42a94cd1837e05ea64ec021001a05aa0bcc14502f1323e266843e991303cc6f681128ad738642b54c83809603aa63ac27f1ccd311e236847708ea29b25efc47911d52f766238bd4949f113c5274ae5889e112c2298ae497b70b0c16a4bd3949a29442448a52949b12342458a4c97a302d40ec4bc19082293e2298894949309fc13e88389427111c227844d149d) (q (ReplayFast.packedGroup 6 0x46436787031d3238f46ad842705163eb45264e3d87a202340964a4d9aae391c10e4a418c361c2c22d88c108aa1114236851709b2290431285e9149a39a43e74a4d8a2e13642e085ff149a20dc529cd0f06a62f4a526c5170c4a17a42478e6910fd29062458ecc91831c2c22a845b0c3613643d18a41118211e43eb4a418a2a294a460c45508b611142e088c093a3182c4e848c18c622904486860b118129062ff8a4114323e9c5264ae3804200941bc4a419d8e343c50e461b8e16186c7e2870b0c361a642ad8f8b11b61364222845b08aa222c4288a470a2e39141a784891481186e447848b11150996381861b04c92b762448adc8c833cdc149828b014e09043204ac5891a2b6a149c3d1090208a479b828d05261b0471e4a478fa2072c416470b821e1c2c4a98e2312e11c2e087870b13f30e6479d46d18da202841ef470b9e2e043e1d88119045227e4386810f0e16291c75b848b07062b1254cc48b13ad291e553848b15551c2e56f848b15c5043e1d889f9021e1c2c11481190e1a237c1e5839909b2291c28b85731ad6122c7be89b2948f2aa44d785151e711c2e1d88229023227e4385870d846a3eaa385c22907620f2c08c810f11be2a6426c87031ea2145c2e085730c2235ac24589cf0e161c340ef84e71cfa13fc0f8839d03ce07a42228157148e0a242124f5189b22b8428a85731ad63dfa54cc3b1023227e454a8ecb09162a624fcc10f04520ec408c89f91f1e3e1c1e58f511f5e145c1c18f3913753ebe0878229076204644fc8f8707963adc7a8cf8f154e3d444d84d6d848235b27c4c5150a2e2bc27c3c9f9021e3e3c26c83b102320f2c1148adf0a2e15cc6b58f7d13993d661a4830a93f30ec408789f90732237c08c83cb04520e345408f51134d27e6087822907620f2c46f811913f20e1c55b89b51ea3145c79cc1df1e7127e61d888e713f226ac0e581df02320f2c11482470b76168c7c44f399f0e351a697c119079634bc1e046c78a2e1702132c6c704ca0f0a1d8c3b11e7225a44a4838712ad3ce61d88f3912a6043c4a18ebd06e20eb44bd4f39821e0ec475e8f171f7e3ce41cc88a7914e24ec17f86250bd23d4279cc39912a13c5e78f894a8c37186c79b81e703d20a22765cf171f2d0ec608783b11106136476583711e660eb442c4f3583be351a765cfa309b23e3c31285e9154e297417f8f5887630ec4765839910bd3b2e543838715590ec608783b107323b2a77cc3ff08493b2e77688db10a2136428c86250bd239ea73ec22909b215cc2d984ff1a8e11140698e7d0c3529861c38a608763212c23f886705fe13641d8447f9d9611fc23888ea9d97296c23988d89d2b34747344e7d8a7a04aa453c8a71f6e22c273dc3711a292b1e0078025052d29a628c8517158d186e381861b08451bae28b86ea91b729a4238847311b529a6534847f120139ae20184011f6138f6114870309021084211828b02923ec25efc46d17bd2b2628c8517151528e61e88481002202341498f0c8f473b74554470983be139c0fc4703899a100c7b346418452087410f83a303ce190237fc0a704811bd65648371152d043e7c583d1090208a408781190d9e1bd42a6821d043e133c26681e900ee0f0c735808d05261e8c09746f58452043c08c86cf07a212041ef80a501520c0c1a586f51c420a2c14682930982132c2678377004e355c1b681550886118a37ac34506060cd2367c4811e720202360c07300f2026c0528e7c821f043c146824c874701d40098fb4849b093451c83a31d291afe02881108d77055432046b19f5a086a126c24d1e6a1bd2320cfb91f61093653e8a97072228a20c4c075003a3d9a087c481049a2f6408781890d6e1afc1cc86b0821f12040878bd91dd6093427d8ef90d82123435d410f87a21204320810e849b3e2c1e88481049a157c37f8eeb17b23c340c4808d002a1b3c38180e904023a2c322838d0c8d1c0e029805103fe044237fc24d07a21204320c09d0c811bd652283851571027604e8eca8c832f640c4cf8b07a212041148f0d1df201cc04684c30a96062410d424d9f160f44240810f1dd6159c5ec8f0d011a093427d8ef9002a1b3c07482031d1619141c18640849b12045ec83d11e1a01cc04681891f8e3bac7c5822909f63be47c9805100a60444126821b02ce38f2367c4d90e121bd437f87050d9e1c0c1b881df089239ea77cc3d109023c347e38073011a3e4c7d84e9595060e2c517410f821e12045ec410f9df2043c7c5856707a212041148f0d00e602340448ca503123b2c7d88fad0042086c07480ef049a28e474a4ef989022f640878f8b0ace0f4424082291e1a01cc0468089194a06247658fb11f5a008410d80ef01d23ebc1268bdd0ec13b2e0548ef906d60cd20c4cecb014e06247d84fc78452132c2678379084e045430d410f8902043c5ecc025002210045ec410f9f16159c1e8848104523c34039808d01123f1c19a836b015202ac7d88fad1d960084201821b1aae03d42108427049a04946d0810e9f8f12041e88f0d011a01cc7c582291df237547d88fad0156008476580f50436355c126812516aa043a7e2c2351add3f0e1868fc186923cc27dfc5190a2e259a7dec4e709ca245a7ddc34907bd3ee6053818c9f6f11fc4a04fb5843a087c03b8fac9f6701d403b821e9f6308a47d68027022a) (ReplayFast.packedGroup 6 0x3f040548287051e353a054c3570152133426783d1066e02347d682a504e51c2e1ed8f30849308a412446e987a208a4366c19d099e0c9e7108327025906761e886cd045206247b38d57043a005c0e2819c8d9b0f6418183c086bf0d5c1af44a187021284377441182b60f12132c4110d9a099404e8a2a8d8307c42228e9088231b34132809d0b7a1ba4516874d0e161d2425384ab14b609ec208809d0a42156c26d82290d81104647d815b08211d2626a87488e17156c26d809d0e151d3626a851912a21d262b98d6b11d6056c79e46e98d9a02742de874d0e9209ec28b84d50ae617ac374474d84ca1b3426a892f0d323d0c46847498a2e13542b98d6b1276266c79688d88da30bfc18d46cd84ca0274366839710811b362de84db0ab608a429086d10d9a1b04440470b8452148436089668d9b0e5c28b84d70ae635ac2f586cd04fe1ba637f86ee8d830f2c36046d189ae14643688397132e235471f89368da30e5c1b8851909ae15cc6b583ad0d9b233c4c88f2d1259186e06e8f3484cb3f1426d855b013a08a42908699088a116424385430796099444086cd1292239430d8a888d9f077c6e246cd89ae16f43f586d110fa145c36742658d32111436688670b7a1adc37484d915361b4413287ca8dd312244a746cd8a321a6422285bd09ae1b3437485730bd6215c1a88e450e16241c0e58a168e1709fc754840d07ee2422374c5bd128225d4458827f06a21ba2366c37109ae1a6422286cd075a1b463e48f1310a51b3e26b827f1e951b0624385428d6f27ec49088c90c37135478945bd91ba29b2149c55b09ea3982124c5211ece355c010802506f2054a076c12b1c1204b204ec09d01da252c076809d0e1625447738947071619f4497410f849228941c7874881db043c08c809d0b7a1c2c4b786b70c3603b44b9829308aa25b230dc67d1db224d21d2c3a5146a0e243a645bd813a16f41c1895c8b7b043c08c809d0a2e1c2c2de8f8b0ab6158c74b8293088a115422d861a8b7b1c2c087809d01da19f475540ed845204641e58d2f118234bc38583cb0a4208a407681190da10ec628b8f46821f043c3608f8b0ab60ec22bac5750b791b06087809d0e161b3c4b78963127e1b044a546cf9f8a3efc46f86cf128222c44a8892906a2072c26b8e450dff111434c46cf9f863efc3678949124222a449d81cb05fe0d444538bb7171a0da405c80ab03ad1b3e2ad84f50d9a122468189648d9b1f94360c37109ae0eb233ec45b0d3119062af867c8a17072c413410f821e1b0428588df013a254426b897d0dd61704318860b1235142e320809d0a15190608786410d830a3451c8481076208a422d8f37084201d45684641891602744aa809d09ae0dc41d689448c370e5c26b88a5123e11cc62a8a528a17122c4b5442d8bc20eba1d2c385073e1d62124c38b074a1d3a087c09d021e24d476c894a821f043c1cb8ef2821f24e42458936813b08a4087809d0c82158c7c5842d02320f2c697850b1ece092400780210d8203a2285c3cb023208a426784c303d20f0c285834903f60c2c00880e9025510b6087809d1f8a043c04e85631f16190430d842d11be158c28484df0d9a3b82216c6eb085a1364238861f0bc21b3c42f82ff09163d52367ce7b09162212216c10f013a19047e285631f1610b453b89a109da237c366c4d90aed1b060fd8d3a885b158c7c5842d0ac613dc28446418e16027430d845b08aa3f14320848b09122272320c7a3072e2f4a216c48b091229ca04ec70b013a1a6430d870b08b610b44f989f1071627da216c61b0e1602742ad8f8b08b6115422288df09b2190428b85c10bfe10b43608351072e0e0c68688d28d83237c2e085ff06a2127435dc1cb0f9519067618eb08c27072c3e744f1809204ba216c7c91a1e0d4c2448a2084cb0bfc26c85170c4a17a429285ab1db60ecc69184b1032a07c204ec2290d9e02741e581191a5e3a5c1498a4d099e0f0c03c86d104c90276367842d013a13c424588850916136437588df0c4a17a4309409d885a1bac04e848b1d9a375c26c88df0c4a17a42448e7b14e5112e1448420813b10b4367861b0452120451c864100ea02741468bd908421aec2668e6b0dfe086a04ec46d0dd61364225809d147e2b4c47f8a0f06a6072c7c2409d8dd628e4320846d00ea0274225828b022a120436084cd1f5a108c36681571eb91b06375848114721aec114821b0482029c71a81571eba123c4e0444b89b217042ff848b08960dc41cb89991d9e2942225caa5140223bc2258a30813b28e41e88481013a39ac21046139b5a299c73d8a84885b1bac367861b09b210b427888df0c262874731890c8c27136431285e90b8218c452044f18e1613dc6a983ff09020f4451c8eeb08461084360828b1f62051421d442d8dd6136430988df0b8218942ff85e90f46346c50e890d14ee2bb456b89d503960d442788371093a10b41084613890228e4320861300ea356c506461397be3e047c88e690c262742320c4810452190268dce691a35356e146842115a33a5c7354a0d8dd6170431285ff0bd21e8c7348ad1141a28ec47d844b8896294a520ca411cd236ac5574a418c1626ba460ca4d099e1c0e7dd83c28d9f1c2c36788df1182145c22a845b088a186c26c85c10bfe122c41b8a530fb51b3e385845b045212041e886c11482)))) (q (q (ReplayFast.packedGroup 6 0x77c6db45ed833a0a3c114870d02320a7c1c385e994d21354054809d15be2ae44b886f5139a15d41fc8748853f08a40ce870d02320a3c53484d501522a5454b88e714fa2a1c4d583f91d8a0dcc14f894a851f17b41cc85ed033a08a4386811909aa02a404e8fa31c4615d414788f31c7e26ea147c36f1f4613542f483f9051e2b522f4c5730c4a22942f48dad138917b60ce82290e1a046426a86650bda3cec5648665071a13544718e3f134d17b6114870d02322b24054860b150506760ce80a90bda1b0436a8eed0a2e11bc26a8573070e35ac4788f2d13691b560ce80a90bda3c7c360c0a9111917b654a8a9711ce252c53e86650e09067604e85750bda0e642f684d5015206747d18e190ae635ac2f58383158223cc0ad8df506fe07da0cec7030bda02a4711819d13a6242c7d28f56833b02a42f68e2309aa145c1fc85731ad617ac0ce815b11e61d34461419d815204641e585ed18ea3cac4d186d70daa067436084cf050e0f0a381c5ed073217b426a80a91412286c495836f0a2e11bc1fc8573114a263a332c47d08de23aa2f6c0a90bda1c0c332470582b60fe422684e51a311c0e26a838d128e2a04471844d1e251b0608c83cb033a07a4381419d82320672332c8ed12a618260ad81cb0c11182e08c828f1519182617089b08bdb19944fb45df87420e1c3ac43c589aa34721c0c5df070109ce0ad827286db1b0434c427383be0fe41b786cc849334242f640a9849202a404e8886849302a426a8273120211f44b7815b0e9e272c0ef824906da29a41e2436d8ac6136c04e83cb090e1c1a124c0a904e625bc4e5890102b611f41248a6903be13541e24249815209cc54a827301521d3c4e5822902321c3457084ed0a2a36044b781df0e0a135455b824906de132c267821d1aae0db472d830301020d2c3058f110c62182456d474f815209cc5088901039625bc0ad8f7a853f056c0ef8e9e84e702a4139829f0a2e0fe47e2848b09aa2b2c3a78904853f02a414f82730f46229c2458904914f072c453848b07f2145c26a874f939e2aec3a78972914f258c7ab89be8f47122c50a474f82b6077c1b986cd89e63504795429f8152135428b846f07f209cc14f86cd115a23dc45f88f106e21d2645285728d9b02a4237851709aa1a642228f131cc6249214fc4d5150e252c53e89ab053e0dcc35dc4f303be350235bc08d17f10a7e4738f2d13550a1e1e5811904520c141438fac84e70f2c08c80a909b6027411482730ac61c3438386b7090e132c2678d81031208746ab8f6704660db400b80ad060602041a58f11053d09ce08c822904e61adc2678189043a355c0e28d6c853f122c56e42738796136c04e82290a42156c2a186bb090d02a613985630152136c04e829f0d9a1d3c26c88a70f461d22453c09d053e02a424586cc8e9f1d3c457897508e6253426b85768d9b2afc1c18aa0853f09cc04e829f0ac6136c24586cd0f4711ac6298a6c8d9b122c28a84d50d991d2628a86cd8b8218c43a4412982b6077c094429f8d9a02a404e829f0dd615d477084d50c3e17842b983f90f4639a454289b306e622960ef84f30be11e8e55989c7151e1d360ef84f31e051c0e11480ec8d9b0274366870309aa15d42bb46cd81521b3214fc2730ac602a435b84c106ee0a7c1148119079603b23a4cdab0c1626e2304c3f70c1109ce04e85750f46027413980a90dd61d24452809d01521bac3a6848b15791d366d685e90c4a13643a648a5813a122c56647a384e61e8c26a80a90dd6229430f85e11b5a39a42458a80914b02a426a86eb0b8218c4305848b13851e8e26a80a904e61bac3d188f5051e23fa3d1c4d50dd615cc30f8d6b0bc21e8c4b58dad12c11e8e0ad8f2b138e36b44de474f89d613b44db474d891625d23a4c979157e2b3c26c828e885b10b430f470b8c1635cc795470389d613b448b46e982b604a2366c961070625522dfc1cb0b7d09ce0548119045209cc35bc3cb02321c0c71b457588da3de2132c4cf04c90a9628b8f4a850f038c046812e84e7133c5264265823208a452642498232388471b830307bd02a67e2809d09b609942ad8c5301521aec124846b04e620bc14387d30ab6136c629846b09b2398a139c273054a1f1c1c587cc854b072c0ad84d9054a0d4c227849d0d6e3912152c65102b6136429285ab1e561ff2139c2731f4215d2124cfbf08d6092449388af1cc6135c4a6424984921b3415288a88d9b13547df8e628d77156c26d8c5307a208a408c86cc8d6f17fc2538e4a8ca3146428b8a3a8c27077c300c15b1d361942139c273119115d626c815b0ae635ac2f581f1095e077c207844f13110ec60e58d0f0aea091a1abc60109390a961cb88a4850f146428b8acc84e70e5c4634249923e0e5c49040a984ca156c26d8c5308d6027412480a902321a6422284d904e60a1c44085190c4a17a46d68874850f136428b82871a4618942f48e690c250a1e14387c50a2e13647898625140e17a46d6428789b2232c7898a0a84e71364564827313fa398c47542738d6e136435d8d22815313d42ad84db0152314a124c7f304ca156c26d8c5308d6027412481190a2e0a1c26b87eb0fc209cc147cd1d1b590a1e4a68949128e22a426a8dad0bd20ec2139ce63115509262ad84db04ca314c27a80a98dd2092405480a50e1502a638581e903ce) (q (ReplayFast.packedGroup 6 0xcde27b8d0280b70ce429e83368003016c00081708e7f07440e780ac8e0b15741e3870480d700fc035473b846e02b239cc55d046e154a382c3d507dd1c0e236847714e906860d0824b043d1bae0438ed28dcf01d403c83c281a3130426180d0874708a4051824107451b8e05780968dc308b470a46d78806058c21146c5826204b40608dbe8d5b009c08a8fb48c272c1c3098af48d2f146c28b89ec8cd301d403b8d568be314d4098418b9e0a062a143c0790be1045e08b82868ccb17642a1462b809e1082309cd931b46065c580460b818e03ba304c0211c4917662ec812c8be3098c01345ed8042360a2dfc4d91d7905de0e381768b7307847364593813e08fa259c0490c55047e08f866889430244321410f8e96043a228c1eb04cd104602680e8880b0f3c77e40c58186031426843f187a20fc21d4cb911c890dde043812c860302b404385f8850f0ddc1df42738fd20e1c3f34233904e0e1c414419d90060e1c400418d846602b200cc0090032014402b829d05e9024e1ba830a8103067404e83cf0aca0fb41f9835906c208a4040809d0aca08d47cc818c81030f8408c8081025a12ec046832f0125099669e8e1d0602350a0cec2650aea09cc26a819d050e0ea475d890c8753135428b83f91162122c45a88c511fe139c305428784e60a1a0cec2650aea09cc1438405033a10447bb8575075110462df8928833b1bac0ce440584e61014208844d073a122c49c861313311046245886a880b101413984fd050e02741e7869d0a620d741f582291cea0f8405583491ada34f47298125078b07fc08643a9889a22ba147c28f11a60ea439d428f87220e5439c4273813a15741e7869d07da0a7c1e283d50a2e09cc147839d070e26547b68930851f0a3c2288391128e184c4d3428f851e24ba202c411080a0fe454083950ea910162028947134e056c7494411870e0e843ae87410e8e1134309440589ca0e5439f815b1da90f161e2839d070e234a1e2c8e30722234214fcef1145a0e44540427384e60e741c38a3284e729ec1c88a2684cb15d41398265050e19941fc8f8909aa0f1414f85ed03be275c78789ba878b13544af8f0f12fd0a1e04e83cf0452046452684cf114e01e46b680a7050d0c9e13e82a484cb027411483cf0a423bf4139875904ca0c9a139c09d04e60f142ae88ed079e23cc1c286d6878b09cc04e88ad0d2e027411484a084e715d41398665013a145c2c9835d0966101420886cd0789164e37e809c8967254c30489fe84e7027411488ad04e61b9c250ce750e0608e46b74273813a157434c8445115a08a41e785211dfa15d426a851707f212cc1398705099e07742dc86010b260dc41f9832f0262034c1d784a10bca09f42f8891309e624c2139c51709aa1ab408f86c504e61b8a259c3f90a2e027434c8445115a15d426a86e10e0a133c0ee85b90c0212cc4a448b1891623ba457c15b16891a5e08f8696914f04641e146e9813e0902332c90b12f6274c7ba8a1a878b0f141d7418d813a1594114823504ae1c3408c8b53079e148410d81bd031a003c00b80250cca121c2a184b50dd119965a98565079e16543768d430cca1a7414d40818232020445347a386de21b22dfc97d116216fc48d47498a2a145c55446bb84fe1d22193c229064d0a1e0f484cf0452046414383c28bdb135435d86cd0ae617446b587a30bda243a143c28701d90a7e47689b1053e2aaa35dcab106de1aea379c15b0f95164e1fc851709aa255c48c893306de13cc2c986f2915b0d7437e45b987aa38da259c947124224540e5837309e612cc2dc8246851f0fe428b8a2513260dcc147432782320c9a208c8fd12d2271451e815b03be09f420848a7813a15941e782291ece04b40078e4307e51e8e27584ed13751d3e27b874e8eb315841e78e4907c20d641f9474f8ac21d3622c85088313158434e40818452046410e82330452062404e81191ece35a400b80ad06060f4c0404705813a157427a855304721c12147c4d5051d1d2613e8a228d7713544e286bb1edd1c161148189013a1c0e2ca86fd8aba1bd61e783f28dd308d410d855d04ae06f42aa851307e51b5e34e88d68dab0dc47ad46cd86e23d4a360c2390aa519962ae83cf0b2a0cdc04486ed07ae02b22cac36106b202b2202c09d0aba0f3c1ea8d8f1e4d04a67b9840e8153101437e409d813a02a4430838710dd02760548129013a15d42ca45e9871a0e6447144119d3637d2147c15b03be1b320cec9d51eda25f2094c0a90732067443540a9833a02a404e812915d2122c5734129815206747c485e90252240c4b8815b1eba2732094c0a9033a04a4487848b121504a60ce812903ba02a42f484d51f120a3c20880a9091625ea147c1dd09aa3e24208897e82530a3c05485e909aa06747c481290cca3a5456a4665815217a424584d51f1225fc0ad85250b563cac4eb41298bd23e2411481190796355c0bf8129045204646ab817f079617a426a8e190b821ba431884a51ae904a64bf812913ad17b64bf8f2d13ad17a623e846f121515de2768576851f02a40ce8f89051e254a14fc15b0e150a3e476815b0cca3d744d8419d833a027414f828f15220e1c55a429f851e02740ce839910c50a3e0ce809d015222520cec29f045206743868119051e29a426a85e91d8a17b455b8959136a2ab423783f90c17) (ReplayFast.packedGroup 6 0x194e6a880a100d9193e3278c1886430c84465464f9ca6306a326c22f010e04c2325c5170a32146c4f5463f89ba2cfa31dcbb508662dea31bc04501d5098e02484dd04c50c9602680ea84c7098c19245e789ba003c5a5449b89b60814597448f90c6225421ec38710e10c8e218842f16ed04e61918f14826b01244974133887a04cc09c81350ed104ce41681330ee910f63968725026e1c4a035c0b700d510a638b83850e310c6e3f08f4d105d075e16182b7181d068605a816f808601b2072c00f004a0a6a00dc0df1e36351a009c0130d02179c0d080e51d02146400984d30146026c22284490d0e17042d7842902de075c2f38311063610f4009851909a615cc6b58449088a123c1ff863f0035123e37b86d30eba194a00dc51909a615cc6b583ab003613e421d443d8d261aac0e5864e863708a418d401b8146007c00d800b00ee01d41d182411b5e088c29f81dd1e323ab20b7c0750c6e089426184cd0e1a122c36c86c30e1e1c240b7843a885303940d086870146026c33181d50852060432c44298bce0bfc03c8077092a330218dce75013906860728013001600742228453089219bc0b3848108523ab414686e481cb004c072863b0906179c28c84d30146026c039807703b219340db8eeb0d3608bc13a866f0d0e0bfc23886070ba60c6c005801b01d601e424d86730c96197406f8c6481cb18ec24784450c9a120c0398077045606dc0dc80e50d36028c00d801d02ea10f417180f502210396115807503420392327c07900e61af4357864f05fe01f461c463b8d1619aa2f3c0730036002c03a863b01a603ac33c83cb025a08a41178e810d1e004c33485e70db60e1c36e46698cd21aca347c51b0a2e1b7a345c45300251a162268f288cd30e1c35a463b8d0e01cc03a81270c9618ec2338c248ccf11b4330c0df1a8d193635080128c7701e403980750c76048c617463b80f201d462d448f802618ec1d08672847f0f3c4ab40138d16004c052801f0566004c052801f088a08fc2b1861c847f198427b864d014a028c04d807300ee111434c8509047e0f7c298853503b2123a330c013088a1984052801f0a6a1872330c4f7014a028c00f8077003a01d46ab84cd02ea3b22326c013014a007c3458d510e9e0aca31bc2250cd116b62428d2085ab11e47314243888a0b2416a40138d16090c05185ad0c96004c37f8241185116b6622801381a6198400980a50136028c31b84450cba077c0f985a10d3216b43478d61086210f4342448f836e026c05181d90cce259c32c4243888a090c072864d0d49090e00980a50136028c222863700ee01d44b0823504862594343868f091e1a124b4cc2d18b1259e0e58cd283cb028c0f2823a92cb130c647496180ee01d44b0496380ee01d4113821e92c3089410f495f890238d20f5c025004607aa4aec481084124561ff891492b3145c23885c0922708bc48949578a3a367a181c30307a60ef24a8c2271a3e06da4a5c485039e1cfc2ca83031a79252610c84d0928f09fc377492d963a24b45de494581be1d9a496c2c31769249e6e9843a82e704fc0b9441388261fa2481c04f1bbe0a6a209c92701a624b408584131ca6240a365cf71110d104e42e80df0ee10c7e23d831f0d96104a4a0c4af03e1017602e8d95027524b6493892d12822e8c0828b4c9283249c42e837f127e0bbc5cc8105168d24fe26e84db08c924e626e804102d6051c0b4853b0a6e2d5469681b692271cfc12b412988ea04a246cc3230166236223ec47d1225170e2e585c2864b0c9414e4937865a387a49ac2df05ca2eba499c3f718a10a9623782a492631eec06f8a96925f1374314478b8f5203743c5492d89ba136c43b8929889a21c23adc3a10eb5249e26d872b10ba0e8443b492586fe217248fc5390a5e0d8c1f9491b8412091c0bf8f209233145c1fc8210922f146c69149158386110a489c15b025108860c38220921b14642b9490b8906108a1abc3570825242629e853f0259241e012801d002e003c11486b0920b051470d46e3878e0f3c08d42778a7a15040db403d807a1b8a124c37107f209fc2cc82ff049100161b98d148007066c00280030b1e16042c58be702c211d41fd827718a110a62408428920714ec29c812a9203048c61148ff889a0a9247ec123185523ee185802301e91e5e15c837f0f2d22464488895088e226a30bc8951ed61fd224ec617093922462268449112123de0208d668c6f18dc05648f581fe2f52472c14b1c35238e116812c91bb0eac08d48d986820d9a46bc2df0555234e12f82a091a300ac02e48cf89ce13944ca48cb86823e52228c02500461142464c04102d6059c2418420918f15841f948c587fe115421141c3829a070c0ba40698c06010404f8068868f00fc0744269868e09a415948c384c63d62460c3c707aa0efa094c8c1094604a2460cbcd09fd22fe1a48308916b134c75c48b18ac21422421c84309122112457c46d08ee215a456c185013912f605b80510979229e16983171be517f623b85fc8ebb037c746420b83c2082a35fc0530d7d1d6615e8d008eab35242cc46178c2e13fa3a5cbe908662ffa1f8c09107e106261e681888ddb15943764747890a3afa377c46f0ddd1d062b08e48822f0f2c08b46d789061b5a34bc5150d2d195626c89768bdb14842f6421189b2084219cc5170ca9))) (q (ReplayFast.packedGroup 6 0x1afc31c4009802a00243194015801218e4745820300131a2432d80090cfe014c028865f0216139c0ef80d30cad0026004805516361afc128824f002a176c33d83cf0e263ad2004c009002e15ac344805700a20ca4388811f0cb6197c17b835d03be19b423b86488caf113434a464984ea196c069897f0ce1176e1cc86708ad7080c2b58638802f11140298051002e042c344865b01a6197c3648618802f005c74b80550033080c12c40178d12005433883a10c71002632d865f0d12047c02b805300a2139c0ef88e70c22168c2ed82f504ea002414686710cda11dc4bf875501a62d22004c64909ce239c30885a30012005c33f816b1e5a195c34180188c93139c47386110b4619243ae867091cf015c02884ff088a0be212cc565045a096202ac0550ceb18e433883890ce91d5606e8e668e8312243f9405580aa047a346c1df12211a0e1178091090a06ea33bc22f0906101202ac0150cbe0154029805103fe196c0ef8e970e9e1d0434181890216123433680d30d1a11dc1ea8d470a3219da00ac05300a20054004864781d6042a322c47b07ee1d5202ac6711d4e015435f83870c89015602a8ea700a6014408886468ad7014c0288015001203a45ee40a789ee143202ac11f0c4e029c12082b500ae01540288cd717f615ac65f444188822fd2278c04d09e11d6626a8ee48d93139427386c883af075c60b87591a09138e27184e7101512ee0e284ba83af2f6c0eb8c12895312a40f984ab09623b8a2f4c5e911e20e1c47348c98d961fb241acc4d02463082329c3c706f1177e2e18ba282eb194c00781748b87170c2268bc08b87293c423417582ea02ac6a84069828a010403486868b0b0c6401b82b704ba19bc2e1828286ab089c10d42c189ca0b02041c31506aa161404143db88ee245a0bcc3a70bbd01a60348178818f123433c406980d2031c0bc428985120f6a063c041018d10662ae869e80d301a40a2804102d60ffc46440c7828a3672034c069018e05e2144c3e10aba154a068c387073221ba063c14513560b8c0a282ef00a226d40098419051210e4249883505de031c08389c0818f0bbc06380d0906b349c6c589a516ae25da119c233106927064da8d2716ae125466649bf8fb2072c41a40c7818e26d46938b57092a3212063c9b5002605140208051018d26d669389bf1382327a063c0c71369270669389a519e126fe5ab89bf092e333a4dfcd8b134a324a4dac28902d526ae020816a934b041403449859bf202ac4c249998aba0fb24cbcc83064a109a4cac04702d5264e28a851b13dd25ae02f896b005a193a4c8c4d901be1a8a0cbccad186a065c658498f846a089410d49898a2a3d72343c68700d9261605c836a92ff12a40f9497d900e203c1cc8800860b14f429883f283c70c140f1497b8abe08d4349497988ee187a4a9c6dd08850a9626a82a49223139c34a478d89a63aca22bc4571d591e2e1ff86aa8e8b01cc0d8444b8dae112a38fc9110f1a037c4c241af809e06ba06dcd5f0649036638f878b01b603644a9471f8eae1c7c06f874492ef336424b8cc692eb135c26c87e692e711b452d44c988ea11b42644191832206c24b8c4e71349132656c8ae707322a7225dc4c309761324267815292df032407a42c189ce13844de41d78582075a375c22d0dd50206204808085b70b6c70346138aca3922294c5290c250c0e1e3830292db0404078496b8056017a1d1c01f07451e261e687888db3157436c4937816624da356ce9d08c9127e28c849e8bb308a435644a989ae12a2296c52d0bb118062398600914b13644524967878e3d3a1d1c00b07451a761e6869c8f1315943c440cf8776033a155cd4505560cea4b2c04b1af501ae083806a8317085c04f8d710316030432649578772350a497c92f058e0afc15c8c0c925f24bc16982cb182124be67d82d91811232e1e6848106ba0a3419a4783838e05ea3b0c09d090a314a3afc40908b909562b283cf045a37bc12a4751879a255a38cc4851c5d1c4e26e8ea08e1f116469c456d87e6349c08543a582b63712182c48b091a2baa0f1caef09122bc20afc3c909020c14145833c800704fc0cd80350b1e000c2c0858b0ada2d745f3815f03c611dc06a8d46833f01f468b819e821f043c1d28a290ea20e4c53e470d809a0a6a384c1eb04d518b6747862c8e03139c37bc4d31afd1b963e583830f991b7e26c86070a4a17cc2d58941081d0c9e23783268db313e41eb85508da71b4c36c88528dbb09ac6a846db80420094563895f05351b6673786d304f22102369ca491cdd1b0e19f83c91baa016a35ec5650e0d01160968045025510362b984a70819172602285c88d6b09ac157468f95ca1a3a357c04100dd18f626c8d228b3309fc2cc43a78c7a1abc1d083a714f91abe31e86af15711ace1ae8d348d5f18f41cd8a828bbf177c3b0875707061d7a2efc6af0bbe1d42357c3991cf109562b2822d04a91aae24184268d4b16ac23c85248d43146426b8e94894312142504693845a095a2f8c5330be11a3e50987828d17042c0fe4687813e05d2167c031059e017a335c3670cd60dac24286fa8d03070c5ab81b88cf31224450417382e61976017865c8ce70ba421b8e55056119be15b81b48cd70d9c1e6836a8cd3358c713855f0e01198e1d58dd482a7054c0c8465d9b2e017a32cc0251aa1) (q (ReplayFast.packedGroup 6 0x22f41a78d0e887b1e841cc8f24884b1304420404d8022023c0268f0c8843099c613417987e605e220cc2390cb50fd616086f68743046473d887e86f70f3c37080c111c5001e003819c8127145c4064007800e11344318387012509ce1148130812724a4003c4530892024c00380d0812711b444c8eeb115d001e003845306f63bac13983cf0a32145c4f688db1102046436c809284e70dec003844509a609cc2d281df07fe07cc79580d302ae3be4756890b09650dee00384491132145c4c789a503be139c22284d30a4a3cd42d580d306f63cac2e8815707ea242c21184b308490bf629885350365056628587ca8037139c401400784e6001c4c784490ef2226440581df0a2e199a003c15908a63bac068800709a622bc00d82fd0a4a16ac7958157060a115a17ec5190a2e236c02888808037114c0ac8eeb115e134c22287671002203428b8e3b0035067e2b283f282b3113443188930eee20244af80df00fb145c79a40138aca1a72003c453099201f40038785070e1e1a003c07d000e1124009894f070e256a009c7f30a2e004c22985750842237c2698419087a05640ab82fd070e24ec454819f12410bf649e89231156067e0e5819e80fb112403e82fd0f4a0e1c3d842fd88a615d4003807d0f1e108446f84d3087a01440ac81571e5616ac29285190a2e1ee203ec3a108a615d4003842111be0d3421e805102b2055c03e85190a2e2b241c38aae80fb134c2b98625132235ac2ea8f2b00f905661ff84f9088a1d6a03ec80d1176266c4d4807d05fe38ca00dc99113aa006a003c00701ab27e43f64007884215d42db80d5000e1dba06ac5171ebe2a52003c453069a1124400844d11be0ad426986251e6a11fc2ea803901aa055c3428a9311d22a8c52c81591afa1ae417e80068d0b111422984f90d0a0ffc3adcef905be10e22dbc42111be0e641c385b70f42037c79a82848b6f145c55b428589fa25f2003c0070b6e0a122bac57508a61e9c1ae875a8f4f09cc224842111be15d41a68445107623ac3d5848b0f661e9a3d5c7b7070e1eaa475c8eb0a2a145c3a48387158523ae0ef84d30a4a19842d58f2b02ae26cc2458aa314b626bc47549b391de297c55289af93a21ae23c7c78f070e1e4241dc83b091626bc1c389b8907726f41c389b28aeb13f47278421089a15d426988db0a4a16ac4e589ac8843114c0098421045603441b1856506b620ec26e84831392147433f8d290aad2726229883b01a2120c1ae88af13921fcc24587f69393236c0ce845309a614941d085ab1e46115a41dc45301a20d7421084fd002620ec448841986b60d8c33f84189077311c27e88db1c9e1134431877710762022264c35d09921d6e775875a899313f422684c913be13f426989c90ae635ac4e58e4e935b3cbc4d649c993920e644d649b789ca139c4db49df8a2e277a210c4210741112e6ed88d288430e5422984fd03fe004c222843d07fe120c22584211a4e044608980bf022110f6226843d10c527be1cc8f5e9203240462749ed8a36145c40f49eb9e523bea4efca9d07322b624edcf1506420bda23fcf2b0b56134c23f852491b7145446d483b83be1982166c56509f233f2121c24317de30241668c1088a7114c41d49d789ba12043a844b38a7e0c142598e1493ab055c4e8c2751df12356236847911a90cae1958294939f02a421d49cb90c61d743bb49c7845e1c4a4e2cdeb0aa12576145895c92e711dc4b94047808e012c09849c3879e15946b249c189061bea4dac46d08ee29c21d0c44910ca0e1c4394395874221741ca872887430e1c1d0872a934b11243f8498f8892219246dc51711411d6e224875b11111ebe1cc8a6081a303444c7438d93b60e344ef42e385c601a46a5447f91b60e6423f47a18f5e1e823adc39910c90c1e183875b14fd0f1e1e38542812f011404b88e28d0b1a144c7c85d071a21824bfc1b3132a06da41dc83d070e20ea4b2c3430db916a62ae83d38ca20fca183c395070e1d4a181c3d3077a0c0c37683070b51257e236889292a7145c449494b879a0fca48cc22f122702441e8812c92231594349425596a6095430948f189aa3142473c4f901521342460c8c111ce0c541898c3a91cf337c18c8c3c918330fc676831719c107960f2867e909335c4471430187ae08dc18045db845e176a423cb5b036521160f586dc9083132c26789528e7f1cfc41d47558986263a39fc847070e20f2289c6130a261bf239dc3d51da11c4627286f6801300244b2444b8012112a12ac00904a91b6e00486da8153002405446c98012252a35fc00912251aee0048e308d630024358468980121cfa33fc0090e75176600485d8850f0024143418d801206322cac0090b290c06004830086bf00241af467b80123eb233ac0091f6919c6004895e8cdb00246ec465f8012396a32dc0091cc9195e0048b508a27002428940ad801202b2328c0091a25009e00480268c9320ec4208475107a1ff442287e306de13cc48c409387aa230404983c08c7312146aa4633848e05fc0e482908bb7121404881b88ad71bfc124432986a233b2128c27f0eb1093e059836680af015c28a8848823f0f2438c40578ca2014441f883b070620f202aca2f0d76292a028c3c700a1014e1ea8e5680a30f544cc4017842e047200ac0b91ba500260048055002a07ec33a40159d4e) (ReplayFast.packedGroup 6 0x346b845a9833a15d400382250abe121c2d484b500a60342300c0d50b7a1d543ae86010d2d08960ce82250d8d0e361c686de8d8f311c363880d0a2e1b7e00d86f68d8f311c27384ff0c22134c36386968bd311d436f4225844a15d40ce8c470e7617a44f684d30e0215cc40687ff0f4a200239dcc47101217a427387a7103517a639c823512c2157c2ab83d70d11089639d822501aa11f42f442258e76067411285bd0eb611f43aec7c30f561f023adc19d0b7a08943ef87ab0fb91d560ef81e10ff1089611285748e77067439d89ea8d6716f4359473b833a15d42de86b3044b089411a873b1d961ce408d8021001a008c7cd84528e7308d4112855f04ad1ace40d851b136e1bda2bac0070e721acc42d886b114209fc2ba47398d66067444b46eb96a60f3c18180ac8d67067462388b48d2f27bc445427b84f61922033c36300ce02ea2d9c1eb04e116a6116875a878b08bc1e244e389c60e1c4b944a5894a0fca272c5150a2e2b0a271c46d08ee298a262c0eb0225025e1e7822d012d0e660628996853f0f3c1bd8848833b0674068829f09ba0f3c1cc8483050a1bec37586130ba213141a286ab12160bac1b34399853e001c1cc828509ca138c32586b289cb001c1cc84e709fe16cc26988df116a23aa1ccc29f000e0a141cc85a900a21a5c35944e389ca138a2d4c09d079e08b408c8909008a390c2e844e596a60f3c4bd85a90e7206f43aa44e3879e1594271897a873313744e184c5084e151c2968d8d1ce10a7e0038399053e024c3ae86f709ca269a3aec093053e1d9c003849d0c4b3ef437b449d81be1e3214fc46d053d0e66142800709a6139c27f86110b660e6424e89730ae63a0c28b8ac90e921cec4f0449d800e139c27f86110b4624343ae8625121a001c27384ff0c22168c3ae85b309a63da43bd4399800e139c27f8611050a134c1cc89731d061bdc28b87490f3e27842af8235093a0894715462588da11dc3cc4399800e139c27f861107321892486c7f308da001c27385a50ded0e0606f83810eb90e3628d838c8c4b1fb44288625111523fe73b8df691fb2d5470681b091f715040dd48eb921a22121e3c565078d23a66fc83bb09411a9e23686a6829f2b8c0a7431386320c4c61948e78a3a239a3d6ccd10d251e7e54a835114b5001642e88671096001442f469f8abe08dc34f479d8f5a1e741b9879e8037139400d487590ce0e1c43a47a386e21e8a3ddcf1d14d51eb61b8836f0f59191613f86448d2b03444468877070621a22f7c0f50215166627f86f70c221464253851b0d2a17bc4ee859913b11ea63dd87a907061ed2467ca9704fe29aa465c5951a7922f62368e4c917709c419e42798bc2342a02ac27900a922e626a8d36893f0bfc24f48ab82ee154a2e4c5c907e505b60b68552915308ec2a948a785ee0664324438d871a0e1c1cc89e4908311ec292483b89aa24ca256c27f095a16623dcce2d0483090410d47b7870a1ea23d9c2eb07e51e3e2458edc8eb7147c720473d9eca1cf468082bf19fd1cf616582b91a0909e639e8279153d1a463488aa684f309e413e8a6e8e7b09ec13e8a5c8a53341c29443c78a3e0f1a34ac5190a3627a2348c27f14e9166e57e818f15f5138e1f983ed01720d141b342d789c60b7416882d7181906660cc86910b3519fe1698bc28c2b23f462b44e389c60b4c1658c1689c7303c16c8d00851f0a3c27145ff80460a6a1a9c353069e2142294ca2306a22912218c67f0aad0a660278298814f158c053442f886210bc5f54001839a16742be85910001090e2ca848683af090c0eb42538a52094a2cdc1990b35138e39e839311e512961a283ec88e72c6458882b716290fa61f4861480e302dc03844499bd23cc2193c4d5064d0fd61fa8a37145a0e0c52143f587ea3b0c1c28ab687eb3abc54a43c58a3e0f2c389429f88ee2682142c29f050a20321cac35d1dfd0a161428695053e1d6c27284e3134e3bac1ce88ce850b1a541428517053e0e5400383c5094a0a7c238899d070e266a1e2c51707ea11cc26983c50b821bdc2ff844913150fd626e8517090608bc11f846d07e9112627288cf0892267234ac007053e145c34a84a508de26b234ac007072a0a7c14289ad0a2e11bc37b83c50f65129637b84e5094a1e3c7de8661134d0f1637b84fd078a1a547de47b389ca134c4678327134d1a56069878c850b0a7c142468580ee01cc744429f8d0a1fcc0ef829f09ce001c34a87b18ef6037c43347ab8a361c0236dcb5503750a7e3d584e7000e13fc30883950d0a168c36d84fd078a0a7a3d5c7ab0d0a3bba3d5c68510cd1e9e28d86f68f4b17ac4a347a194aa295a359c8df0e0116362408eeb051a232c1ae86b304d2163417a475b800e1d6a3c3cb551c1a06ea3c2c37309651d6e28b846d0ded0f161e783c51ca604ac09385350d3a0fcc6f6800d01e91b6e7b187f28d63145c23787008d4f11d4449468588da145c00387008ce306e478481ba8ccf329437c8130850f384414384a088e711cc23888b88cb7021c056457589aa15d2312c4d912b1079611a81e48a17007428545d5897619c22e8c5650de916de1e788c68b4b145c3f9452d8a5614b225dc40112b9084e10984ba881b1354206457588de23fa01bc037114d142e00786da89930d2447d44b389b23cfa23fc51b0d4d114e7d986b08893))))) (q (q (q (ReplayFast.packedGroup 6 0x366461d40cf814a149c06682910bb6192c117891300ea059472880c102c60a1c00a808d0d7610f414583f10122057c6ac844309760e5433b8462819b02342938e51045e244c060807501221374067843d0516057c1f8827104320332067ce51045e244c0608075019e28e435d81ea819f1a0c0de822f1226023429380a509ba04644748152811b39441178913018201d405284c1097e033c04686830baa1aac0de8501051a0a2c126825312ae118c33481ff19b5094e1e884a10cae0ef2126c0cf045e244c03a8e51018212fc3a3808d03d71aac1458027030e35c2046ce51045e244c0608075012210f40af8d711ca208bc48980c100ea10f425d85010122057c0b180cf097e1d1c26184c1014a13740c28595011a159c4738462819f12fc3a384c31ca208bc48980c100ea029404885db0522058c21e828702be37e43228d70814b09941178e51122603046df8265014a39441178913018210f41b5841f1c2236841f8834101220f4424184dd019e07ec22d8f0b0ac6113412940cf84ca0294728822f1226030421e816502c60dac20f83f1019e38441a0841709ba120c1268eeb0d123944117891301820f4431c82911b0a13ec268821903d5093611789131ca203046c289c3049911360e8851f0cd509961b580a507a21374048822f09061a0c72889130182099422686bb084e0a343c3852d17923222132ce51045e244c060809107a2120c13281d708060464295436b8a26029603c809b014a2d4c1b54513897608bc2898e510182244a1b5c4a107e20a341b5420b89b2146c4bc85b1041512a672880d31b7a16842d185b10b7618cc6f1435f89ae12a2046c48506be023414346eb86e62292373c5151a450e3644388710706218a076cc9d008e0e34076816a871b0e340b446b18d621e4a041ccf118da33bc0418c408bbf11942ef44fd868a02b2100c4fd01aa080236fc1690c2e2dc228fc51f0a42008c6b880f516791b262b0850c8d8f13dc7c64595830a061c51c8595050d1b162928f450ded05460a88dbc8c070ffc22a84f70876180c0558d511dbd180626c8e828b8f1ba46f845838c0220ba21ec16502c6009a18cc43d0f51088e33d8222856f1eec52e428386320adc2c185c70b9e0974337828308561d7a001c13f000605c21a3c131025a03041a346bf837206ec0de8bd080a7014c34d466d8a6a14c40e9866d03711ade22a890a83330b5c6fe81988d6b055c23f46b3908a3542358c0df13611a8e26c86a28baf0c642eb866e8d3f0854066469795c6052a349c0fb01fe2f2a135c26b13890e3e1c4838f10c10fbe36e896507dd19963e681cb1051192e0558dcc8bff00342ff430984e20c22322c1c106a9138626a84e08c8302dc1f9462585ae24bc28286b48c3307046b7460f8ab613d4454460b9786166416189688aa337a42a8460589b216e2300c1cb0fa50fbe1a583ee8bc7182c48445a98e42072c3924599986231722bac1771add155e30a82b912d114ae24186708a271b5c01381650ba9100e241840302c6109a275c4db0a3a156c2d643a9972a0ea2076c5ed01d913a61e884810cc9139e23c846d0fad138626b84d91299137e06f8868872f0e0c1cb883c896713a42758872893b1fcc0ad87d6890f1c9c13f872888fb1354322444d845a0712155cd4505560cf2218ca7904fe2aaa216c7af0f410f7624587f2836f01dc03981b687ab061c483405b9a4a016a1dcc0770e890e46021829a86b3035414243338c920e441ce885c84cb024411783d11ca20994096408d87a202347604301822a355a160c22f0d89035622680d4856335446ee834b0dd90996060841083cb0e8400441d79e0e104478641c581c61ada06ac0d105c603540e2801b05c62d4c27e8409010209941ea83d7053e02240f280ad0d3e117400986410c920ac45aa832f0666075a132cb530aca1bb43c48359086107161718b530aca03541e882c1012212144718613038a17e41328951039e16520e2c3d10122238c2428b530d920ee41488911038a232a160c0d505c610242e8835d0c920e74160847d0c1e23ba160c60f12a903560028157058204a406a42c185820b8c204830b00370c040e7801a858300140ab83dd085a0b0423a8d1909c225c2160c47b05823462216c4a3095e36421eec00502ae11d448e8d1907f21fca1d0c0251dad0c065a98613122201444bd8300871b06b4362430b82d20012181c3f709650b8e22682e306060c2c358846f0a2e1274400430b85c61ac43b3430385c611bc28b862485c71fcc40684e70f62186213dc023023508de13f8866844b00141424191881209ea0c5c5270a56147428f83dd07e60d6c1f040978a3210b2029c2ef05c5006e5a98512802f062c00b4005803606742ba8007000a08d40298c470b31014e2ba8005033a001c1128097046e08d40298c470719014e1e58b5300a61c141ea84c10ca20ef43758303061623640e88025032100160ce8c47012e15d400382250abe154c26f8487000a192c37b40058aea001c11280970abe121c2a984f909be130c30284ff0c22178c43a800509120e8442a44878abe154c260855707960f6437386be812f06742ba8007044a16a42438641046a025c30086b2812f15d40ce8007044a16a42438641046a0a7c04b86fc8c8308b42af86930aa6374425a823f0c81025e0598e43012e) (q (ReplayFast.packedGroup 6 0xce58f88d10af6160429b83110d8612ec019812116522d3c06083248be7070448f85dd89b61a522e6c4db10b1070632584b7096a14bc05681c103ca154c2c945b389ba3a1c34481688b4f14e429d852f0a6e03e41c980f11685165e25a852f09b607042a981e28b2b137426d86de8b27136c0f145778c2e2ca22b1c3cf0ac50b8624882e081071484041809c8ac714842b1454789b215da24ec5650a8e13ea207c19b0399047e433811f081b034444f411f8dfe11d40688f330ab6136c26a85930b4e16ac6b585f30a4a103428c84a70a3609fc149840f093a207c08f88568b271fcc2c980df0ef5164e3f98e8d10190ebe36a83ae8b0b03443fa458381a2160c27a889e8b0713d427c848911351316244880c885b034443442b7885a0ada0a7c51d029e22aa1a9c35300ad09de5aa8d2d04ed092e1258c8882230444262426784ce22ea2b3c51d0b663752279cf2b1b72260a217c42f09e5158e1148efc8a8b115427b88b08a5b14746b3444f8b26151a1ccc4dd07311016670841f196504265ee81090e690fc61f887da874b0f5c0464327814e1172149c54505250406080886d070a217a149c85f0202113c193888084a7029c149420d8a46094a080c0d1110a0404441416f87aa1762080c7eb00ae156c34c867d097e111442f887d100a21fc23a81df074a1f3c080847d0cc2213c27587728203145c440408384521012031c56300c60404646406382de158c031852d016a02dc5aa820d19e20f946798de71a8a339416580828ac718d4296cceb02de02dc678852b857e015a106cccf1882064c0cd820d1b8e32d20b7ccf300da00440b78de519d505be0b78ce50a130ae402b44ff89a626aa279cbed0866304a26fc4df0fe909ee08e811b001a09ea277c0910dc1139626a884089c710cc00144538a561fb21b6c36d0fd909ee229827b043d134e6e481ba8443009c33d8220888f351c0f0882087ab0f5404e43e9917a1c0c00a8f8287272cbc5988542871f029c10142838506382a1c4c14513290d2e13f8bf683f707ec6f2426b89b6147427a826a83f70d2c6f584590c39037628c8784814f029c0fd835901ba0e4c1c48057071e1d3c1dec8650912219a1cdc4ef09e6202a1a3cdbb068d037605381fb06b221741cd80dd10ba06241f440dd814e1fa40fd835910ba200c42680dd10e211dc1de88790cfa0e7a1cdc39b10dd0376053884d10ba1fa40fd83590ac6037443984f70a1211641cf40dd81ba111c1fb848d095a0e6c43c87a300a221ba1f4c0a703f60d641cfc39f00ad0ef628a861a873b19fc30a43878f061eb2132cc9d1b7d08961a683e900ad029e31380a7077a029c3138db282e713642ee40d182e603441ce822502ae138c00384d30b82184427f82651f79034606885190a2e1394028852c82e70e1c0688567073a138c0b945678e920144564439d873a0e1c433839d08da145c0b9439d800e0e74540851708da1c044d3439d81a20e7441e8013050914b65578387151514ae6de881888333794798435588320d52289cc7f0866326a274c2a510cd131e29288b90b562502220ccd5088112fe27b874c890f23d41acc72906b21cd41c3872a86b30d64274872f090e12fc1528732897f111434c8737098e14ac25f44c789ee131a1acc4e90e5e144c1ac87348a57111445844fb879e271a274c72b09d21cd41c3872889d313a439b867d09f5144e25f818909f7015c39583850e5113a625f872b0e520e1402b874f098f123439844c1870a015a25fc72d0e520e0c39544b9906204dc3bc44258972109225dc02b1be5014e029845686ef08bc1bb44ab80a235c2250c3ff0d6d11c60838e7e884b131c212446385de23f2226c4710da10a3e15a828e884707ec12a40578e7e192402b884284cb134c362405788aa13dc13288c5090220e41ff890b0f8e14fc29e8ef904ea23543fe80570fc61364458883f06a23cd431186b901a601ec098876a84cb115430184bb04ca361a0f3c1e712fd102626e8ea288030edc4a443f1839620da1dec24d0cf10af658e8bb5057a2eba1cace5d12d50b8e06c82e30e850db679a89cc86d70d2c7744345879a1c621a0c1c31b1606ca0fbc71f03ed0bf6315842285471004213428d8b320b2c30a428b8fba1f040ad8808811f089c0dd82fd011e061c013428987763442138c4dd1381060e0c1802f0b2d09962418be5118a3b7c0278dca82e7001c388411384ca0d642c181d30226081439780fb01fe318c5f8896d1901044e1448465056a11742c1827104ca074c146811303fe10ac0b48caf17e200bc02f81730af2033c2e5843719960a2c151411383fe044c069868d0fdd0a361448465056a1174215858302d2074c17782f105d207fc6578cc9199a332c01d85850cde097461b85cd1aba00f2144c58304e2074c144428b870e218a144c1ff199d09c6003826583a626fc0b4861703fe32ba129c4ab06d90936246848b113107ae01f810701d1079604f8926837b0d1470241639d0e07920afcdc31c15054e20f8902819f328c7298c7c819b2cec59c8542814b136c2ad8760811b197c144401589ba08bc04884e91ca208bc48980c100ea029404881210622064c204808d019a176c148816502c610f435d82870c96096c25d828b02be00546d083f11ab2110c6df828501ee033c4c282b508b607fc44d874b1d4a) (ReplayFast.packedGroup 6 0x3fe00084dd09b60ad4232892c81fb136c26e8113048a05a4215849717662dbc017805f0af215fc2e5859f11a6103c5dc8263164902f606a80370856000424b80bd1765035601b8033000210dc066c497177900c601b80010062030624b8b16806300dc0008031092e2eca018c0370856000426e84b7096a136c21c8465056a00c405e8497006d02f626d8bad1c2603dc1018b9e8063002c29d8537006206ec131849716de2ee4017844b00bd00de005800100662e5c21b8b8b172602f4590803716c200040058b9316062e2c161805705ea098c5c7825f020502f60058b97172600dc5b084dd0a76136c29b807b037601de0688616806f002c26e84db006218fc1c48169170e00a45908193050500ce00584950002124c5c94031809e18fa000c03100660004005803716c22e1c01dc40b09ba136c2474037892a00c2019c03100660b7c22281d4806700cc018c0fd00620d6c2ee403181fe03f40008037007601dc1758031017a0ad402f85790b96366c06682b5198603540da8b74817b000407e80c101fe00dc01d807705d600c405e814d104502f605e8579025102f6005853b0a6e06cc17582b50b96033405e8b7f036a2e02066c2b516d606d45b440bd801605040668b8b170e09742b480bd01ea2d02066c2b509ba136c0ca805f0afe167c0e68245022501de15a8b7105ee2ed4017805f0af2172c4698321177500ee01b80ff01fa0ad4060800100160b9416f8b9716e200c402f85790af6366c2c08cc316f601dc5c181830076119c5dd4077838e002c29d8537029a01dc05981bb03b62d7a03bc07709fa2efa01dc00b05ca2e5c4ed813906222f9c593403781fe03f415a80c10002002c29c853b0a5e14dc215803b05ca0b7c49a803100be15ec2e2826905662eec008825b006e03341bf828106220c5c59380b31c86197c0d9403797763c1c31080f7024200dc593812516bd02fe5b8800b172e137429d84db0a6e06ec59381130c2e0c2c1888be6807703f401d82f7085603042ee835d0bce05dc05f403b885600ea07fcb1d09ba12dc25a84db0d5a03f40008aff0016137429d84db0a6e17741ae8b09038606cc12581fe81fb000426e84db08ca2c745b881c101fd03566618b76818300045b38b0d01aa2e9c07e80c105d62ea2060c0c101fa2e9412e8103805e0ad4215810302530ad402f41038af2172c15040fd81aa000402b80fd00022c3407fc0570016137429d84db0a6e0b4c1638bab17160a54196831103762c8c0cd88ff01ee0a3a07ecaff058e2daa06acba909ba136c172846481832ea401dc4dd09b61172018c031161e00ec57f40018182000205fc3230c7501b6729810a8003079400080d3021601b2000c00109ba136c4488001088a12dc25a843b001613744828495165901b603680bf01aa03f407d8af681fb137413240d581fe02fe26e84db0e6a0804183400182f201b429c853b0a5e14dc00082e501aa033407e8dbf017e2d3207ec1031699035606a817900020b94069810b1ca62d7a06ac17900020b9458e80fd126a0dfc0ab84dd09b61d4c39a81290e4500060bc81a105ee136c26e845d096e12d400089050885000626d84dd00da117421581690326002c29d852f0a6e035459681ff0406091407b825700020d0459540d589b613740368c9d053a081407784dd09b62d1c1bf80fd0eae03543a9429d8216079626e8c9d01e9068626e8c9d01ea2be20bcc057127e079426e834307423542036c06d17320306027800b09ba14ec29b81690742385c14e832d09a501b60ab84dd096e12d426d8b0900da2e8c232845d05ca10ac5cd84430a7214ec297853701820e4c07e8e1280db002c5c2849909b613747278af300d905d644a886904fe2162036c4db000e01667ae880e80170164005805709ba136c0ba84610d1e2c7405a81a100da2ebc00882af05722ed20bac17902e9092e185861682eb016400584dd096e12d426d843b1e8205d42e18b1c82eb02d4036801102e90166153800b00b224fc0e0c05711ae092a02cc00b054e351429c853700b20704155405982f2002c02c805709ba0a5416b42a988ca2ef2153c00b127e002c02b82a7058e2ed2153c00b05ba015a125c2dd05a62eba018c031005e2da20f2c2bd03ca2f1458941e585760b2458741c1826a0cd20bcc00b127d00ce26e84db0b85002e019800b00ee00740398cc51ce50306025863e806700cc0bc80c10a72136c0e082f1033e1a520e0c4b50a5e136c1258553037f034444f848b114505e60bc81bf09b6137429d853702262d643404179896a12dc060803309ba136c22e844305d207fc64440c18a7214ec0bc834709b6080c060835882f3039c29c853b0a5e136c29b817904060e4a0bcc4dd09b60b8a019c0d1006503062d38b08806700cc0608179015a136c39a85390a5e12941d34179896e12d405581e50b2d030626d85390a5e02e40bc4033806603040e041cf887e22420e0c1c1054e03442ca81cf00660aa47a0817a855303440198bb5096e12d426d843f16f610cc44d42a78066075626e84db1e8222420e0c0d10381030605a80b905f100ce06885f301ee00cc06081cf015a12d4154836b0b25030626e84b7096a136c6e881d50b2a07944484033856a137426d80a1016a02e405881d10b66185c2ca8b6f15fe2c7c44882a700663c542e6831516d9))) (q (ReplayFast.packedGroup 6 0x58c0278f3107ce158424181250cfa0f5c6b780a71bc20d9a0b1c1c70679025664e816302160252027c04f002e039c1d081319e6204762b081fa81cf158419b867d0891013e04280db002e013c34c841f02d6014427a851d0329036e49782f500ad021600b86270d32014427a851d0ac201046d088c707d60f3c0ca816b066e19f420b841f0aa2015c357881d04ee041404281ad01b60afc1658c9481b732a415c8caa810b027c053860e802f005c04280b1017202d40e880a109ea158431386990dfa252c46383050a8206e406d84bf01ce27140e740e78c4e008c310820481b7030c2248d790239030e02b88c70ac2252c4978d5f01b61b8c07a860b02161a4c2144085802e186405381d8802f02140f284f50362005c4cc80510749005e04281e50ac2190434c8445010a07940d88051001614642b080c301ce0d8c02b8131066e311c6b7801706ee1b4c0b9838509d2218a0b9c8710ee2213442e81730fd104c607383630d32029c04f808503ca158422f8483024a183a073c0850175030e042836101750256073839d0d261c7438d871704921c52042c0950a7a15040d98237010a08fc1eb83ea810b025411b853d079a15040d983cf0f02080404280c30c4e029c0cd868a81870fac31386990f0213d428e86370c42030c6f581308337189c34c84f50a3a15844b7826b0263073c02b8131033508fe32f8d6e846f0f9c79842018ac21d3c36c8337052a093c08ec74f00ae1b6434c84f50a3a24bc21a84371ade109410980c0812b0ee402884f513320f5c100809f011a02542ed811d0e9e0d9c2db411d8ac20ee44cc83d70402027c04a805109ea02342ed851d09f608fc1a68699088a01ec2708c470016146408e8373046e21542448856846f14641d68623046e224a125c831091220ca11fc5610dea025208ec87310e2213423e885c812b0ee427a899907ae080404f85610d82047402b85610312172431380a70f020254006820581ea1a2a100c0ad0166231a08ec561023a24dc1f9411d89ea0ad44cc83d70a3a060c028811d16aa080416982c7194d08065f182b917c1079629e88fa83b7188420c41d580a2047411c8e0e839f116c05382f50d5203d4192868a839b014400540018002099a0e3c0010acd070e000852c829f00040a741c180020c220dac0010e1106b6000840081db000407641a7800225920d0c00107dd066e0008624832b000434b418380021aca0b1c00102c505e6000842082ef000411f41718002270a0afc0010ea100260008008829b00043b0414b80021b720a1c0010d79050600088e4827b00042284139800223da09ac0010b5904c60008e00818b000406241298002314a092c0011c5d040e00086fa8203000438340ff800206b207ec0011aa903a6000814a81b3000469440d58002150a060c00109a102fe15583431f3902f61e4800a80ef2fcc2b7404d80020f3c2b2822b090a00cc27785ad012224641e3804d0bda05ac3384029814e07f2005c00b014e20ac3f5880500520a4c442806988ea151a014c805020221f428a84d9001600a42a382d508d60b8423b8157118a01a400a884e80d3123447c405f89da077c28a847b0c0213942d781f90b6a122c0a18208806f0d3c02b4029900a04043f58547005200dc02f85611105017e005805f08ea21f202fc33710fe1234080403b84fa015a014c029050900de43d8029006e209c1c18a02806f04dc3b9403380020d12014c0a70017034444140018a7214bc01980290016000426e84db05e20b9c7a08891169900a600580010a7214bc01482f100670fcc2ee402981e6002c00084dd096e12d426d8105174617744488da5005100c608280f280170004005853b0a6e00cc36d8030806724e4000403180022d5400080310066041c02b80d10a7214ec26d8131006e00ec03b8b1f02461edc209403b80162ca4596819b0c9d00de02b84db11da0e14479403381a200c4000800b0a72137429d84db0a6e1abc6528667037603642bb8001020e039a018c5dd0052000426e84b7096a136c01882f105ce2e8c0e7800100620bc45d182ed173201a401d8b648063137426d85de805b0b2c02b40298a7214bc1f940018062002c26e84db006610ac01b800116062df45b98db11b3615e401482b5149e11945cb402980161374703805f00c22d84014802d01ee32740748b2c8003136c01b8033085600c4000800b09ba14ec29b80bd02d232740c9897f001e04f405f849716f205c42c88d9b0b3a15e40e6824501820ad452782a88183017c030802d01ee03a424d40bf8002030201bc037034e00040a38e17009e012c01484dd02d2064c05f80c10a6e14e419f84dd09b6125c5928bad166a1b4c15a8395019b034426f40bf80162e4c5818b21170e057c1674037806610ac0188001001602f45c98b0316c22dcc09f8037172e0b6c2bc8d9b02e102f600080c10062000405e849716f102f601984db017a00bc215800109ba330c2c78d9b0b0215e402f82b5149e03fc2328bbd017e0b3c09a8bae817b000424b8b6e806f00cc21584dd09b6119415a80bd0062002c24b8b0316c200dc5b9407789ba136c03b40bd8062000458b8b7916de00de32e8cc28067000400584dd09b600ca018c0010016137426d80310067117444880cd172d00c601b8001018200cc06a80ff006200dc00080fd0179) (q (ReplayFast.packedGroup 6 0xfa201ac0d11532274a018c117001500be5aa8d2d09fd00ae7958db903ed00a67958db9116d007e290844e8037066402b401981c60a1a003c3d1022a04640eb4005879e001413884830032001c0a18565078a0a7c652859a8033001400a83cf0812120c053801908ae06740f14019800a0f3c1388007058236ec2cd4005800a029c0038018800b001400d818b0c25006e1e78103035606a4053804d000e178c00d86e106f6104463b8031190d006e003838e800b029c1e78007045a199c0028203079e096458581ab02050016053804d000e08b41e7856501da001414a837b0b86119402a80ef1931001e21180070036013400f833300a9007e00d8007009a0a542b2842301ee0f3c1f18193045a048412285c308ca04ec2c485870afa160400f86e1188601fc01a802b197611c4607401f97622d5407f8c0f0c1a32ea00dc00700ae15941e7848304e2102400a83c502860a7c24e808701162d5428f8db5052e0d9c1588472800f0f3c309802f08460f3c0cf836306b6004c00f8029000e006c0c988911c9e2254410842b10b2203c02f88a2803f2d4c0c6801e8053184c1e78029005f062c13840298052004c00d842301a200ba018c157000a05d2017c8950862122c3484029856a03dc1f18121048a04ec2c4857d00c2048407b83e3048a04ec2c485cf0c2609541e7819f00260ad42b2804f005200c40178271064e0b942158c0911a6302c2648bd6809f0ad42b283cf1a4e0c843d982df18263054469842b070e10ba017c193181e366402e8c43005e03fc65d403180ca04146998c9880532c445d880651a65007e2b283cf1222129434440179d0a002a004c6990012005c1298d270052147427a813d004603d408582eb064a158c20d832a802f00a4011801f0c4e029c00480f500a216dc08d8699002e002c28c856112960c9404c868b05de015c01880a712ea1d8c16a87688063166415f8968805300a400b80090d320bac2db8561097e116c13a80510016013c05384e10016146416a803080531a6422280a7002e015c01485b7069a01ac1d88829070a209a035c7cd070a1f2a014c0170012094c6b780290d32029c27a851d0ac201ac038845e80d7002479883cd07ce0a5c021806a80e3105420d839901aa15b4118820f01960302035c01f0012005c2b0894b0132030a027c7bf0f821d8c3e586d5070100a60048561066e0a540048561066e17fc1e6870d0012094c2b080f50ad9007e004826102610026313802900121a6427a8561003e12fc02782e50b6e2714011801100cf03d4323404f8ac2007c25f8017014e1a6422d8009088a014400580db069a0d7428c84e100620ec43df87c10fa61f543e487cd07ee03744bc403186361fec41787e10d9e20c200fcd6f0062013c1a1801709ea14742b08f310aa237740d38183066e007c107823904860362027c0310c4e380c02b8009014e005c2208665070a0562018c00907d616dc06d811d0046076c2f7400980121a64313801700a213d428e856100620ba402b8b55010a15446a28d6f0db20cdc20c814b00221a7c1098d330dfa252c14685710de2049465040318c4e1a64028803105e201c4699806b016e015c5aa8105001a00440278067024e005c0288561046e12941b3809513ae1bc404640958a7e3c32046c017014e015c1a680090d3211142b084a506ce275c3b183b118f2209c13e879480cf014437184ab04e6046a027c1210236155a018c009014e005c0e9804f0062025402b404f802e029c027831b09c215844a58051001614642de82d509c21b5404b40318c4e029c0fe85611296231c2a083cf07d6039c0288023117e00c401083d7002e00f431384f5020e019c0a7808d03aa09ea027c5611296014400b800b0a320cdc02783af0bc225d44bc87c8809f029c005851912ea0b541254031802e00c4378867d009e015a018c017007a189c34c8009012a015c22d8031027104963bf8125032d039e00b830507d60f5c46383cf0ac2252c01e86270012014400584f50a3a1b8c07a81eb01ce00940a7879d05461bc409c82fb03820ecc0ee85e51ad607c43b2414f8ac2002434c80a7002e0144005851907c6155c2cc8615106a25a402b845b097e138418d857502c5039e31388c703d60fac053869901ea1b8c1e780170ac2252c01e800900a2002c28c84f507c622fc07382b508b612fc27081390b32185441a89690636053c0b1c90102c6193c1bf82d50f95058e21985d682731bc463c8c7b024b1bc4189876c81cf231c2b0894b0c4e1b8c1e78017007a015c0428557009d025604a8cb9057232f204ac2bf059632da042c1070df1013e3b783850ee1002634c801709ea14743048d8702d2107c00480e701b604e432988c680131a646d08017014e05a40e9867d00ae107c6c38561066e37f422086091b82014427a851d01ea012c69f80088097042c34985a8802f14742b08017009e012c11b80fe8097005c3138699024a32747988d6f00a2013c743851d09ea02146c583d707ce0e8407a8d4302c605cc0258651047217e40538c830d15012e64e83a1088a002c02b816b0096042c1bc82c1023602520b5c16b01d2109422f417385d60a620b1cf31002e1a6409283a1023a013c1f38d6f1b1612140c4833d08be39642038ef4824b013c79883e707ae1a6400b805109ea1584241841f024a) (ReplayFast.packedGroup 6 0x342068585000206040028150801b0004030800d02390006000808102060064026840d0a2e161431e82328033072439c814a80030204026840d0032145c00081cd0316161426c85250b5601e40668001063101e62c2807907063a3409c40799d1a039a00cc0010b0a13642068517009a0064026806b035901d609e83b280a302fc1b240358b0a1034028803500e711b42064035827600d2028c09501ce11b42a340358002161402880df006a351a028c07f0a8e0142035c12701be03fa027c02111ba0522006c1cd001a001420682ff03c205440f981810b4209e4035400d839a0c442ae84d9040e103417f848902ea13e477b816d001a074c0a583db1982060406c404d88ee01c2022c2290002001c04e80310a7a14c40268909008a390c37a404d800e16fc206803108d60464038801985fe145c6fd842c800f148400381710d29001e119801908f200040a5842d09ae1b9c00380dc808f0fb425281e2806314c4000804e8033000402f400b84fe07ea003c001045205dc04e4001837e148400382350472002c242809107a204d42a580190232085c10a82910002192c6fc86630c85006648c800b837e001c11a8031001608e4026840d0b0a08a400c81190372071c09680730cb500c60df80070016153c11c804d045214841e783d71cea02b4043864d025a08540bc83cf0a9a153c1e983f3034212f423288a6801706fc00583cf1331002e0df8007046a10342c2804d0452006408c81b9001605cc01881c100f201141104019891e01c428b84d505fe0064502882704fe17f200cc46f0a2e13542b985eb003205ac31e84950ddd006617f851709aa065c2fe4007800e06fc2af812a800f0134247840d08de01d40bf8185030e011c0d281a3000e006408c86a1093e049a00cc22900ea011c0d281850346061c003804d091e10341fc846f09aa00640af8e38803306e40964007837e160c2ac8521026a24642f881150cae0064003404780ea022c3418229037e14841e88091090a061c4b18919008e08642ec85830001022e03a818502fe258c20681bf0b0a01342478229011604640dc821d099e0774261800b03aa154c0e382fb0a6202b471480870bf606ec0978d6b03dd022e24783f908de145c26a813d0ae60eb409286eb022d01d602681bf0452086c26180750aa614c40cc40758452086c26181bf00ea14c42a94075837e08a40bb821b0986133c10f811903360134290807503fe211c5e8814101ea042203ac0ab1c0a156201ac1df00690166245840c809b103424580dd0906013407e81b90b06058c2aa404d83fe01641148483081a013432581b30376022c0eb8015090613e43c584571b962452026c0590452120c03a804d037501d6241818f02c6026c11480750cb501361148483031e00540ed81770b0a103402681c906d2136428b81070c7a0bfc1948a04813708a40bb809f115a08e40da84c30ab101660ab840d0a2e1614026805880eb120c03a809b014606dc7d481d882c708a4241816304ea05dc2c284d9081a005415b851705fe397c2fe886082c7040c206819505fe0054114848302ee145c02681bd00f607d40b1831d0ba606a20fac69b03af12240ba41bd832a00540068229090605dc0ff81bd1181063e2c2840d002a01341148521023206e4389818f038e15342a48963043e08740bf8185099e077426680ad03aa021c17d8f15118604bc48a86ab01a605d40ab81f507fa11a20c7c1b9023208a40b98031001601e4265826f031d065600a8070831f120c110843d09e2109a0b9c1190372075a0afc2ff00e1050e0c781730456057c0a1417382ea123c002858502e618b20c7c48f112205d41fb800500e2050c0e6842d06e212b2095c5830aa503260a782d50131030606480c0800b0014053803c8207160c7cb403d819a040a002c0d3000900361a481da800b1b842e880a7000a04ac1ae803d1c86003407a869302160652095c6e10ba202cc2b283cf094a0954053822d02562d54101836702160cbc0c7817083f713542634057858e015a0fbc2d300ad07c6162805683d30b4402b41e785b2015a0f2c38b00ad078e1d583e083b70eac186400b877e002a0ebc3c1001507561e1800a83a30eec00541cf876a002a0e3c3d90015046608c800a83830dd400541b98796002a0dac22706a9007e28e801e814b0024052419b8452066a0d8c47506ad062e0c580d10fd906b679a8124835720041c18806835316fc30341a785e61cf402b419f836a0ab20cec5b900bd057e242815e820f348c083419b83d20c020ccc22703cd065e13f842c81a30344498405981a20162084c0d1021106560688734831b0344223418b81a20db20c1c0d10d6105d6068889a82e703447b5416b81a2233a0b1c0d10a51053e0688992829703444df414381a2078a09ec0d10d9904ee0688f88827303444dd413181a2279a093c0d114b9049606889a2823b0344470411b81a2250a08bc0d114c9041e06889f4820703443be40ff81a21e6a076c0d11255039e06889b081c7034444640dd81a2228a06cc0d11199030e068890e8133034450f409781a229e204ac0d11555023606889e281030344410407f81a21ef2038c0d110b101ae06888f280cb034443b406181a222ca02fc0d10fb10176068880e80ab03443da405181a21e4a027c0d101023e2c44a404d81a2)))) (q (q (ReplayFast.packedGroup 6 0x121a033c021001e00d4563808906c205340334089958e020c01080bb011218dc19881090bde0452041c01b006a028401280d9055a02e405880db01ca107c20d808d044e3d8200dc0d9004a006c563816b0dae003c01080350902020c075812b0282038a095c02102d6003c01a86d7003a03dc04f85d5004a19ec29a812a82db0f7c648416b81b20094072801a806b027c09c803482c70f7c0534089802a022404680ba806b00d405083df004203d404f80a3192100d606880a1004a03641568163013e028c050802501b20ab41b08ac70069058e4a58ac701b5036605080251aa202a404c80e501b2040401a40d981b6027c06c8001020e0d9409c814d0042003c075814181ea0502054c0c9003a008400780a9014200946a8843882bf028432c40a7814e3242018c03110c101f63ff807d10ad0166240845e808b11dc428401f80b20112003c059000d002602c801e80030024000404b80b2012a041c08300010566106800082a701640ac4151866e00020a7c059148d052e45880008287016425c414180b21a2a052c0a5000104f6250800082770164336413980b2183c00041338c060002098c0590c9504be2758000825701643dc412980b22612093c0590d09049602c8240823b15ac000411b8b6e000208bcedf0001045602c8132822723140004109918e0002083c6270001040e02c83a28203016437440ff80b2293207ecf31000103ee5f2800081f3016450c40f78d320002078c0591b4d03b6288800081cf34e400040e39a62000206ec507000103662ad800081a3158400040cf8a0a0002066c5030001032e2808000819313dc00040c780b2285a061c059105d030602c8826817f016441240ad80b21da2053c0590479028e02c823a81370164419409988aa000204bc4590001025602c898c811b01640e9408b80b220b2043c0591061020622d800080ff143c00040798a1a000203ac0590f8901ce02c898080e30164409406b80b207f2024c0590b8d00461708988800701ac639800318e2015c5e7801116aa193c7068c6716662cdc0218c6102a6138c62f4043800234ac04f80430d0e05ec22a80e4800700446c4800100b201ac639843718c21154215801100e22f3c1308b33166e0a6c7a482950092317c188864f0006330c633858f03a616040c98dce80e334ac0508d788023003463781f7179e00440378105189500460388c6700d631cc63781f7179e2d54327850918e219cc6308b33166e00440208c5f1bfe000a038c05918de01ac63981f7179e142463885710022192c6a8406b80d601c424a8c6700b2192c6bc407183e231c2035c1e918dd017602e876e80d30164414402f891a1fc2011c0590fc10036000800d0c4e0194387824c801b000402c802309ee1b1c28685310a6a01a45aa802f0d7e000402c80230d8e01a427b850d0a6214d40178cb30d92074c464800d199900be017816880d300040118d391802015c6738437019e07dc67086c7085601a40d78629196601246618c3f1b3615e46fb402380d60abc01180f5191501ae673805718022d5400081f100ae30042848627187e01646788ce11c1a33345ce8ba108be101420f84e3019e05f4231824d07e101a60358069180101ae07d8c8b12da31aa034c0f701f2322c0788c6a80cb21ac43c80650706223a032c8db0002019442d8069112e01ac3a7889d04a221aa035c86b098221e2034c00100ca216c2b08337113a11dc435887910220e6c1b788db11420ff410887f680cb0004435887903121302030c47708ea267a02ec05d00b2209c09b886080bf0794430405d8002002443587e700ba000443185450f1d0176034880080b3029c00040558f86056c40d404d9f3e0d92022c82710520e0c416403d8356200a01ac0350a1207dc6034035980a015c67a4033849a031c44e4031898221ba00cc0010ac604a41b2401397e207dc664400d83ca1992003c777105e04dc443400581960302000c585085a0194000838301c500060028031000e000400c8013011a1304098400581ba1454018800500e63cd402e4007800e146c03981e10019001e26c803100661474000855f026a10340ce80330002001c0404033808a00cc01880050d2900ce0a78073031900c62c2803500e6103428b8031095e0032018c42d081a145c039803109620dbc6a3803501be0152018c0350062037c2df8073081a145c2b98055114a060a018c5bf00e6103428b85250b563a3409c81bf0b7e01cc2068517006a14942d5800107061304018803d0aba1a72018c073006a103428b81bf09820e0c0c580010066163408940078062001a01ac04500e6161401a804d00ba13642a380c90185013601a804d00b20262026c03501021614026820b09520492026c0730952151c1058096806b08cc2c284d900e6020428d861f0b62103401a805d178e017a01ac58509520002019c0350aba00ca01ec0d108a5006600083cd0aba040416684810285000600083e30d29003601e8d4680030034071840d003219540008071039a0bfc28d89790bc201d200cc55d0002013428e84fb0032046c03585f480330734000840d009a12240ba85bf0b0a0ffc241851b0c0e1ad42e9842708ae09d401b844c801b0034071840d0032018408e81cd09b204f41d64061803210343028000803303b400080610a3616fc16a400d81c6) (q (ReplayFast.packedGroup 6 0x4dc3b2800d0a2e1dea00cc003000e0014014802d003a000c11780010a3a001c002800900321f942798815004a16842d1846b188e16c42dd80d51236020404c8209083e0d940cf817f04ee036a016c975088a11dc01287e70b4a15cc2f5834b00571fbc04083968053000c1178007000a111445780250fce1f941a887f3004e1fbc04c84890fe1009e13f831f023a01ec0dc8119025900967ae851d00121464253851702b206e44e38892800700044ba8005011a000c37287d080070b540e58b630c5e05a45c4808103ee000c58240078126001a00ac0ad026a02fa003c0070fb9004e6a687f1012e00ea003c005088a001c04c84c51015001e2f48808800b009c28a800702ae00b40188005001a11d423c80151012004c3e04015804e14540038157005a00140068475006200440058013018500160168027000e055c38580048017136403a86a51e5500160028033013a00b44008005045203dc08180310066009c00381570a2a004c0128809188e002c3ff400d80ba136429286a30b563cac0064013800a089c01a4005805a1364013800702ae1454002852508fe16ac79587f8800b00b4013800702ae11d423680050082004406340058052004c015822f08d6049c23b802d000e055c00a8005008613ca020c475005200ac0168061012a12a44c34005802a0012014c02d004e001c0ab851502d218246e08041008e11e4014804301920ffc17e8167028a273a023c4d90a4a11fc2d58f2b00520b54039404189b2145423585310b8218c40a880408057001c0ab802d0056009c28a84d90b56149423685a30b761244123809a8087009c28a802d09b216ac292846d0b4616ec248824701f101062598d74806b001c009848301f6045c0938261006a00160b2848301f6045c1308297000a10f201aceeb0265001e003803382960324018c0f70065001e0138007006200d40168041027a005424689b50a8d0106018802d004e1a9c2a3403f8916026a01ac02707ba139c0188547004d00c600d8026800f00c401388070eea21843f680df0a2a3cd4235847508da001c0898ac4806301740168031006a0e0c3c84035804e151c236877a806304dc1c18068805b0f74013c0f700c9009600983a101ee12147288091038a386c0b7804909a500161ff81510a4e03240628053000a042a010c13f00ed007605581388037122c406400981ba002200cc0cf0011004e0358008801b25143ee4003903a37046c386090082000c013400980320324073809700f2034400481310252006c00680131af2089200cc24d0031006e098801a80130324073809700f2034400e800916aa041c0108031004a14ac016826d001900c66a2805a805b142467140258012008466e802d03d200340318d33007e31a402389248043349c00683e500610026004804710e612241fa4009819201e42998531004201440068497001100860838225001a09b46748057180500761a983650019006e05a8d2d16aa04ea00cc10700c9004e01681e717f9003e060881702a6245a004c00d03ce2fc2001c021002602dc00c800f003a000c0af8009061e006c091800d01ba00941c88ac7008602647c585130ef1008600980b7003a02bc1878c1e803b004c0578019001e0c3c0af804d0a563072007c021002602dc012800f003a19ec02580eb006a04041ea404d8042004c05b8019004a003c00e867b00960f94295802d001232541c88ac700de043406e8f8b1892048c3ba404b800204242a086e301fd006604f81390031011e260805e8037326c2848c968033027c0518009002602dc0508025003202641c88d51009a33e42848cf68033004c007806f0036041401081eb008e027c05180af016e028401282ad0096252c084811b158e1b8c00c804d000633e43cb8cf6809b00b42958cf4809702840b1401b8026003c03780b70142008407a810d01d6046c1ef801a808f004c05b800901ba02d404f80a312ed002602380f7002602bc05b80a1004a003c0378105020202a415681a707222b1c2858481009603dc08080090142009429980cd067603a433181cf1921012e4a5816c808f03dc00980b70142027c012802101da038c03f8d5107be14c429a84c3034e03d41c88155024a006a01ac085020d006e08380a6803325a429585988027006c06c845f003600d4050802501b20ab4010801d001e1aec03380db0166022400984270a7a01641b280010032242402381188033019c007801d00421aec009842701b200d400d80a1004a0ab406d805906ca000429f80eb02020094010800f0cea01b4058401381b200d400d80670142009415680db0112100c0078021083a0064075804d009e0094007801d006a19ec0a3802112ce0fb4041801b0a42088c1db80e9019e3224079804b0025013e0008100809b019c050802501b20ab406d801b083a00d4044801906ca013c0268403001e198c047858301fa073c0e1408f81b202840338025055a036c00d841d006a022400c8365009e013405c808e809f150402780bc8173033c644810e811f02840128663001e00d40a3801d1f26074408082228113100c007801d00421aec05085310a6614d406880cb084e01340a48f93013a0a22033c00f003a008400d8083006a0094563841f083602241b0806701ba023c04e811106b20e7c02e40678042019c058c0ef00d6) (ReplayFast.packedGroup 4 0xe5c04b8898802b146400b400b93da0004002844504fe000c2e0847d11e216bc25183fb001600840fc400b900e002c405401380020e32008c0df002220244a98f348023000401e800101be048479a8517023d00360038001003d002e04b8396800f001c01f8064800f000c003801b00c9001e032897503be145416a8547091a001c6b084911aed001e23a813f0922330c123858f0b76162c2d1816100723a32001c0070006019400580110006019428a8005088a1f9c00687ef091a004a006c00300ca001404c802e8017008c060800300ca145400381df00160064330400b81e2000c0328515000e002c0c980c1000a00242228015001a030c13f834b091a17dc04385ab012e3c0401b80e1063e36a40d8400d80520012001c007000a002428e8003001a02b401280010116008c23f8071014a02fc1a882290182111401480c3004e026a014c099010e122404d40258046148c23b8015001500360018005001a0066236809a801b030401181210002022c00684a7072e056404080c2800700040038005000600643f68025005200b6236888a804b00043f6812f008a0092014c00d003b145c445401980060064097801d026e1d9200ec003003204bc02e8007000a077c09b8397012e02040a18dc50eed006600c805d003a0e0c426401d88ee))) (q (ReplayFast.packedGroup 3 0x3c0008975072e1f4400e82d4801f0174052800e802325d40038009011a00040018005088a004c00a86f302a6212c43183510102004200ac001000600141cb80810dca056c1c64013811a000c0028445119221440a78081006e00461b283a880130004002800901020264005839711121224445400b81320ef2004c51d000a0024005805d10c604d44258867088a0a942448191012e2192005c00b002200040028013025e1dd43bd8489072e025c3bc4013800a11143ff885300fa214442b81df072e0a9404b837d06722152005c0050006004400084450026057413f835f054a034c0f680d700161dec445801508fa) (q (ReplayFast.packedGroup 2 0x2623a80010fda1f9c2228397012e1fc42d2883a800f0f74001c005000e00040018475001202041c6400980061a9c00280070002000c00583970059000e0068007000225d40018005001200440078013012e020414586cb002a146c02a80a5026e1bc200ac2d50c3e3cd43ea87d30eb20df4181401392ea) (ReplayFast.packedGroup 0 0x500061f9c003806500021fb401587e7001200ec04b87410fe1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21502 : (runProg 6 (evenMask 217) (s21502,get4 s21502 0) p21502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h15 h16 h20 h28 h30 h44 h46 h55 h56 h64 h80 h84 h90 h91 h106 h107 h117 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u13 := (R u16 (R u15 (R u7 Z707 7) 15) 16)
  have u11 := (R u16 (R u15 (R u7 Z710 7) 15) 16)
  have u31 := (R u16 (R u15 (R u7 Z713 7) 15) 16)
  have u47 := (R u16 (R u15 (R u7 Z714 7) 15) 16)
  have u108 := (R u44 Z2242 44)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s21502 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5616 u106 106),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u121 Z2541 121),(R Z6843 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3828⟩,⟨⟨(R (R Z269 u5 5) u8 8),(R (R (R Z5168 u20 20) u84 84) u117 117),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1734,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1734,Z1734⟩,⟨(R u126 Z2815 126),(R (R Z7238 u11 11) u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨Z574,(R Z5294 u117 117),Z574,Z574⟩,⟨Z1898,Z5984,Z1898,Z1898⟩,⟨Z3102,Z7810,Z3102,Z3102⟩,(R Z4636 u117 117)⟩,⟨⟨Z1032,(R Z5418 u91 91),Z1032,Z1032⟩,⟨(R Z2161 u46 46),Z6466,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3373,(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5113 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1498,Z5658,Z1498,Z1498⟩,⟨Z2607,(R Z6918 u13 13),Z2607,Z2607⟩,Z3874⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5778 u106 106),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u57 Z2936 57),(R Z7312 u13 13),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4236⟩,⟨⟨Z652,(R (R Z5342 u90 90) u106 106),Z652,Z652⟩,⟨Z1951,Z6058,Z1951,Z1951⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨Z1103,(R (R Z5460 u91 91) u117 117),Z1103,Z1103⟩,⟨(R u44 Z2258 44),(R Z6551 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3563,(R Z5014 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5132 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1604 u79 79) u91 91),Z5688,(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨(R Z2664 u119 119),(R Z6999 u28 28),(R Z2664 u119 119),(R Z2664 u119 119)⟩,(R Z4010 u106 106)⟩,⟨⟨(R u65 Z418 65),(R (R Z5218 u91 91) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1824,(R (R Z5812 u107 107) u117 117),Z1824,Z1824⟩,⟨(R u121 Z2956 121),Z7637,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4310 u90 90)⟩,⟨⟨(R u1 Z817 1),(R (R Z5369 u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2007 71),(R Z6190 u11 11),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3209 126),(R (R Z4790 u90 90) u107 107)⟩,⟨⟨(R u71 Z1163 71),(R Z5483 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2345,(R Z6714 u11 11),Z2345,Z2345⟩,Z3620,(R (R (R Z5058 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z5150 u20 20) u84 84) u106 106),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u65 Z1689 65),(R Z5718 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2716 u84 84),Z7102,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩,⟨⟨Z460,Z5266,Z460,Z460⟩,⟨Z1847,(R Z5849 u117 117),Z1847,Z1847⟩,⟨(R u57 Z3019 57),(R Z7743 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4474 u106 106)⟩,⟨⟨(R Z887 u20 20),(R (R Z5389 u90 90) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2071,Z6358,Z2071,Z2071⟩,(R u126 Z3302 126),Z4887⟩,⟨⟨(R u57 Z1242 57),(R (R Z5547 u106 106) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z6771 u13 13),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,Z3733,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5623 u107 107),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2560,Z6856,Z2560,Z2560⟩,Z3835⟩,⟨⟨Z288,(R (R Z5173 u20 20) u84 84),Z288,Z288⟩,⟨Z1741,(R Z5762 u106 106),Z1741,Z1741⟩,⟨(R u56 (R u55 Z2826 55) 56),(R (R Z7250 u11 11) u28 28),(R u56 (R u55 Z2826 55) 56),(R u56 (R u55 Z2826 55) 56)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R Z593 u80 80),(R Z5303 u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1919,(R Z5990 u28 28),Z1919,Z1919⟩,(R Z3118 u108 108),Z4666⟩,⟨⟨Z1060,(R Z5431 u91 91),Z1060,Z1060⟩,⟨(R u44 Z2246 44),Z6503,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3471,(R Z4946 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5118 u20 20) u84 84) u107 107),Z35,Z35⟩,⟨(R u126 Z1536 126),(R Z5665 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2612,(R (R Z6923 u13 13) u31 31),Z2612,Z2612⟩,Z3878⟩,⟨⟨(R u71 Z329 71),(R (R Z5198 u90 90) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1797,(R (R Z5785 u106 106) u117 117),Z1797,Z1797⟩,⟨(R u57 Z2943 57),(R Z7372 u13 13),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4252⟩,⟨⟨(R Z700 u80 80),(R (R Z5348 u90 90) u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1961,Z6114,Z1961,Z1961⟩,(R u126 Z3197 126),(R (R (R Z4758 u20 20) u84 84) u106 106)⟩,⟨⟨Z1115,(R (R Z5465 u91 91) u106 106),Z1115,Z1115⟩,⟨(R u44 Z2262 44),(R Z6594 u31 31),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3569,(R Z5019 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5137 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1633,Z5693,Z1633,Z1633⟩,⟨(R u56 Z2671 56),(R Z7046 u11 11),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R u65 Z427 65),(R Z5237 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1828,Z5821,Z1828,Z1828⟩,⟨(R u121 Z2960 121),(R Z7689 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4334 u91 91) u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z5374 u90 90) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),(R Z6206 u11 11),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3243,(R Z4839 u106 106)⟩,⟨⟨Z1182,(R Z5488 u91 91),Z1182,Z1182⟩,⟨(R u126 Z2382 126),Z6720,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3641,(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u65 Z1698 65),(R Z5734 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2744,(R Z7130 u28 28),Z2744,Z2744⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5272 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1854,Z5862,Z1854,Z1854⟩,⟨(R u57 Z3029 57),(R (R Z7751 u28 28) u47 47),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4500 u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5395 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2080 u120 120),Z6370,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3317,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u121 Z1280 121),Z5560,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2488,(R Z6808 u28 28),Z2488,Z2488⟩,Z3739,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1476,(R Z5634 u117 117),Z1476,Z1476⟩,⟨Z2585,Z6864,Z2585,Z2585⟩,Z3859⟩,⟨⟨Z293,(R (R Z5178 u20 20) u84 84),Z293,Z293⟩,⟨Z1754,(R Z5768 u106 106),Z1754,Z1754⟩,⟨(R u56 (R u55 Z2882 55) 56),(R (R (R Z7262 u11 11) u31 31) u47 47),(R u56 (R u55 Z2882 55) 56),(R u56 (R u55 Z2882 55) 56)⟩,(R Z4190 u90 90)⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5313 u90 90) u91 91),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1924,Z6000,Z1924,Z1924⟩,(R Z3123 u108 108),(R Z4716 u117 117)⟩,⟨⟨(R Z1075 u117 117),(R Z5443 u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u44 Z2250 44),Z6513,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3501,(R (R Z4957 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5122 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1547 u90 90),(R Z5671 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u55 Z2620 55),(R Z6927 u13 13),(R u55 Z2620 55),(R u55 Z2620 55)⟩,Z3882⟩,⟨⟨(R u71 Z363 71),(R (R Z5204 u90 90) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1816 u107 107),(R Z5794 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2947 57),Z7517,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R Z704 u80 80),(R (R Z5354 u90 90) u107 107),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1968,(R Z6132 u28 28),Z1968,Z1968⟩,(R u126 Z3201 126),(R (R Z4763 u20 20) u84 84)⟩,⟨⟨Z1123,(R (R Z5471 u91 91) u106 106),Z1123,Z1123⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),Z6624,(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,Z3589,(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5141 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1650,Z5701,Z1650,Z1650⟩,⟨Z2680,(R Z7056 u13 13),Z2680,Z2680⟩,(R Z4084 u106 106)⟩,⟨⟨Z436,(R Z5248 u106 106),Z436,Z436⟩,⟨(R u44 Z1832 44),(R Z5828 u117 117),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u121 Z2964 121),(R Z7698 u31 31),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4344 u91 91)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u56 Z2044 56),(R Z6244 u13 13),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R Z3258 u119 119),(R Z4861 u106 106)⟩,⟨⟨Z1222,(R (R Z5499 u91 91) u117 117),Z1222,Z1222⟩,⟨(R u126 Z2394 126),(R Z6750 u11 11),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3649,(R (R Z5066 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u65 Z1704 65),(R Z5743 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2780 62),Z7153,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z5278 u107 107),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1863,(R Z5871 u117 117),Z1863,Z1863⟩,⟨(R u57 Z3033 57),(R Z7761 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5401 u90 90),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u57 Z2089 57),Z6394,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326,(R (R (R Z4912 u20 20) u84 84) u107 107)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R Z5588 u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6829 u28 28),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3778,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5108 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1490,(R Z5643 u117 117),Z1490,Z1490⟩,⟨Z2596,(R Z6884 u11 11),Z2596,Z2596⟩,Z3864⟩,⟨⟨Z298,(R (R (R Z5183 u20 20) u84 84) u117 117),Z298,Z298⟩,⟨Z1761,(R Z5773 u106 106),Z1761,Z1761⟩,⟨(R u56 Z2891 56),(R Z7270 u11 11),(R u56 Z2891 56),(R u56 Z2891 56)⟩,(R Z4214 u106 106)⟩,⟨⟨Z635,(R (R Z5319 u90 90) u91 91),Z635,Z635⟩,⟨Z1937,Z6012,Z1937,Z1937⟩,(R u62 (R u57 Z3130 57) 62),(R Z4742 u107 107)⟩,⟨⟨Z1082,(R Z5453 u91 91),Z1082,Z1082⟩,⟨(R u44 Z2254 44),(R Z6538 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3531,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5127 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1594,(R Z5678 u107 107),Z1594,Z1594⟩,⟨(R Z2660 u119 119),Z6986,(R Z2660 u119 119),(R Z2660 u119 119)⟩,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R u71 Z370 71),(R Z5211 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u44 Z1820 44),(R Z5800 u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u121 Z2952 121),Z7541,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4288 u90 90)⟩,⟨⟨(R u16 Z777 16),(R Z5362 u90 90),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1973,Z6162,Z1973,Z1973⟩,(R u126 Z3205 126),Z4772⟩,⟨⟨Z1127,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1127,Z1127⟩,⟨Z2336,Z6654,Z2336,Z2336⟩,Z3614,(R Z5032 u117 117)⟩⟩,⟨⟨⟨Z141,(R (R Z5146 u20 20) u84 84),Z141,Z141⟩,⟨(R Z1658 u80 80),(R Z5712 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2700,(R Z7061 u13 13),Z2700,Z2700⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z452,(R Z5258 u106 106),Z452,Z452⟩,⟨(R u44 Z1836 44),(R Z5839 u117 117),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7736 u28 28) u31 31),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4368 u91 91)⟩,⟨⟨Z869,(R (R Z5383 u90 90) u107 107),Z869,Z869⟩,⟨Z2058,(R Z6268 u13 13),Z2058,Z2058⟩,(R Z3263 u119 119),(R Z4869 u107 107)⟩,⟨⟨(R (R Z1233 u84 84) u120 120),Z5534,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2441,(R Z6757 u11 11),Z2441,Z2441⟩,Z3696,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1723,Z5752,Z1723,Z1723⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7207 u11 11),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R u16 Z557 16),Z5287,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R Z1869 u108 108),(R Z5962 u11 11),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z3055 121),(R Z7777 u31 31),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4576 u106 106) u117 117)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5407 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6430,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3351,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R (R Z1363 u28 28) u31 31),(R Z5610 u106 106),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u57 Z2512 57),Z6837,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3801,(R (R (R Z5088 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5617 u107 107),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2542 121),(R (R Z6845 u28 28) u47 47),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3829⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5170 u20 20) u84 84),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1735,(R (R Z5759 u106 106) u107 107),Z1735,Z1735⟩,⟨(R u126 Z2816 126),(R Z7241 u11 11),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z575,Z5296,Z575,Z575⟩,⟨Z1899,Z5986,Z1899,Z1899⟩,⟨Z3104,(R Z7824 u47 47),Z3104,Z3104⟩,Z4654⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5420 u91 91),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u44 Z2243 44),Z6486,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3375,Z4931⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5114 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1499,Z5661,Z1499,Z1499⟩,⟨Z2608,(R Z6919 u13 13),Z2608,Z2608⟩,Z3875⟩,⟨⟨(R u71 Z325 71),(R (R Z5192 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1790 u3 3) u39 39),(R (R Z5779 u106 106) u117 117),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u57 Z2939 57),(R (R Z7322 u13 13) u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4238 u117 117)⟩,⟨⟨(R u16 Z663 16),(R (R Z5343 u90 90) u107 107),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1954,Z6074,Z1954,Z1954⟩,(R u62 Z3181 62),(R (R (R Z4752 u20 20) u84 84) u90 90)⟩,⟨⟨Z1105,(R Z5462 u91 91),Z1105,Z1105⟩,⟨(R u44 Z2259 44),(R Z6562 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3564,(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5133 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5689 u117 117),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2665 u119 119),Z7014,(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R Z4012 u106 106)⟩,⟨⟨(R u65 Z421 65),(R Z5220 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1825,(R (R Z5813 u107 107) u117 117),Z1825,Z1825⟩,⟨(R u121 Z2957 121),(R (R Z7643 u28 28) u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4312 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5371 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2010 71),(R (R Z6194 u11 11) u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3210 126),(R Z4793 u90 90)⟩,⟨⟨(R u71 Z1167 71),(R (R Z5484 u91 91) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2346,(R Z6715 u13 13),Z2346,Z2346⟩,Z3632,(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨Z178,(R (R (R Z5151 u20 20) u84 84) u106 106),Z178,Z178⟩,⟨(R u65 Z1692 65),(R (R Z5721 u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7118 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨Z477,(R (R Z5268 u106 106) u107 107),Z477,Z477⟩,⟨Z1848,Z5852,Z1848,Z1848⟩,⟨(R u57 Z3020 57),(R (R Z7745 u28 28) u47 47),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4478 u107 107)⟩,⟨⟨Z897,(R Z5390 u90 90),Z897,Z897⟩,⟨Z2074,Z6359,Z2074,Z2074⟩,(R u126 Z3303 126),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u57 Z1245 57),(R Z5549 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2454,(R Z6772 u13 13),Z2454,Z2454⟩,Z3735,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),Z5626,(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,⟨Z2576,Z6857,Z2576,Z2576⟩,Z3837⟩,⟨⟨Z290,(R (R (R Z5174 u20 20) u84 84) u117 117),Z290,Z290⟩,⟨Z1744,(R (R Z5764 u106 106) u117 117),Z1744,Z1744⟩,⟨(R u56 (R u55 Z2827 55) 56),(R (R Z7252 u11 11) u28 28),(R u56 (R u55 Z2827 55) 56),(R u56 (R u55 Z2827 55) 56)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5308 u117 117),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1920 u117 117),(R Z5992 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3119,Z4670⟩,⟨⟨Z1070,(R (R Z5434 u91 91) u107 107),Z1070,Z1070⟩,⟨(R u44 Z2247 44),Z6506,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3489,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5119 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u126 Z1541 126),(R Z5666 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,(R Z6924 u13 13),Z2613,Z2613⟩,Z3879⟩,⟨⟨(R u71 Z332 71),(R (R Z5199 u90 90) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1813 u107 107),(R Z5788 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2944 57),(R Z7378 u13 13),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4264 u90 90)⟩,⟨⟨(R Z701 u80 80),(R Z5350 u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1962,Z6118,Z1962,Z1962⟩,(R u126 Z3198 126),(R (R (R Z4759 u20 20) u84 84) u107 107)⟩,⟨⟨Z1118,(R (R Z5466 u91 91) u106 106),Z1118,Z1118⟩,⟨Z2295,Z6602,Z2295,Z2295⟩,Z3570,(R Z5020 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1637,Z5696,Z1637,Z1637⟩,⟨(R u56 Z2672 56),(R Z7048 u11 11),(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u65 Z428 65),Z5239,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u44 Z1829 44),Z5822,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u121 Z2961 121),(R Z7690 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4336 u91 91) u107 107)⟩,⟨⟨(R u65 Z847 65),(R (R Z5375 u90 90) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2021 71),(R Z6212 u11 11),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3244,(R Z4840 u107 107)⟩,⟨⟨(R u56 Z1197 56),(R (R Z5490 u91 91) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u126 Z2384 126),(R Z6731 u11 11),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3642,(R (R (R Z5063 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨Z189,(R (R (R Z5156 u20 20) u84 84) u106 106),Z189,Z189⟩,⟨(R u65 Z1700 65),Z5736,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2772,(R Z7132 u28 28),Z2772,Z2772⟩,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5273 u106 106) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1856,(R Z5864 u117 117),Z1856,Z1856⟩,⟨(R u57 Z3030 57),(R Z7752 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4516 u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5396 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2081 u120 120),Z6374,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3318,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R (R Z1282 u90 90) u91 91),(R Z5562 u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6811,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3763,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5102 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1484,Z5636,Z1484,Z1484⟩,⟨Z2586,Z6867,Z2586,Z2586⟩,Z3860⟩,⟨⟨Z294,(R (R (R Z5179 u20 20) u84 84) u117 117),Z294,Z294⟩,⟨Z1757,(R Z5769 u106 106),Z1757,Z1757⟩,⟨(R u56 (R u55 Z2884 55) 56),(R (R Z7263 u11 11) u31 31),(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩,(R Z4192 u90 90)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5315 u90 90) u91 91),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1925,Z6002,Z1925,Z1925⟩,Z3124,(R (R Z4733 u20 20) u84 84)⟩,⟨⟨Z1076,(R (R Z5444 u91 91) u106 106),Z1076,Z1076⟩,⟨(R u44 Z2251 44),Z6514,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3505,(R Z4964 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1581,(R Z5672 u107 107),Z1581,Z1581⟩,⟨(R u55 Z2632 55),Z6953,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3886⟩,⟨⟨(R u71 Z364 71),(R Z5206 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1817 u107 107),(R Z5795 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2948 57),(R Z7526 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R u16 Z770 16),(R Z5355 u90 90),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1969,Z6149,Z1969,Z1969⟩,(R u126 Z3202 126),(R (R (R Z4764 u20 20) u84 84) u117 117)⟩,⟨⟨Z1124,(R (R Z5472 u91 91) u106 106),Z1124,Z1124⟩,⟨(R (R Z2320 u13 13) u46 46),Z6634,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,Z3591,(R (R Z5025 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5142 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1654,(R Z5704 u117 117),Z1654,Z1654⟩,⟨(R u56 Z2683 56),(R (R Z7058 u13 13) u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z4104⟩,⟨⟨Z440,(R Z5249 u107 107),Z440,Z440⟩,⟨(R u44 Z1833 44),Z5831,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7702 u31 31) u47 47),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4352 u91 91)⟩,⟨⟨(R u65 Z854 65),(R (R Z5380 u90 90) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u56 Z2047 56),(R Z6245 u13 13),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R Z3259 u119 119),(R Z4862 u106 106)⟩,⟨⟨(R (R Z1230 u84 84) u120 120),(R (R Z5504 u91 91) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2429,(R Z6753 u11 11),Z2429,Z2429⟩,Z3675,(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1706,Z5746,Z1706,Z1706⟩,⟨(R u62 Z2781 62),Z7165,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R (R Z4152 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R Z5283 u107 107),(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨(R Z1865 u108 108),(R Z5915 u28 28),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z3034 57),(R (R Z7766 u28 28) u47 47),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5402 u90 90),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u57 Z2095 57),Z6406,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3327,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z5589 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6830 u31 31),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3780,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5109 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1495,(R Z5648 u117 117),Z1495,Z1495⟩,⟨Z2598,(R Z6885 u13 13),Z2598,Z2598⟩,Z3866⟩,⟨⟨(R u71 Z318 71),(R (R Z5185 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1762 u106 106),(R Z5774 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2897 56),(R Z7273 u11 11),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4216 u106 106)⟩,⟨⟨(R Z647 u79 79),(R (R (R Z5323 u90 90) u91 91) u117 117),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R Z1945 u46 46),(R Z6020 u47 47),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u62 (R u57 Z3131 57) 62),Z4745⟩,⟨⟨Z1088,(R (R Z5454 u91 91) u106 106),Z1088,Z1088⟩,⟨(R u44 Z2255 44),(R Z6542 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3546,Z5010⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5683 u117 117),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R Z2661 u119 119),(R Z6993 u28 28),(R Z2661 u119 119),(R Z2661 u119 119)⟩,(R (R Z3980 u20 20) u84 84)⟩,⟨⟨(R Z386 u80 80),(R (R Z5212 u91 91) u106 106),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1821,(R Z5801 u107 107),Z1821,Z1821⟩,⟨(R u121 Z2953 121),Z7544,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4294 u90 90)⟩,⟨⟨(R u16 (R Z784 u8 8) 16),(R (R Z5363 u90 90) u106 106),(R u16 (R Z784 u8 8) 16),(R u16 (R Z784 u8 8) 16)⟩,⟨Z1974,Z6164,Z1974,Z1974⟩,(R u126 Z3206 126),(R Z4775 u107 107)⟩,⟨⟨Z1128,(R (R Z5479 u91 91) u107 107),Z1128,Z1128⟩,⟨Z2339,Z6666,Z2339,Z2339⟩,Z3615,Z5040⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R (R Z5147 u20 20) u84 84),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1659,(R (R Z5713 u106 106) u117 117),Z1659,Z1659⟩,⟨Z2706,(R Z7062 u13 13),Z2706,Z2706⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨Z453,Z5261,Z453,Z453⟩,⟨Z1837,(R Z5843 u117 117),Z1837,Z1837⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7738 u28 28) u31 31) u47 47),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4384 u106 106)⟩,⟨⟨Z882,(R (R Z5385 u90 90) u107 107),Z882,Z882⟩,⟨Z2061,(R Z6272 u13 13),Z2061,Z2061⟩,(R u126 Z3291 126),(R Z4870 u107 107)⟩,⟨⟨(R (R Z1234 u84 84) u120 120),(R (R Z5542 u106 106) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z6759 u11 11),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,Z3708,(R (R Z5072 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5165 u20 20) u84 84),Z247,Z247⟩,⟨Z1724,(R (R Z5753 u106 106) u107 107),Z1724,Z1724⟩,⟨(R u62 Z2789 62),(R Z7210 u11 11),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R u44 (R u16 Z559 16) 44),(R Z5288 u117 117),(R u44 (R u16 Z559 16) 44),(R u44 (R u16 Z559 16) 44)⟩,⟨Z1871,(R Z5964 u11 11),Z1871,Z1871⟩,⟨(R (R Z3069 u91 91) u107 107),Z7798,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,(R Z4584 u106 106)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5413 u90 90) u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u44 Z2140 44),Z6442,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3352,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨Z1439,(R Z5611 u106 106),Z1439,Z1439⟩,⟨(R u57 Z2515 57),(R (R Z6839 u28 28) u31 31),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3805,(R (R (R Z5089 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5618 u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u121 Z2547 121),(R Z6848 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3830⟩,⟨⟨Z285,(R (R Z5171 u20 20) u84 84),Z285,Z285⟩,⟨Z1736,(R (R Z5760 u106 106) u107 107),Z1736,Z1736⟩,⟨(R u126 Z2818 126),(R Z7243 u11 11),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨Z580,Z5297,Z580,Z580⟩,⟨Z1902,Z5987,Z1902,Z1902⟩,⟨Z3106,Z7825,Z3106,Z3106⟩,(R Z4658 u117 117)⟩,⟨⟨Z1051,(R (R Z5421 u91 91) u106 106),Z1051,Z1051⟩,⟨(R u44 Z2244 44),(R Z6494 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3380,(R (R Z4942 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5116 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u126 Z1530 126),(R (R Z5663 u106 106) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2610,(R Z6920 u13 13),Z2610,Z2610⟩,Z3876⟩,⟨⟨(R u71 Z326 71),(R Z5196 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1792,(R Z5782 u106 106),Z1792,Z1792⟩,⟨(R u57 Z2941 57),(R (R (R Z7359 u13 13) u28 28) u47 47),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4240 u117 117)⟩,⟨⟨Z683,(R Z5345 u90 90),Z683,Z683⟩,⟨Z1957,Z6082,Z1957,Z1957⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z4755 u20 20) u84 84)⟩,⟨⟨Z1106,(R Z5463 u91 91),Z1106,Z1106⟩,⟨(R u44 Z2260 44),(R Z6570 u31 31),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3566,(R Z5016 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1606,Z5691,Z1606,Z1606⟩,⟨Z2666,(R (R Z7037 u11 11) u13 13),Z2666,Z2666⟩,(R Z4014 u107 107)⟩,⟨⟨(R u65 Z422 65),(R Z5221 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u44 Z1826 44),(R Z5816 u107 107),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u121 Z2958 121),(R Z7650 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4322 u91 91)⟩,⟨⟨(R u65 Z840 65),(R Z5372 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2012 71),(R (R Z6200 u11 11) u31 31),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3211,(R Z4797 u90 90)⟩,⟨⟨(R u71 Z1169 71),(R Z5486 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2347,Z6717,Z2347,Z2347⟩,Z3633,(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨Z182,(R (R (R Z5152 u20 20) u84 84) u106 106),Z182,Z182⟩,⟨(R u65 Z1694 65),(R Z5723 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7122,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4138 u20 20) u84 84)⟩,⟨⟨(R Z487 u90 90),(R Z5269 u106 106),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1850,Z5855,Z1850,Z1850⟩,⟨(R u57 Z3021 57),(R Z7746 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4496⟩,⟨⟨Z909,(R Z5392 u90 90),Z909,Z909⟩,⟨(R Z2077 u120 120),(R Z6362 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3306 126),(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨(R u57 Z1248 57),(R Z5552 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 (R u16 Z2472 16) 44),Z6794,(R u44 (R u16 Z2472 16) 44),(R u44 (R u16 Z2472 16) 44)⟩,Z3737,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1472 u13 13) u30 30),(R Z5628 u117 117),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨Z2581,Z6858,Z2581,Z2581⟩,Z3854⟩,⟨⟨Z291,(R (R Z5176 u20 20) u84 84),Z291,Z291⟩,⟨Z1750,(R Z5766 u106 106),Z1750,Z1750⟩,⟨(R u56 (R u55 Z2830 55) 56),(R (R Z7255 u11 11) u28 28),(R u56 (R u55 Z2830 55) 56),(R u56 (R u55 Z2830 55) 56)⟩,(R (R Z4186 u20 20) u84 84)⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5309 u117 117),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1921 u117 117),(R Z5994 u31 31),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R Z3120 u108 108),Z4672⟩,⟨⟨(R Z1072 u117 117),(R Z5437 u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u44 Z2248 44),Z6509,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3498,(R Z4952 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5120 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u126 Z1542 126),(R (R Z5668 u106 106) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u55 Z2614 55),(R Z6925 u13 13),(R u55 Z2614 55),(R u55 Z2614 55)⟩,Z3880⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5201 u90 90),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1814,(R Z5789 u107 107),Z1814,Z1814⟩,⟨(R u57 Z2945 57),Z7507,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4266 u90 90)⟩,⟨⟨(R Z702 u80 80),(R Z5352 u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1963,Z6126,Z1963,Z1963⟩,(R u126 Z3199 126),(R (R Z4761 u20 20) u84 84)⟩,⟨⟨Z1119,(R (R Z5467 u91 91) u106 106),Z1119,Z1119⟩,⟨(R (R Z2316 u46 46) u47 47),Z6610,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3572,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1639,(R Z5698 u117 117),Z1639,Z1639⟩,⟨(R u56 Z2677 56),(R Z7054 u13 13),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z4056⟩,⟨⟨(R u65 Z430 65),Z5245,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1830,(R Z5824 u117 117),Z1830,Z1830⟩,⟨(R u121 Z2962 121),(R Z7692 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4338 u91 91)⟩,⟨⟨(R u65 Z849 65),(R (R Z5376 u90 90) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,(R Z6226 u11 11),Z2030,Z2030⟩,Z3247,Z4842⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5492 u91 91),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u126 Z2388 126),(R Z6732 u13 13),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3644,(R (R (R Z5064 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5157 u20 20) u84 84) u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u65 Z1701 65),(R Z5739 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7135 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R (R Z4146 u20 20) u84 84)⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z5275 u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1857,(R Z5865 u117 117),Z1857,Z1857⟩,⟨(R u57 Z3031 57),(R Z7754 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4528⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5398 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2082 u120 120),Z6378,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3319,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨Z1296,(R Z5583 u117 117),Z1296,Z1296⟩,⟨(R (R Z2503 u80 80) u108 108),Z6816,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3775,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5104 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1485,Z5637,Z1485,Z1485⟩,⟨Z2589,Z6872,Z2589,Z2589⟩,Z3861⟩,⟨⟨Z295,(R (R Z5181 u20 20) u84 84),Z295,Z295⟩,⟨(R Z1759 u106 106),(R (R Z5770 u106 106) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 (R u55 Z2885 55) 56),(R Z7265 u11 11),(R u56 (R u55 Z2885 55) 56),(R u56 (R u55 Z2885 55) 56)⟩,Z4198⟩,⟨⟨Z631,(R (R (R Z5317 u90 90) u91 91) u106 106),Z631,Z631⟩,⟨Z1928,Z6004,Z1928,Z1928⟩,(R u62 (R u57 Z3125 57) 62),Z4740⟩,⟨⟨Z1077,(R (R Z5445 u91 91) u107 107),Z1077,Z1077⟩,⟨(R u44 Z2252 44),Z6515,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3519,Z4985⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5125 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1583,(R Z5673 u107 107),Z1583,Z1583⟩,⟨Z2642,Z6954,Z2642,Z2642⟩,Z3974⟩,⟨⟨(R u71 Z366 71),(R Z5207 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1818,(R Z5796 u107 107),Z1818,Z1818⟩,⟨(R u121 Z2949 121),(R Z7529 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4280 u90 90) u107 107)⟩,⟨⟨(R u16 Z771 16),(R Z5356 u90 90),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1971,Z6150,Z1971,Z1971⟩,(R u126 Z3203 126),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨Z1125,(R (R Z5474 u91 91) u107 107),Z1125,Z1125⟩,⟨Z2332,Z6646,Z2332,Z2332⟩,Z3596,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5143 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1655 u80 80),(R (R Z5708 u106 106) u107 107),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2694,(R (R Z7059 u13 13) u31 31),Z2694,Z2694⟩,(R Z4108 u117 117)⟩,⟨⟨Z446,(R Z5254 u117 117),Z446,Z446⟩,⟨Z1834,(R Z5833 u117 117),Z1834,Z1834⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7705,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4362 u91 91)⟩,⟨⟨(R u65 Z856 65),(R (R Z5381 u90 90) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6248 u13 13),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3260,(R (R Z4864 u106 106) u117 117)⟩,⟨⟨(R (R Z1231 u84 84) u120 120),(R (R Z5505 u91 91) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2430,(R (R Z6754 u11 11) u28 28),Z2430,Z2430⟩,Z3677,(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1712,(R Z5748 u117 117),Z1712,Z1712⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z7181 u11 11) u13 13),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R Z5284 u107 107),(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R Z1866 u108 108),Z5956,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z3045 121),(R Z7769 u31 31),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4562 u106 106)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5404 u90 90) u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u121 Z2126 121),Z6418,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3335,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R Z1312 u28 28),Z5606,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2507,Z6831,Z2507,Z2507⟩,Z3782,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5110 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1496,(R Z5649 u117 117),Z1496,Z1496⟩,⟨Z2599,(R Z6910 u11 11),Z2599,Z2599⟩,Z3868⟩,⟨⟨(R u71 Z319 71),(R (R Z5186 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1763 u106 106),(R (R Z5775 u106 106) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R u56 Z2904 56) u64 64),(R (R Z7275 u11 11) u47 47),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,(R Z4220 u107 107)⟩,⟨⟨(R Z649 u79 79),(R (R Z5326 u90 90) u91 91),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R Z1948 u46 46),Z6022,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4747 u117 117)⟩,⟨⟨(R Z1101 u30 30),(R (R Z5455 u91 91) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u44 Z2256 44),(R Z6549 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3547,(R (R Z5012 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1602 u79 79) u91 91),Z5685,(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R Z2662 u119 119),(R Z6995 u28 28),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3982⟩,⟨⟨Z387,(R (R Z5213 u91 91) u107 107),Z387,Z387⟩,⟨Z1822,(R (R Z5803 u107 107) u117 117),Z1822,Z1822⟩,⟨(R u121 Z2954 121),Z7547,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨Z811,(R (R Z5364 u90 90) u107 107),Z811,Z811⟩,⟨Z1975,(R (R Z6172 u11 11) u13 13),Z1975,Z1975⟩,(R u126 Z3207 126),Z4782⟩,⟨⟨(R u71 Z1158 71),(R (R Z5480 u91 91) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2342,Z6682,Z2342,Z2342⟩,Z3617,Z5056⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u1 Z1663 1),(R Z5715 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7063 u13 13),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨Z456,Z5262,Z456,Z456⟩,⟨(R u44 Z1838 44),Z5846,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7741 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4388 u107 107)⟩,⟨⟨Z884,(R (R (R Z5386 u90 90) u107 107) u117 117),Z884,Z884⟩,⟨Z2067,(R Z6276 u13 13),Z2067,Z2067⟩,(R u126 Z3293 126),(R (R Z4872 u107 107) u117 117)⟩,⟨⟨Z1235,(R Z5543 u106 106),Z1235,Z1235⟩,⟨(R (R Z2450 u79 79) u107 107),(R (R Z6761 u11 11) u47 47),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,Z3713,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91)⟩⟩,⟨⟨⟨Z267,(R (R Z5166 u20 20) u84 84),Z267,Z267⟩,⟨Z1726,(R (R Z5754 u106 106) u107 107),Z1726,Z1726⟩,⟨(R u62 Z2790 62),(R (R Z7217 u11 11) u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4164 u20 20) u84 84)⟩,⟨⟨(R u44 Z561 44),Z5290,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1877,(R Z5968 u13 13),Z1877,Z1877⟩,⟨Z3071,(R Z7800 u47 47),Z3071,Z3071⟩,(R Z4594 u107 107)⟩,⟨⟨(R Z969 u91 91),(R (R Z5414 u90 90) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2145,Z6450,Z2145,Z2145⟩,Z3353,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5613 u106 106) u117 117),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2518 57),(R Z6840 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3806,(R (R (R Z5090 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z5095 u20 20) u84 84) u91 91),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1447,(R Z5619 u107 107),Z1447,Z1447⟩,⟨(R u121 Z2548 121),(R Z6849 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3833⟩,⟨⟨Z287,(R (R Z5172 u20 20) u84 84),Z287,Z287⟩,⟨Z1739,(R Z5761 u106 106),Z1739,Z1739⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7249 u11 11) u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨Z586,(R Z5299 u117 117),Z586,Z586⟩,⟨Z1908,Z5988,Z1908,Z1908⟩,Z3115,(R Z4660 u117 117)⟩,⟨⟨Z1054,(R Z5425 u91 91),Z1054,Z1054⟩,⟨(R u44 Z2245 44),Z6502,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3470,(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u126 Z1535 126),(R Z5664 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2611,(R (R Z6922 u13 13) u28 28),Z2611,Z2611⟩,Z3877⟩,⟨⟨(R u71 Z328 71),(R Z5197 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1794,(R (R Z5784 u106 106) u117 117),Z1794,Z1794⟩,⟨(R u57 Z2942 57),(R Z7370 u13 13),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4248⟩,⟨⟨(R Z699 u80 80),(R Z5346 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1960,Z6094,Z1960,Z1960⟩,(R u126 Z3195 126),(R (R Z4757 u20 20) u84 84)⟩,⟨⟨Z1108,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1108,Z1108⟩,⟨(R u44 Z2261 44),(R Z6574 u31 31),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3568,(R (R Z5017 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5136 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5692,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u56 Z2667 56),(R (R Z7043 u11 11) u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z4042⟩,⟨⟨(R u65 Z424 65),Z5235,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u44 Z1827 44),(R Z5819 u117 117),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z2959 121),(R (R Z7688 u28 28) u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4332 u91 91) u106 106)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),(R Z6202 u11 11),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z4804 u91 91) u107 107)⟩,⟨⟨(R u71 Z1172 71),(R Z5487 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2377 126),Z6719,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3635,(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨Z185,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z185,Z185⟩,⟨(R u65 Z1695 65),(R Z5724 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u55 Z2735 55),Z7123,(R u55 Z2735 55),(R u55 Z2735 55)⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z5270 u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1851,(R Z5858 u117 117),Z1851,Z1851⟩,⟨(R u57 Z3022 57),(R Z7749 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4498 u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5393 u90 90) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2079 u120 120),(R Z6366 u31 31),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3315 u120 120),(R (R (R Z4906 u20 20) u84 84) u91 91)⟩,⟨⟨(R u121 Z1279 121),(R Z5557 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2482,Z6795,Z2482,Z2482⟩,Z3738,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1474,Z5631,Z1474,Z1474⟩,⟨Z2582,Z6861,Z2582,Z2582⟩,Z3858⟩,⟨⟨Z292,(R (R Z5177 u20 20) u84 84),Z292,Z292⟩,⟨Z1751,(R Z5767 u106 106),Z1751,Z1751⟩,⟨(R u55 Z2836 55),(R (R Z7258 u11 11) u31 31),(R u55 Z2836 55),(R u55 Z2836 55)⟩,(R (R Z4188 u20 20) u84 84)⟩,⟨⟨(R Z596 u108 108),Z5312,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1923 u117 117),Z5998,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R Z3121 u108 108),Z4708⟩,⟨⟨(R Z1073 u117 117),(R Z5441 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u44 Z2249 44),Z6510,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3500,(R (R Z4956 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5121 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u126 Z1546 126),(R Z5670 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u55 Z2619 55),(R Z6926 u13 13),(R u55 Z2619 55),(R u55 Z2619 55)⟩,Z3881⟩,⟨⟨(R u71 Z361 71),(R Z5202 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1815 u107 107),(R (R Z5792 u107 107) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2946 57),(R Z7512 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4272 u90 90)⟩,⟨⟨Z703,(R (R Z5353 u90 90) u106 106),Z703,Z703⟩,⟨Z1966,(R Z6130 u28 28),Z1966,Z1966⟩,(R u126 Z3200 126),(R (R Z4762 u20 20) u84 84)⟩,⟨⟨Z1121,(R (R (R Z5469 u91 91) u106 106) u117 117),Z1121,Z1121⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),Z6622,(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,Z3574,(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5140 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1643,Z5700,Z1643,Z1643⟩,⟨(R u56 Z2678 56),(R Z7055 u13 13),(R u56 Z2678 56),(R u56 Z2678 56)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u65 Z431 65),Z5247,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1831,Z5827,Z1831,Z1831⟩,⟨(R u121 Z2963 121),(R Z7695 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4342 u91 91)⟩,⟨⟨(R u65 Z851 65),(R (R Z5377 u90 90) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u56 Z2042 56),(R Z6238 u13 13),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3256,(R (R Z4859 u106 106) u107 107)⟩,⟨⟨Z1210,(R Z5493 u91 91),Z1210,Z1210⟩,⟨(R u126 Z2390 126),Z6743,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3645,(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u65 Z1703 65),Z5741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2777 62),Z7147,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5276 u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1860,Z5868,Z1860,Z1860⟩,⟨(R u57 Z3032 57),(R Z7757 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4540 u117 117)⟩,⟨⟨Z917,(R (R Z5399 u90 90) u117 117),Z917,Z917⟩,⟨(R u57 Z2086 57),Z6382,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3325,(R (R (R Z4911 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R Z1309 u28 28) u30 30),Z5586,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2504 u80 80),Z6818,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3776,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1487,(R Z5639 u117 117),Z1487,Z1487⟩,⟨Z2590,Z6876,Z2590,Z2590⟩,Z3862⟩,⟨⟨Z296,(R (R Z5182 u20 20) u84 84),Z296,Z296⟩,⟨(R Z1760 u106 106),(R Z5772 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 (R u55 Z2888 55) 56),(R Z7267 u11 11),(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩,Z4206⟩,⟨⟨Z632,(R (R (R Z5318 u90 90) u91 91) u107 107),Z632,Z632⟩,⟨Z1931,Z6010,Z1931,Z1931⟩,(R u62 (R u57 Z3129 57) 62),(R Z4741 u106 106)⟩,⟨⟨Z1079,(R (R Z5450 u91 91) u117 117),Z1079,Z1079⟩,⟨(R u44 Z2253 44),Z6526,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3521,(R Z4992 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5126 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1588,(R (R Z5676 u107 107) u117 117),Z1588,Z1588⟩,⟨Z2649,(R Z6982 u28 28),Z2649,Z2649⟩,Z3976⟩,⟨⟨(R u71 Z367 71),(R Z5208 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1819,(R (R Z5798 u107 107) u117 117),Z1819,Z1819⟩,⟨(R u121 Z2951 121),Z7539,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4286 u90 90)⟩,⟨⟨(R u16 Z774 16),(R (R Z5359 u90 90) u117 117),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1972,Z6151,Z1972,Z1972⟩,(R u126 Z3204 126),(R (R Z4767 u20 20) u84 84)⟩,⟨⟨Z1126,(R (R Z5475 u91 91) u107 107),Z1126,Z1126⟩,⟨Z2334,Z6653,Z2334,Z2334⟩,Z3613,(R Z5028 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1656 u80 80),(R Z5710 u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2695,(R Z7060 u13 13),Z2695,Z2695⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨Z450,Z5256,Z450,Z450⟩,⟨(R u44 Z1835 44),(R Z5834 u117 117),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7734 u28 28) u31 31),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4364 u91 91)⟩,⟨⟨Z864,(R (R Z5382 u90 90) u107 107),Z864,Z864⟩,⟨Z2057,(R (R Z6260 u13 13) u31 31),Z2057,Z2057⟩,(R Z3261 u119 119),(R Z4866 u106 106)⟩,⟨⟨(R Z1232 u120 120),(R Z5508 u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2435,(R Z6756 u11 11),Z2435,Z2435⟩,Z3689,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1718,(R Z5749 u117 117),Z1718,Z1718⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7205 u11 11) u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R (R Z4158 u20 20) u84 84)⟩,⟨⟨Z546,Z5285,Z546,Z546⟩,⟨(R Z1868 u108 108),Z5958,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z3046 121),(R Z7771 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4572 u106 106)⟩,⟨⟨(R Z966 u84 84),(R Z5406 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2128 121),Z6422,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3341,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R (R Z5608 u106 106) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2509 57),Z6832,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783,(R (R (R Z5087 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1497,Z5652,Z1497,Z1497⟩,⟨Z2602,(R Z6912 u11 11),Z2602,Z2602⟩,Z3873⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1764 u106 106),(R Z5777 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z2935 57),(R Z7285 u11 11),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4228⟩,⟨⟨(R Z651 u79 79),(R Z5340 u90 90),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1950 u46 46),Z6046,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u126 (R u121 Z3156 121) 126),Z4749⟩,⟨⟨(R Z1102 u30 30),(R Z5458 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u44 Z2257 44),(R Z6550 u28 28),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3550,(R Z5013 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5131 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1603 u79 79),Z5686,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2663,(R Z6996 u28 28),Z2663,Z2663⟩,(R Z3988 u90 90)⟩,⟨⟨(R u65 Z415 65),(R Z5215 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u44 Z1823 44),(R Z5806 u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u121 Z2955 121),(R (R Z7588 u28 28) u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5366 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1976,(R Z6188 u11 11),Z1976,Z1976⟩,(R u126 Z3208 126),(R (R Z4789 u90 90) u106 106)⟩,⟨⟨(R u71 Z1161 71),(R Z5481 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2344,(R Z6702 u47 47),Z2344,Z2344⟩,Z3619,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z5149 u20 20) u84 84) u106 106),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u1 Z1672 1),(R Z5716 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7090,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨Z459,(R Z5264 u117 117),Z459,Z459⟩,⟨Z1845,(R Z5848 u117 117),Z1845,Z1845⟩,⟨Z3018,(R Z7742 u28 28),Z3018,Z3018⟩,(R Z4408 u117 117)⟩,⟨⟨(R Z885 u20 20),(R (R Z5388 u90 90) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2069,(R Z6286 u13 13),Z2069,Z2069⟩,(R u126 Z3294 126),(R Z4874 u107 107)⟩,⟨⟨(R u57 Z1239 57),(R Z5544 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2452 u79 79) u107 107),(R Z6762 u11 11),(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,Z3715,(R (R (R Z5074 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5167 u20 20) u84 84),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1729,(R (R Z5755 u106 106) u107 107),Z1729,Z1729⟩,⟨(R u62 Z2792 62),(R Z7222 u11 11),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u44 (R u16 Z564 16) 44),Z5291,(R u44 (R u16 Z564 16) 44),(R u44 (R u16 Z564 16) 44)⟩,⟨Z1879,Z5974,Z1879,Z1879⟩,⟨(R (R Z3093 u28 28) u64 64),Z7801,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4622⟩,⟨⟨Z1023,(R Z5417 u90 90),Z1023,Z1023⟩,⟨(R u44 Z2151 44),Z6462,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3357,Z4926⟩,⟨⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5615 u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2535 121),(R Z6841 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3827,(R (R (R Z5091 u20 20) u84 84) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21502 ok21502)
