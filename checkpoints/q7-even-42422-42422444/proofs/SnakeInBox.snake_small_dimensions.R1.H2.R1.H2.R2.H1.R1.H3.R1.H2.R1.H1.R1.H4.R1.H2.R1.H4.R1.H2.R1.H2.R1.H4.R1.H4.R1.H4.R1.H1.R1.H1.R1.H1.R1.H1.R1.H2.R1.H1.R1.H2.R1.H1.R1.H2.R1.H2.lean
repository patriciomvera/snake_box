import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s24361 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117002666804314136) (lf 155653) (lf 155653)) (node (lf 97318390243469) (lf 13422461000) (lf 97318390243469) (lf 97318390243469)) (node (lf 15369789635) (lf 1130494775330652172) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 101165002047508) (lf 3473723) (lf 3473723))) (node (node (lf 94568470126724) (lf 8412580074508629049372) (lf 94568470126724) (lf 94568470126724)) (node (lf 139650863194298) (lf 1008908577555529786) (lf 139650863194298) (lf 139650863194298)) (node (lf 1941613) (lf 137999715745828) (lf 1941613) (lf 1941613)) (node (lf 3408241) (lf 127555697704982) (lf 3408241) (lf 3408241))) (node (node (lf 119859250954395) (lf 9150449846254446313516) (lf 119859250954395) (lf 119859250954395)) (node (lf 12101532535098123534344) (lf 9150593976835685220424) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8523800679) (lf 6051162634893771505672) (lf 8523800679) (lf 8523800679)) (node (lf 1144008871808172043) (lf 855785095410728998) (lf 1144008871808172043) (lf 1144008871808172043))) (node (node (lf 15235113123) (lf 981894675969933364) (lf 15235113123) (lf 15235113123)) (node (lf 66526963769431) (lf 126450951569494) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 1044936277747367944) (lf 3195139) (lf 3195139)) (node (lf 123152416636939) (lf 12348932190) (lf 123152416636939) (lf 123152416636939)))) (node (node (node (lf 2483101701) (lf 139646433132568) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 136353133035596) (lf 7449468967) (lf 7449468967)) (node (lf 9003074085041039229124) (lf 1130507970007253012) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342663) (lf 8560027921910960783380) (lf 3342663) (lf 3342663))) (node (node (lf 3422773267) (lf 1008892084881113116) (lf 3422773267) (lf 3422773267)) (node (lf 141300197630113) (lf 9371846814931498893376) (lf 141300197630113) (lf 141300197630113)) (node (lf 8523735147) (lf 1130500274902138922) (lf 8523735147) (lf 8523735147)) (node (lf 3187075) (lf 8560027928508030550048) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 1144008871808499756) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328511995280900106) (lf 1008918473160179788) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 141303956185273) (lf 666607517949919240) (lf 141303956185273) (lf 141303956185273)) (node (lf 13690830859) (lf 1044926379995152422) (lf 13690830859) (lf 13690830859))) (node (node (lf 125355869642884) (lf 126450682986548) (lf 125355869642884) (lf 125355869642884)) (node (lf 136904298930377) (lf 8486529217773582450784) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260685) (lf 1044909887723470856) (lf 3260685) (lf 3260685)) (node (lf 1026906483658555416) (lf 127550731649094) (lf 1026906483658555416) (lf 1026906483658555416)))) (node (node (node (lf 13221798021) (lf 1144037459110920216) (lf 13221798021) (lf 13221798021)) (node (lf 3557187619) (lf 17046683734) (lf 3557187619) (lf 3557187619)) (node (lf 1908841) (lf 16845226006) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 8560172037099036901396) (lf 3490135) (lf 3490135))) (node (node (lf 85771907383428) (lf 837764092583641132) (lf 85771907383428) (lf 85771907383428)) (node (lf 55531042054213) (lf 9371927879724791709760) (lf 55531042054213) (lf 55531042054213)) (node (lf 974899) (lf 96764875882544) (lf 974899) (lf 974899)) (node (lf 85763786211335) (lf 828753601907441700) (lf 85763786211335) (lf 85763786211335))) (node (node (lf 6375596059) (lf 9150611975841031946284) (lf 6375596059) (lf 6375596059)) (node (lf 1843405) (lf 125351037157460) (lf 1843405) (lf 1843405)) (node (lf 2105595) (lf 720650711867850760) (lf 2105595) (lf 2105595)) (node (lf 1116994970222804999) (lf 1044936280431722544) (lf 1116994970222804999) (lf 1116994970222804999))) (node (node (lf 7046832137) (lf 1035951066443415604) (lf 7046832137) (lf 7046832137)) (node (lf 15101305051) (lf 9372063008604333998182) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 738667307118805004) (lf 3408153) (lf 3408153)) (lf 109955995041816))) (node (node (node (lf 106507) (lf 1026906483658752028) (lf 106507) (lf 106507)) (node (lf 11585104751532957909018) (lf 15435907174) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 128108608659657) (lf 1130496975696117792) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375461) (lf 972867685371379734) (lf 3375461) (lf 3375461))) (node (node (lf 48930482233365) (lf 11543429164) (lf 48930482233365) (lf 48930482233365)) (node (lf 56630687883331) (lf 1008916274136907848) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056403) (lf 138001460740158) (lf 2056403) (lf 2056403)) (node (lf 85767544340491) (lf 101166076510244) (lf 85767544340491) (lf 85767544340491))) (node (node (lf 15033704604) (lf 16643981364) (lf 15033704604) (lf 15033704604)) (node (lf 12544308434414017740820) (lf 1144039658134208596) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902398014) (lf 747672312316477448) (lf 14093884496544902398014) (lf 14093884496544902398014)) (node (lf 112157300195339) (lf 107764488126532) (lf 112157300195339) (lf 112157300195339))) (node (node (lf 102266125508770) (lf 123157785346106) (lf 102266125508770) (lf 102266125508770)) (node (lf 193520556818520) (lf 1103478674856214536) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408169) (lf 7969759128750899150860) (lf 3408169) (lf 3408169)) (lf 15301640216)))) (node (node (node (node (lf 548899) (lf 1008918473160097816) (lf 548899) (lf 548899)) (node (lf 792728653582860428) (lf 125357748158536) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 57731139018789) (lf 137998105133068) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 7231817312605183361044) (lf 3408193) (lf 3408193))) (node (node (lf 385041) (lf 900805693018800156) (lf 385041) (lf 385041)) (node (lf 35738356162593) (lf 981886980462428218) (lf 35738356162593) (lf 35738356162593)) (node (lf 7315742765) (lf 1130500274633703462) (lf 7315742765) (lf 7315742765)) (node (lf 3506545) (lf 1044953867785797654) (lf 3506545) (lf 3506545))) (node (node (lf 18143888236565) (lf 918828887621337132) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490495625) (lf 1035937872572366920) (lf 13490495625) (lf 13490495625)) (node (lf 16712130791) (lf 828739306377019400) (lf 16712130791) (lf 16712130791)) (node (lf 5637570571) (lf 972878685722574886) (lf 5637570571) (lf 5637570571))) (node (node (lf 3557138469) (lf 1144024264971190324) (lf 3557138469) (lf 3557138469)) (node (lf 66526426882073) (lf 1144050653250650198) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326211) (lf 8560145008904202862600) (lf 3326211) (lf 3326211)) (node (lf 125351439925259) (lf 1044939574134489150) (lf 125351439925259) (lf 125351439925259)))) (node (node (node (lf 4630618117) (lf 7114244120) (lf 4630618117) (lf 4630618117)) (node (lf 4362477615) (lf 15033172052) (lf 4362477615) (lf 4362477615)) (node (lf 9003074085041038983332) (lf 137999044263958) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195211) (lf 747678908312502292) (lf 3195211) (lf 3195211))) (node (node (lf 14161191059) (lf 8412697168098940895260) (lf 14161191059) (lf 14161191059)) (node (lf 1153027619828400288) (lf 105558888316992) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7449944113) (lf 138000118399018) (lf 7449944113) (lf 7449944113)) (node (lf 3416479) (lf 101165807747104) (lf 3416479) (lf 3416479))) (node (node (lf 121506840682637) (lf 94565114232876) (lf 121506840682637) (lf 121506840682637)) (node (lf 59928551710733) (lf 981896876067078220) (lf 59928551710733) (lf 59928551710733)) (node (lf 9445854497302812229816) (lf 747672307484508168) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 15033171979) (lf 882806693443436586) (lf 15033171979) (lf 15033171979))) (node (node (lf 15436406946) (lf 119852807929908) (lf 15436406946) (lf 15436406946)) (node (lf 16644776136) (lf 9150621011627589025888) (lf 16644776136) (lf 16644776136)) (node (lf 3244303) (lf 6051198665889813790732) (lf 3244303) (lf 3244303)) (node (lf 1144000075715018776) (lf 1044953868188581976) (lf 1144000075715018776) (lf 1144000075715018776)))) (node (node (node (lf 581639) (lf 1144040757645852696) (lf 581639) (lf 581639)) (node (lf 1387172460461703204) (lf 14630600794) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 7047274569) (lf 1130496975293464602) (lf 7047274569) (lf 7047274569)) (node (lf 3440987) (lf 8560262109091584475156) (lf 3440987) (lf 3440987))) (node (node (lf 85771907383428) (lf 94563771777068) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926681115941660810297348) (lf 9150593972437638709312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811091) (lf 134703329247300) (lf 811091) (lf 811091)) (node (lf 112155286503435) (lf 747687705479266340) (lf 112155286503435) (lf 112155286503435))) (node (node (lf 1318945) (lf 1144008871808679980) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 1008926169741606996) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 6272631650169745866760) (lf 2105581) (lf 2105581)) (node (lf 1008911876090232843) (lf 972874282441424944) (lf 1008911876090232843) (lf 1008911876090232843))) (node (node (lf 58826892337187) (lf 125351439925300) (lf 58826892337187) (lf 58826892337187)) (node (lf 15101304989) (lf 16845283422) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 7231817308207136849932) (lf 3277083) (lf 3277083)) (lf 126450682724376))) (node (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (node (lf 1126004372998078634) (lf 17046683754) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 128108541542600) (lf 137999447310368) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506533) (lf 91264163037206) (lf 3506533) (lf 3506533))) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 1144024264971288648) (lf 1646665) (lf 1646665)) (node (lf 1728691) (lf 16845094982) (lf 1728691) (lf 1728691)) (node (lf 1116978477548142599) (lf 972867685371658276) (lf 1116978477548142599) (lf 1116978477548142599))) (node (node (lf 2617548835) (lf 1116994970222805044) (lf 2617548835) (lf 2617548835)) (node (lf 48934106488855) (lf 139646433312852) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061709118619838) (lf 765686710825992200) (lf 1153061709118619838) (lf 1153061709118619838)) (node (lf 125351037141003) (lf 1044942878038360132) (lf 125351037141003) (lf 125351037141003))) (node (node (lf 26941055131661) (lf 109964048269376) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101305049) (lf 1130507969201946632) (lf 15101305049) (lf 15101305049)) (node (lf 3440941) (lf 882806691430170636) (lf 3440941) (lf 3440941)) (lf 17046683672)))) (node (node (node (node (lf 1597573) (lf 1144026463994478616) (lf 1597573) (lf 1597573)) (node (lf 1062946280693858444) (lf 139651399532616) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 107598678076771388835266596) (lf 720657312494387220) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 7969714097152671875092) (lf 3547567) (lf 3547567))) (node (node (lf 3288473613) (lf 981870486714220572) (lf 3288473613) (lf 3288473613)) (node (lf 106115691389105) (lf 8486529196882861523002) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693645) (lf 138001058676774) (lf 7315693645) (lf 7315693645)) (node (lf 3252619) (lf 7969732114849716273178) (lf 3252619) (lf 3252619))) (node (node (lf 10477894764999764770828) (lf 9150503889449974857772) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14564270217) (lf 9372062992111659581512) (lf 14564270217) (lf 14564270217)) (node (lf 13872496543863466164312) (lf 5903624711100845686792) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 7113965579) (lf 7969876236634862157862) (lf 7113965579) (lf 7113965579))) (node (node (lf 29140078338053) (lf 1035940071326974004) (lf 29140078338053) (lf 29140078338053)) (node (lf 66526426865737) (lf 9150593986731289870426) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 972852292208869384) (lf 3383707) (lf 3383707)) (node (lf 1144050653250650123) (lf 1044942872669405252) (lf 1144050653250650123) (lf 1144050653250650123)))) (node (node (node (lf 10000343173) (lf 1026940568519524376) (lf 10000343173) (lf 10000343173)) (node (lf 35737416605713) (lf 16643981396) (lf 35737416605713) (lf 35737416605713)) (node (lf 57731273252903) (lf 138000118136854) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 855785094202769428) (lf 3490125) (lf 3490125))) (node (node (lf 46732801122323) (lf 8412724189696705167388) (lf 46732801122323) (lf 46732801122323)) (node (lf 5033746499) (lf 105560230494272) (lf 5033746499) (lf 5033746499)) (node (lf 202317522337840) (lf 134702523875376) (lf 202317522337840) (lf 202317522337840)) (node (lf 3539325) (lf 882793492593016864) (lf 3539325) (lf 3539325))) (node (node (lf 990878240020267148) (lf 9371927868729675431980) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1495254455082844172) (lf 9150593979034708475980) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1040507) (lf 74771488489480) (lf 1040507) (lf 1040507)) (node (lf 16643981323) (lf 8560172049193664806954) (lf 16643981323) (lf 16643981323))) (node (node (lf 2617548809) (lf 136347495612468) (lf 2617548809) (lf 2617548809)) (node (lf 12765696389844703002698) (lf 9372063005305799114848) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178773) (lf 828743704692031500) (lf 3178773) (lf 3178773)) (lf 94563637493784))) (node (node (node (lf 4899151881) (lf 774704903452196892) (lf 4899151881) (lf 4899151881)) (node (lf 1573049) (lf 126458870415456) (lf 1573049) (lf 1573049)) (node (lf 8121032805) (lf 137999044624410) (lf 8121032805) (lf 8121032805)) (node (lf 3211615) (lf 101165807435798) (lf 3211615) (lf 3211615))) (node (node (lf 10256777031044682629126) (lf 94565113954348) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125907571875973) (lf 9371981922920320254016) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023669) (lf 16845832286) (lf 2023669) (lf 2023669)) (node (lf 123151744958475) (lf 7969786163542802956324) (lf 123151744958475) (lf 123151744958475))) (node (node (lf 53330676293661) (lf 13690830900) (lf 53330676293661) (lf 53330676293661)) (node (lf 6107586627) (lf 1144034160575987796) (lf 6107586627) (lf 6107586627)) (node (lf 1941725) (lf 7969732104954111623176) (lf 1941725) (lf 1941725)) (node (lf 1144019866924613643) (lf 972874283917967408) (lf 1144019866924613643) (lf 1144019866924613643))) (node (node (lf 90067113590792198824411146) (lf 1144040757645852724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53332690034719) (lf 137997836271624) (lf 53332690034719) (lf 53332690034719)) (node (lf 3473693) (lf 7969714092754625363980) (lf 3473693) (lf 3473693)) (lf 12482723864))) (node (node (node (lf 80999653353768227677749252) (lf 126454307012636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1564735) (lf 8486367067296275890234) (lf 1564735) (lf 1564735)) (node (lf 59930564976683) (lf 1103473179177041956) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359083) (lf 101166881308694) (lf 3359083) (lf 3359083))) (node (node (lf 85232590831888008332066826) (lf 8043618180232095678508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 57730333745223) (lf 109958277021768) (lf 57730333745223) (lf 57730333745223)) (node (lf 958549) (lf 16845094986) (lf 958549) (lf 958549)) (node (lf 11543085067) (lf 972867686848200740) (lf 11543085067) (lf 11543085067))) (node (node (lf 6644129827) (lf 1008911876090232884) (lf 6644129827) (lf 6644129827)) (node (lf 103367511432038939215151174) (lf 1035947767908483158) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249067257) (lf 8560081958509419560968) (lf 17249067257) (lf 17249067257)) (node (lf 139646433132555) (lf 12348801094) (lf 139646433132555) (lf 139646433132555))) (node (node (lf 11068532859376786292772) (lf 119859653066816) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101272225) (lf 137997836861448) (lf 15101272225) (lf 15101272225)) (node (lf 3391797) (lf 855760899980902412) (lf 3391797) (lf 3391797)) (lf 1026926274868150296)))) (node (node (node (node (lf 106663500726404) (lf 125351037141016) (lf 106663500726404) (lf 106663500726404)) (node (lf 3154468903) (lf 123158993305676) (lf 3154468903) (lf 3154468903)) (node (lf 130307766132933) (lf 1130500273425743892) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162439) (lf 828752501322055700) (lf 3162439) (lf 3162439))) (node (node (lf 1204243) (lf 85769021194268) (lf 1204243) (lf 1204243)) (node (lf 141300197744801) (lf 1035930175990972474) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906676909) (lf 1130522264866586662) (lf 15906676909) (lf 15906676909)) (node (lf 3449251) (lf 101165405093914) (lf 3449251) (lf 3449251))) (node (node (lf 1279038238836817932) (lf 1026915279752036396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 50032947060803) (lf 112157300260940) (lf 50032947060803) (lf 50032947060803)) (node (lf 136905775456473) (lf 828743704423596040) (lf 136905775456473) (lf 136905775456473)) (node (lf 12885426187) (lf 972868784883318822) (lf 12885426187) (lf 12885426187))) (node (node (lf 94569074278532) (lf 5772050484) (lf 94569074278532) (lf 94569074278532)) (node (lf 53332287234073) (lf 1035947768177016922) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 972852292611670024) (lf 3260681) (lf 3260681)) (node (lf 918820090991050776) (lf 127550328750150) (lf 918820090991050776) (lf 918820090991050776)))) (node (node (node (lf 11074117765) (lf 1026943867054456856) (lf 11074117765) (lf 11074117765)) (node (lf 1573041) (lf 15301640278) (lf 1573041) (lf 1573041)) (node (lf 135255501365474) (lf 138001460477974) (lf 135255501365474) (lf 135255501365474)) (node (lf 3473749) (lf 101165002637332) (lf 3473749) (lf 3473749))) (node (node (lf 46732801187861) (lf 9371972895929856196636) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 8265123235300205346880) (lf 1613893) (lf 1613893)) (node (lf 958547) (lf 138000521019440) (lf 958547) (lf 958547)) (node (lf 3441023) (lf 972865486751203360) (lf 3441023) (lf 3441023))) (node (node (lf 4228128799) (lf 9150593961442522431532) (lf 4228128799) (lf 4228128799)) (node (lf 15906480269) (lf 1035940071595622476) (lf 15906480269) (lf 15906480269)) (node (lf 2089211) (lf 828747002958528520) (lf 2089211) (lf 2089211)) (node (lf 102260353220619) (lf 882806693846089776) (lf 102260353220619) (lf 102260353220619))) (node (node (lf 7046750217) (lf 1035947767908483124) (lf 7046750217) (lf 7046750217)) (node (lf 137453719216338) (lf 1117018059967381604) (lf 137453719216338) (lf 137453719216338)) (node (lf 3211543) (lf 7969660049559096819724) (lf 3211543) (lf 3211543)) (lf 94565113888792))) (node (node (node (lf 13422895236) (lf 10469408796) (lf 13422895236) (lf 13422895236)) (node (lf 1531963) (lf 126459138850916) (lf 1531963) (lf 1531963)) (node (lf 8121032777) (lf 1130522264061280282) (lf 8121032777) (lf 8121032777)) (node (lf 3440993) (lf 747687700647411734) (lf 3440993) (lf 3440993))) (node (node (lf 18143619768329) (lf 105564659515436) (lf 18143619768329) (lf 18143619768329)) (node (lf 1026930679425286276) (lf 8265060189303468556360) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023651) (lf 1130511271360757822) (lf 2023651) (lf 2023651)) (node (lf 85765396856843) (lf 101166076182564) (lf 85765396856843) (lf 85765396856843))) (node (node (lf 87046200935750735069642768) (lf 15033172020) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 119860928987282) (lf 1144037459110920276) (lf 119860928987282) (lf 119860928987282)) (node (lf 69826975096895) (lf 828753600028393480) (lf 69826975096895) (lf 69826975096895)) (node (lf 112155958018059) (lf 972881985465417790) (lf 112155958018059) (lf 112155958018059))) (node (node (lf 102815948431523) (lf 109963645616186) (lf 102815948431523) (lf 102815948431523)) (node (lf 69825364451415) (lf 1130493675550572552) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211553) (lf 6494001588452941152268) (lf 3211553) (lf 3211553)) (lf 688152))) (node (node (node (lf 95118293049477) (lf 8043618171436002656284) (lf 95118293049477) (lf 95118293049477)) (node (lf 69823216705583) (lf 9150503897146556252218) (lf 69823216705583) (lf 69823216705583)) (node (lf 109412288176133265261609034) (lf 1130500274499485732) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506539) (lf 107764488110102) (lf 3506539) (lf 3506539))) (node (node (lf 120409073885339) (lf 864785692227010604) (lf 120409073885339) (lf 120409073885339)) (node (lf 48933166948361) (lf 981894677043822664) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023543) (lf 138004279443560) (lf 2023543) (lf 2023543)) (node (lf 1008900880973791243) (lf 828759099599880230) (lf 1008900880973791243) (lf 1008900880973791243))) (node (node (lf 15235063971) (lf 1144019866924613684) (lf 15235063971) (lf 15235063971)) (node (lf 48934106603593) (lf 123152416637014) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018049) (lf 101164197134344) (lf 17249018049) (lf 17249018049)) (node (lf 119853881704455) (lf 118759604600920) (lf 119853881704455) (lf 119853881704455))) (node (node (lf 97318390292645) (lf 12885770304) (lf 97318390292645) (lf 97318390292645)) (node (lf 6913040483) (lf 1130484879725854732) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 1044912086746726412) (lf 3522869) (lf 3522869)) (lf 109956934729752))))) (node (node (node (node (node (lf 286725) (lf 1144024264971190296) (lf 286725) (lf 286725)) (node (lf 130304007577765) (lf 13422477384) (lf 130304007577765) (lf 130304007577765)) (node (lf 15369789603) (lf 1130496974353940492) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 972858889278242836) (lf 3506491) (lf 3506491))) (node (node (lf 112160656171140) (lf 8486367050803601473564) (lf 112160656171140) (lf 112160656171140)) (node (lf 17047224511) (lf 1116994970223034426) (lf 17047224511) (lf 17047224511)) (node (lf 893035) (lf 137999716040740) (lf 893035) (lf 893035)) (node (lf 3441009) (lf 12348932118) (lf 3441009) (lf 3441009))) (node (node (lf 981886983818403986) (lf 8043681230626878980140) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12101532535098123517960) (lf 9371954905720602493000) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8523800663) (lf 6124949611188743929864) (lf 8523800663) (lf 8523800663)) (node (lf 425995) (lf 882806693175001126) (lf 425995) (lf 425995))) (node (node (lf 1351717) (lf 1008916274136809524) (lf 1351717) (lf 1351717)) (node (lf 53332287348761) (lf 1144040757645852758) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227907) (lf 101164197462024) (lf 3227907) (lf 3227907)) (node (lf 1117015860944044039) (lf 127555697754216) (lf 1117015860944044039) (lf 1117015860944044039)))) (node (node (node (lf 4630585349) (lf 119852807929880) (lf 4630585349) (lf 4630585349)) (node (lf 7449600047) (lf 139651667968076) (lf 7449600047) (lf 7449600047)) (node (lf 9003074085041039229092) (lf 137998642003988) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408201) (lf 6494001592850987663380) (lf 3408201) (lf 3408201))) (node (node (lf 5570256915) (lf 1026906483659030556) (lf 5570256915) (lf 5570256915)) (node (lf 1153027620231119024) (lf 8043699256020504772672) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8523735143) (lf 1130507971483648042) (lf 8523735143) (lf 8523735143)) (node (lf 3219847) (lf 828753601639006240) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 981879282807259180) (lf 121506572230797) (lf 121506572230797)) (node (lf 12175328519691862294538) (lf 1117004865827684428) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136904835801273) (lf 8559955857719852957704) (lf 136904835801273) (lf 136904835801273)) (node (lf 688139) (lf 91266847850534) (lf 688139) (lf 688139))) (node (node (lf 10847144907794593103878) (lf 7114227764) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 136354476007624) (lf 1026943867457142880) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293453) (lf 666609712141336588) (lf 3293453) (lf 3293453)) (node (lf 1035913683047514136) (lf 127550731649098) (lf 1035913683047514136) (lf 1035913683047514136)))) (node (node (node (lf 73735) (lf 1035953265466703896) (lf 73735) (lf 73735)) (node (lf 3557187603) (lf 123159932829786) (lf 3557187603) (lf 3557187603)) (node (lf 7047274597) (lf 1130491477735243802) (lf 7047274597) (lf 7047274597)) (node (lf 3178841) (lf 81370169262100) (lf 3178841) (lf 3178841))) (node (node (lf 85771907383428) (lf 900814488306352172) (lf 85771907383428) (lf 85771907383428)) (node (lf 55531042086981) (lf 8412724209487914467392) (lf 55531042086981) (lf 55531042086981)) (node (lf 1007715) (lf 138000521347120) (lf 1007715) (lf 1007715)) (node (lf 85763786211339) (lf 747687702794911780) (lf 85763786211339) (lf 85763786211339))) (node (node (lf 4228112407) (lf 1035922479409578028) (lf 4228112407) (lf 4228112407)) (node (lf 1843401) (lf 7114244180) (lf 1843401) (lf 1843401)) (node (lf 2056429) (lf 7969714090555602108424) (lf 2056429) (lf 2056429)) (node (lf 1144016568389681163) (lf 101166881816624) (lf 1144016568389681163) (lf 1144016568389681163))) (node (node (lf 1333122667527831560) (lf 123152416636980) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 14832853197) (lf 1144050653250650218) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 765688905285681164) (lf 3522841) (lf 3522841)) (lf 5771788312))) (node (node (node (lf 221195) (lf 1035913683047710748) (lf 221195) (lf 221195)) (node (lf 11585104751532957843482) (lf 136354877866086) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136904835915977) (lf 1130500274231050272) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391845) (lf 1044925280483049494) (lf 3391845) (lf 3391845))) (node (node (lf 48929945329673) (lf 119858310889516) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027664485213765386246) (lf 1026930672914825288) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2056371) (lf 1130531062570352702) (lf 2056371) (lf 2056371)) (node (lf 981870486713761803) (lf 7969849213937586257956) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 15033958561) (lf 17046683700) (lf 15033958561) (lf 15033958561)) (node (lf 12544308436063486509076) (lf 126450951569492) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 14093884496544365527102) (lf 6494019600652427411464) (lf 14093884496544365527102) (lf 14093884496544365527102)) (node (lf 1117004865827602439) (lf 107764488159300) (lf 1117004865827602439) (lf 1117004865827602439))) (node (node (lf 12483649698) (lf 126456320278586) (lf 12483649698) (lf 12483649698)) (node (lf 1585320401457315872) (lf 1130500272620437512) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457321) (lf 828759097855049740) (lf 3457321) (lf 3457321)) (lf 15435874328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026932871938015256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907620) (lf 126457259802696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 107598678076773038304280644) (lf 137998105296908) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 7969687075554907602964) (lf 3440961) (lf 3440961))) (node (node (lf 9961448981879765155846) (lf 8043699236229295472668) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 175926223028272) (lf 9371927876426256826426) (lf 175926223028272) (lf 175926223028272)) (node (lf 893029) (lf 101166210785318) (lf 893029) (lf 893029)) (node (lf 3539313) (lf 127550731649046) (lf 3539313) (lf 3539313))) (node (node (lf 18143888236557) (lf 8265060173910305767468) (lf 18143888236557) (lf 18143888236557)) (node (lf 119310502109321) (lf 9371981927318366765128) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114783975) (lf 8559919828922833928200) (lf 17114783975) (lf 17114783975)) (node (lf 5771788299) (lf 101166210596902) (lf 5771788299) (lf 5771788299))) (node (node (lf 6778363941) (lf 112155823800372) (lf 6778363941) (lf 6778363941)) (node (lf 53332287332425) (lf 8412724223781565628506) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 882780298453483528) (lf 3350935) (lf 3350935)) (node (lf 1144039658134208523) (lf 8560262132181328658494) (lf 1144039658134208523) (lf 1144039658134208523)))) (node (node (node (lf 4630683653) (lf 136347495612440) (lf 4630683653) (lf 4630683653)) (node (lf 4362477615) (lf 15301640276) (lf 4362477615) (lf 4362477615)) (node (lf 1892455) (lf 137999446966294) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 8560036929110215540756) (lf 3375437) (lf 3375437))) (node (node (lf 945853788618653843) (lf 8486484144393913319452) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1597507) (lf 981890277923520576) (lf 1597507) (lf 1597507)) (node (lf 202317522370664) (lf 138000118562858) (lf 202317522370664) (lf 202317522370664)) (node (lf 3441021) (lf 101165807943712) (lf 3441021) (lf 3441021))) (node (node (lf 720662262378037388) (lf 1116987273641639980) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1495254455082893380) (lf 8412724216084984234060) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 9187586568371679461560) (lf 792708304429301768) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 15435874315) (lf 101166478835754) (lf 15435874315) (lf 15435874315))) (node (node (lf 1884327) (lf 123151745466420) (lf 1884327) (lf 1884327)) (node (lf 1794139) (lf 9371981940512506298464) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 6124985642184786214924) (lf 3260687) (lf 3260687)) (node (lf 94561490010136) (lf 127550731649118) (lf 94561490010136) (lf 94561490010136)))) (node (node (node (lf 1122313) (lf 139646433312792) (lf 1122313) (lf 1122313)) (node (lf 1387172460461703188) (lf 136354072559706) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 860263) (lf 1130500273828397082) (lf 860263) (lf 860263)) (node (lf 3473755) (lf 1044916484390502420) (lf 3473755) (lf 3473755))) (node (node (lf 10470203524) (lf 981879282806980652) (lf 10470203524) (lf 10470203524)) (node (lf 125907571876035) (lf 9371954901322555981888) (lf 125907571876035) (lf 125907571876035)) (node (lf 811059) (lf 16443179078) (lf 811059) (lf 811059)) (node (lf 5637341195) (lf 7969759141945038684196) (lf 5637341195) (lf 5637341195))) (node (node (lf 53330676293663) (lf 9372062976718496792620) (lf 53330676293663) (lf 53330676293663)) (node (lf 5839167571) (lf 1026940568519524436) (lf 5839167571) (lf 5839167571)) (node (lf 2105565) (lf 6493992579054663139336) (lf 2105565) (lf 2105565)) (node (lf 1026926274868150283) (lf 1044931877553094704) (lf 1026926274868150283) (lf 1026926274868150283))) (node (node (lf 58827831877675) (lf 1117018059967332404) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738461) (lf 16845283438) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 693631313395269644) (lf 3293467) (lf 3293467)) (lf 7113965592))) (node (node (node (lf 42333143965709) (lf 10469670940) (lf 42333143965709) (lf 42333143965709)) (node (lf 1126004372998078618) (lf 139654620758136) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136355080093896) (lf 1130522264463933472) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539301) (lf 972868784883023894) (lf 3539301) (lf 3539301))) (node (node (lf 50029725442067) (lf 11543593004) (lf 50029725442067) (lf 50029725442067)) (node (lf 48933166964805) (lf 981894675970048072) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224480056518695862450) (lf 138004279394374) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1116978477548142603) (lf 1044925280483328036) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 2885984291) (lf 900825483422728244) (lf 2885984291) (lf 2885984291)) (node (lf 52232641470535) (lf 1144050653250650196) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061709118619838) (lf 828759097586614280) (lf 1153061709118619838) (lf 1153061709118619838)) (node (lf 7114227723) (lf 107764488454212) (lf 7114227723) (lf 7114227723))) (node (node (lf 24741897609229) (lf 112163071557696) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709890961569) (lf 137997836664840) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457325) (lf 101164465569804) (lf 3457325) (lf 3457325)) (lf 981886979388424216)))) (node (node (node (node (lf 1335443) (lf 5772050456) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 13690896460) (lf 3288719403) (lf 3288719403)) (node (lf 107598678076773038304034852) (lf 1130491477332590612) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178821) (lf 8560009907512451268628) (lf 3178821) (lf 3178821))) (node (node (lf 2214731785) (lf 1008892084881096732) (lf 2214731785) (lf 2214731785)) (node (lf 106115691389089) (lf 1026922976736215098) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315693613) (lf 1130507971215212582) (lf 7315693613) (lf 7315693613)) (node (lf 3375481) (lf 828753601236353050) (lf 3375481) (lf 3375481))) (node (node (lf 10477894764999764770828) (lf 94563772039212) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15638012041) (lf 981896874993287244) (lf 15638012041) (lf 15638012041)) (node (lf 1693419988264583272) (lf 6051198663690790535176) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 136347495333899) (lf 972868784883286054) (lf 136347495333899) (lf 136347495333899))) (node (node (lf 55528894341157) (lf 112157300195380) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933972287513) (lf 9371954915616207143002) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178761) (lf 1044909887320539144) (lf 3178761) (lf 3178761)) (node (lf 774704900767711256) (lf 972885277960503364) (lf 774704900767711256) (lf 774704900767711256)))) (node (node (node (lf 11074084997) (lf 119853881704472) (lf 11074084997) (lf 11074084997)) (node (lf 4362477613) (lf 17046683732) (lf 4362477613) (lf 4362477613)) (node (lf 61029808136231) (lf 138000520839190) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 882806691967041556) (lf 3375445) (lf 3375445))) (node (node (lf 29139004497941) (lf 8486511165991677591580) (lf 29139004497941) (lf 29139004497941)) (node (lf 14161584323) (lf 1116998268757901376) (lf 14161584323) (lf 14161584323)) (node (lf 202317388120112) (lf 101166881923120) (lf 202317388120112) (lf 202317388120112)) (node (lf 3359103) (lf 8560172043696106668064) (lf 3359103) (lf 3359103))) (node (node (lf 990879889489035404) (lf 8412724198492798189612) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14832738501) (lf 9371954907919625748556) (lf 14832738501) (lf 14832738501)) (node (lf 1007723) (lf 972852292208476168) (lf 1007723) (lf 1007723)) (node (lf 864793387331960843) (lf 1044928579018211370) (lf 864793387331960843) (lf 864793387331960843))) (node (node (lf 7046750245) (lf 139646433148980) (lf 7046750245) (lf 7046750245)) (node (lf 12765696389844703002650) (lf 1035953265735155812) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195157) (lf 7010429357724455305228) (lf 3195157) (lf 3195157)) (lf 94563771711512))) (node (node (node (lf 79791760533807327459983364) (lf 774704904928591900) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16644571321) (lf 15033253984) (lf 16644571321) (lf 16644571321)) (node (lf 7047258185) (lf 84670247682074) (lf 7047258185) (lf 7047258185)) (node (lf 3277151) (lf 882793492458504214) (lf 3277151) (lf 3277151))) (node (node (lf 18143619768341) (lf 1116987273641361452) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840311429) (lf 1116998268758081600) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056437) (lf 134705745166440) (lf 2056437) (lf 2056437)) (node (lf 7113736203) (lf 8560081973902582349860) (lf 7113736203) (lf 7113736203))) (node (node (lf 53330676293657) (lf 688180) (lf 53330676293657) (lf 53330676293657)) (node (lf 6107586579) (lf 1026943867054456916) (lf 6107586579) (lf 6107586579)) (node (lf 1153058959936815324) (lf 8560027915313891016712) (lf 1153058959936815324) (lf 1153058959936815324)) (node (lf 109958276907019) (lf 1044931877956026416) (lf 109958276907019) (lf 109958276907019))) (node (node (lf 90068884478223274941366282) (lf 136347495776308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 69825498701911) (lf 1130488177992351752) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490077) (lf 6125057699778824273932) (lf 3490077) (lf 3490077)) (lf 12885426200))) (node (node (node (lf 81000833945388945089052676) (lf 10469851164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35738356244527) (lf 864793390150582330) (lf 35738356244527) (lf 35738356244527)) (node (lf 61030076801099) (lf 1130494776941264932) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391851) (lf 972874282441244694) (lf 3391851) (lf 3391851))) (node (node (lf 85232590957989897477251082) (lf 8412553061706957799468) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 48933166964745) (lf 1117002666804428872) (lf 48933166964745) (lf 48933166964745)) (node (lf 958517) (lf 16845226058) (lf 958517) (lf 958517)) (node (lf 837764092583575559) (lf 1044925280483524644) (lf 837764092583575559) (lf 837764092583575559))) (node (node (lf 11208532131) (lf 1035933474257109044) (lf 11208532131) (lf 11208532131)) (node (lf 103367511432038939215151126) (lf 119853881704534) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249067233) (lf 792708308590264328) (lf 17249067233) (lf 17249067233)) (node (lf 7114244107) (lf 127555697705030) (lf 7114244107) (lf 7114244107))) (node (node (lf 11068532859376786292748) (lf 123158187999296) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 141302345441441) (lf 1130531058946473992) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424565) (lf 76972122783756) (lf 3424565) (lf 3424565)) (lf 1035933474257109016)))) (node (node (node (node (lf 1089541) (lf 126450682986520) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 125358016593996) (lf 4228243499) (lf 4228243499)) (node (lf 130307766132901) (lf 134702523645972) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211591) (lf 738671707447132180) (lf 3211591) (lf 3211591))) (node (node (lf 1543675923) (lf 1116978477548601372) (lf 1543675923) (lf 1543675923)) (node (lf 106115288670369) (lf 1116994970223198266) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906480301) (lf 137999850127398) (lf 15906480301) (lf 15906480301)) (node (lf 3473785) (lf 1044936278955327514) (lf 3473785) (lf 3473785))) (node (node (lf 88521223397525) (lf 1035922479140995116) (lf 88521223397525) (lf 88521223397525)) (node (lf 58829979623499) (lf 1117004865827668044) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905775456441) (lf 7231790284410349322248) (lf 136905775456441) (lf 136905775456441)) (node (lf 13422362631) (lf 972868785286086694) (lf 13422362631) (lf 13422362631))) (node (node (lf 125355869642914) (lf 119852807913524) (lf 125355869642914) (lf 125355869642914)) (node (lf 66526963769369) (lf 9371981937213971415130) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 8560262102494514708488) (lf 3178765) (lf 3178765)) (node (lf 85767678558232) (lf 1044953867785797702) (lf 85767678558232) (lf 85767678558232)))) (node (node (node (lf 13221601413) (lf 1035951066443415576) (lf 13221601413) (lf 13221601413)) (node (lf 12886352044) (lf 15435874390) (lf 12886352044) (lf 12886352044)) (node (lf 1108013067185963174) (lf 16844931094) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490133) (lf 1044936278552674324) (lf 3490133) (lf 3490133))) (node (node (lf 46732801122309) (lf 1035913683316555804) (lf 46732801122309) (lf 46732801122309)) (node (lf 46734412128323) (lf 8486484164185122619456) (lf 46734412128323) (lf 46734412128323)) (node (lf 1007735) (lf 138000521052208) (lf 1007735) (lf 1007735)) (node (lf 3473791) (lf 8560262115688654241824) (lf 3473791) (lf 3473791))) (node (node (lf 6375612447) (lf 9371954890327439704108) (lf 6375612447) (lf 6375612447)) (node (lf 121509793800333) (lf 1117004865827848268) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056411) (lf 6051252706886319079432) (lf 2056411) (lf 2056411)) (node (lf 981886979388424203) (lf 101166881488944) (lf 981886979388424203) (lf 981886979388424203))) (node (node (lf 3288637449) (lf 119853881704500) (lf 3288637449) (lf 3288637449)) (node (lf 137453719216282) (lf 1144039658134257764) (lf 137453719216282) (lf 137453719216282)) (node (lf 3227927) (lf 666609716973174796) (lf 3227927) (lf 3227927)) (lf 1116987273641295896))) (node (node (node (lf 13422895236) (lf 900805692213329948) (lf 13422895236) (lf 13422895236)) (node (lf 34638576115739) (lf 15301689444) (lf 34638576115739) (lf 34638576115739)) (node (lf 991337) (lf 137999044821018) (lf 991337) (lf 991337)) (node (lf 3490145) (lf 765702099425329174) (lf 3490145) (lf 3490145))) (node (node (lf 48930482233367) (lf 109962706092076) (lf 48930482233367) (lf 48930482233367)) (node (lf 1026932878448541828) (lf 9150503904843137646664) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023635) (lf 138001460543550) (lf 2023635) (lf 2023635)) (node (lf 10469212171) (lf 972878685588357156) (lf 10469212171) (lf 10469212171))) (node (node (lf 87046201075363972919820304) (lf 15301640244) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933972254741) (lf 1035953265466703956) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438225983) (lf 747672309632122888) (lf 69826438225983) (lf 69826438225983)) (node (lf 981896874993221643) (lf 104465953439806) (lf 981896874993221643) (lf 981896874993221643))) (node (node (lf 102266125508770) (lf 12482936890) (lf 102266125508770) (lf 102266125508770)) (node (lf 12913288357382577635358) (lf 1103473177297993736) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3244321) (lf 828753600296828940) (lf 3244321) (lf 3244321)) (lf 704536))) (node (node (node (lf 112710479093893) (lf 837755299711893532) (lf 112710479093893) (lf 112710479093893)) (node (lf 140200686117051) (lf 981886979388637242) (lf 140200686117051) (lf 140200686117051)) (node (lf 109412288176133265261609002) (lf 134702523777060) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539307) (lf 12348604438) (lf 3539307) (lf 3539307))) (node (node (lf 120409073868947) (lf 8043645201829859950636) (lf 120409073868947) (lf 120409073868947)) (node (lf 57729259970569) (lf 9150566955237920948296) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523817079) (lf 5460866824533992112136) (lf 8523817079) (lf 8523817079)) (node (lf 1026915279751708683) (lf 792724798580326438) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 11476983971) (lf 918844280247222324) (lf 11476983971) (lf 11476983971)) (node (lf 66526426882133) (lf 1117015860944044118) (lf 66526426882133) (lf 66526426882133)) (node (lf 17248821441) (lf 101164197167112) (lf 17248821441) (lf 17248821441)) (node (lf 119853881704459) (lf 1044953873154637912) (lf 119853881704459) (lf 119853881704459))) (node (node (lf 97318390292621) (lf 136352327729216) (lf 97318390292621) (lf 97318390292621)) (node (lf 7181475939) (lf 1130488178260787212) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 720657306387398676) (lf 3359035) (lf 3359035)) (lf 1008916274136809496))))) (node (node (node (node (node (lf 286739) (lf 112155823800344) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 119860189937736) (lf 130304007577741) (lf 130304007577741)) (node (lf 15504007331) (lf 1130500272888872972) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 81370168868884) (lf 3522875) (lf 3522875))) (node (node (lf 112161729912964) (lf 9150449837458353291292) (lf 112161729912964) (lf 112161729912964)) (node (lf 17047216314) (lf 1144016568389910586) (lf 17047216314) (lf 17047216314)) (node (lf 7315742821) (lf 1130496976098770982) (lf 7315742821) (lf 7315742821)) (node (lf 3457393) (lf 1044942872669356054) (lf 3457393) (lf 3457393))) (node (node (lf 119859250946194) (lf 900814490588217388) (lf 119859250946194) (lf 119859250946194)) (node (lf 14564270277) (lf 1026930673317609544) (lf 14564270277) (lf 14564270277)) (node (lf 7986798679) (lf 6272523563778688778248) (lf 7986798679) (lf 7986798679)) (node (lf 105557411659787) (lf 101166210400294) (lf 105557411659787) (lf 105557411659787))) (node (node (lf 3557072931) (lf 109958276907060) (lf 3557072931) (lf 3557072931)) (node (lf 66526426882121) (lf 136347495776342) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260675) (lf 7231979435594699227144) (lf 3260675) (lf 3260675)) (node (lf 1117015860944044043) (lf 882809985267433534) (lf 1117015860944044043) (lf 1117015860944044043)))) (node (node (node (lf 1409392645) (lf 123151745466392) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 704596) (lf 1450033) (lf 1450033)) (node (lf 9003056068993060733092) (lf 137998642167828) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457353) (lf 828753600833699860) (lf 3457353) (lf 3457353))) (node (node (lf 10403094675) (lf 1116978477548617756) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231119008) (lf 8265060184905422045248) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 69826438324327) (lf 1130511270018580522) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375485) (lf 855785095008075808) (lf 3375485) (lf 3375485))) (node (node (lf 88521223348365) (lf 1026915279752052780) (lf 88521223348365) (lf 88521223348365)) (node (lf 1679437) (lf 1144026463994560588) (lf 1679437) (lf 1679437)) (node (lf 9445854497302812360920) (lf 720650709317632008) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 704523) (lf 1044926380397887526) (lf 704523) (lf 704523))) (node (node (lf 1368226) (lf 136347495596084) (lf 1368226) (lf 1368226)) (node (lf 15034163400) (lf 9371972933313251541088) (lf 15034163400) (lf 15034163400)) (node (lf 3162383) (lf 5682263784414951669772) (lf 3162383) (lf 3162383)) (node (lf 85769020735512) (lf 1044953867785846872) (lf 85769020735512) (lf 85769020735512)))) (node (node (node (lf 188423) (lf 125351439925272) (lf 188423) (lf 188423)) (node (lf 12550824099) (lf 125358956118106) (lf 12550824099) (lf 12550824099)) (node (lf 66527500755045) (lf 1130493676758532122) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 1044916484390305812) (lf 3359067) (lf 3359067))) (node (node (lf 10470203538) (lf 918828887084269612) (lf 10470203538) (lf 10470203538)) (node (lf 46734412128261) (lf 8486511185782886891584) (lf 46734412128261) (lf 46734412128261)) (node (lf 1007699) (lf 104465953628222) (lf 1007699) (lf 1007699)) (node (lf 94560952975371) (lf 7969741127546529169444) (lf 94560952975371) (lf 94560952975371))) (node (node (lf 6375596055) (lf 9371981911925203976236) (lf 6375596055) (lf 6375596055)) (node (lf 15101173961) (lf 136347495612500) (lf 15101173961) (lf 15101173961)) (node (lf 2056413) (lf 8560009900915381501960) (lf 2056413) (lf 2056413)) (node (lf 918839882200645643) (lf 882802288686039088) (lf 918839882200645643) (lf 918839882200645643))) (node (node (lf 1400875) (lf 1117015860944044084) (lf 1400875) (lf 1400875)) (node (lf 14832853149) (lf 138000118751274) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 792710503452557324) (lf 3195163) (lf 3195163)) (lf 119852807651352))) (node (node (node (lf 352267) (lf 1116978477548339228) (lf 352267) (lf 352267)) (node (lf 11585104749883086422042) (lf 139653412798566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904835899593) (lf 134702523744288) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424613) (lf 792724797103849494) (lf 3424613) (lf 3424613))) (node (node (lf 48930482233353) (lf 123156845821996) (lf 48930482233353) (lf 48930482233353)) (node (lf 12027736542807803314182) (lf 109958277005384) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859795) (lf 138001460871230) (lf 1859795) (lf 1859795)) (node (lf 1008892084880637963) (lf 7969876235535350530084) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 123158188531868) (lf 1008908577555300404) (lf 123158188531868) (lf 123158188531868)) (node (lf 52232775721031) (lf 1144040757645852756) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358953151) (lf 828755799051681800) (lf 141304358953151) (lf 141304358953151)) (node (lf 1144026463994478603) (lf 972885284000301124) (lf 1144026463994478603) (lf 1144026463994478603))) (node (node (lf 1417261) (lf 12483117114) (lf 1417261) (lf 1417261)) (node (lf 193520556818464) (lf 134702523547656) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195179) (lf 7969786150348663422988) (lf 3195179) (lf 3195179)) (lf 868376)))) (node (node (node (node (lf 1204357) (lf 1035940071326973976) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907596) (lf 13422641224) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 107598678076773038304280612) (lf 137998105427980) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506497) (lf 828750302298767380) (lf 3506497) (lf 3506497))) (node (node (lf 1140957193) (lf 9150503880653881835548) (lf 1140957193) (lf 1140957193)) (node (lf 175926223028256) (lf 1008908578226700346) (lf 175926223028256) (lf 175926223028256)) (node (lf 893005) (lf 134702523793446) (lf 893005) (lf 893005)) (node (lf 3359091) (lf 7231844337501482516506) (lf 3359091) (lf 3359091))) (node (node (lf 15944730714125) (lf 8412634126500250615852) (lf 15944730714125) (lf 15944730714125)) (node (lf 128106595131529) (lf 1117002666804592712) (lf 128106595131529) (lf 128106595131529)) (node (lf 139654621749478) (lf 666607513118081032) (lf 139654621749478) (lf 139654621749478)) (node (lf 119852807651339) (lf 1044936279760633894) (lf 119852807651339) (lf 119852807651339))) (node (node (lf 3557072901) (lf 981896874993221684) (lf 3557072901) (lf 3557072901)) (node (lf 66526963769429) (lf 8486511200076538052698) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 7969876220142187741192) (lf 3482023) (lf 3482023)) (node (lf 136347495776267) (lf 972885277557702724) (lf 136347495776267) (lf 136347495776267)))) (node (node (node (lf 4630814725) (lf 139646433148952) (lf 4630814725) (lf 4630814725)) (node (lf 4362477613) (lf 15435874388) (lf 4362477613) (lf 4362477613)) (node (lf 61029942616135) (lf 137999715434518) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440973) (lf 7969786154746709934100) (lf 3440973) (lf 3440973))) (node (node (lf 1220629) (lf 9150566931048665137180) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 1008911876090396736) (lf 4765294659) (lf 4765294659)) (node (lf 1657385143260479536) (lf 138000118693930) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3473789) (lf 1044936279357980704) (lf 3473789) (lf 3473789))) (node (node (lf 990879889489084564) (lf 1144008871808516140) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1495254455082893324) (lf 8486511192379956658252) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 9445854496202495295672) (lf 101164196741128) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 868359) (lf 101166479032362) (lf 868359) (lf 868359))) (node (node (lf 15436406946) (lf 125351037157428) (lf 15436406946) (lf 15436406946)) (node (lf 52232909840411) (lf 1117015860944126048) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 6272559594774731063308) (lf 3293455) (lf 3293455)) (lf 11543085080))) (node (node (node (lf 1677860873) (lf 774704901304713244) (lf 1677860873) (lf 1677860873)) (node (lf 11363716796102272647188) (lf 139652607492186) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66527500755017) (lf 138001058578458) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490139) (lf 1044916484793237524) (lf 3490139) (lf 3490139))) (node (node (lf 10256524826167014998022) (lf 1008900880973856812) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125907840311491) (lf 9371972915721065496640) (lf 125907840311491) (lf 125907840311491)) (node (lf 679987) (lf 16845832266) (lf 679987) (lf 679987)) (node (lf 5771558923) (lf 828759099465662500) (lf 5771558923) (lf 5771558923))) (node (node (lf 35736342732825) (lf 12885426228) (lf 35736342732825) (lf 35736342732825)) (node (lf 6107603027) (lf 119853881704532) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 828752500516749320) (lf 2007277) (lf 2007277)) (node (lf 105560230330379) (lf 972874282441457712) (lf 105560230330379) (lf 105560230330379))) (node (node (lf 58827831894059) (lf 1144039658134208564) (lf 58827831894059) (lf 58827831894059)) (node (lf 53332690034775) (lf 1130480481410842632) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 7969687071156861091852) (lf 3375389) (lf 3375389)) (lf 136347495333912))) (node (node (node (lf 42333143932933) (lf 10469687324) (lf 42333143932933) (lf 42333143932933)) (node (lf 1126004372998013082) (lf 864793388808405050) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136355080077512) (lf 137999447474208) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424615) (lf 1044926379994693654) (lf 3424615) (lf 3424615))) (node (node (lf 50031738724379) (lf 136350985551916) (lf 50031738724379) (lf 50031738724379)) (node (lf 57729259987013) (lf 1008916274136924232) (lf 57729259987013) (lf 57729259987013)) (node (lf 991349) (lf 16845226054) (lf 991349) (lf 991349)) (node (lf 1144000075715018763) (lf 972867685774458916) (lf 1144000075715018763) (lf 1144000075715018763))) (node (node (lf 2886000675) (lf 105558753935412) (lf 2886000675) (lf 2886000675)) (node (lf 65427317907527) (lf 1008926169741606998) (lf 65427317907527) (lf 65427317907527)) (node (lf 140754603163838) (lf 792708305905909768) (lf 140754603163838) (lf 140754603163838)) (node (lf 136347495596039) (lf 12348637254) (lf 136347495596039) (lf 136347495596039))) (node (node (lf 26941055082509) (lf 12885590080) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101304993) (lf 137997836697608) (lf 15101304993) (lf 15101304993)) (node (lf 3522861) (lf 101164465766412) (lf 3522861) (lf 3522861)) (lf 1008908577555300376)))) (node (node (node (node (lf 1597587) (lf 119852807913496) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 13690912844) (lf 4228259887) (lf 4228259887)) (node (lf 130307766132963) (lf 1130493676355878932) (lf 130307766132963) (lf 130307766132963)) (node (lf 3195205) (lf 6125057704176870785044) (lf 3195205) (lf 3195205))) (node (node (lf 3288473609) (lf 1026906483659014172) (lf 3288473609) (lf 3288473609)) (node (lf 141300197744825) (lf 9150611983537613340730) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315497005) (lf 137999849930790) (lf 7315497005) (lf 7315497005)) (node (lf 3408249) (lf 765696604014723098) (lf 3408249) (lf 3408249))) (node (node (lf 1279039888305635348) (lf 981879282807242796) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 128107668906121) (lf 1008918473160163404) (lf 128107668906121) (lf 128107668906121)) (node (lf 1693419988264583256) (lf 6124985639985762959368) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 139646432870411) (lf 91265773912102) (lf 139646432870411) (lf 139646432870411))) (node (node (lf 125905692565667) (lf 1117004865827602484) (lf 125905692565667) (lf 125905692565667)) (node (lf 66526426865689) (lf 1026940568922259546) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 972852292208902152) (lf 3211529) (lf 3211529)) (node (lf 10469212184) (lf 8560262135479863541828) (lf 10469212184) (lf 10469212184)))) (node (node (node (lf 13221568645) (lf 1117012562409111576) (lf 13221568645) (lf 13221568645)) (node (lf 532529) (lf 14630469718) (lf 532529) (lf 532529)) (node (lf 108203214782563847118798918) (lf 16443179030) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391829) (lf 101165002440724) (lf 3391829) (lf 3391829))) (node (node (lf 46731190542357) (lf 9150593952646429409308) (lf 46731190542357) (lf 46731190542357)) (node (lf 15235326147) (lf 1144019866924777536) (lf 15235326147) (lf 15235326147)) (node (lf 974965) (lf 1130507971886301232) (lf 974965) (lf 974965)) (node (lf 3383707) (lf 972865486348402720) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 8486511174787770613804) (lf 2214846491) (lf 2214846491)) (node (lf 15906480325) (lf 1026932872340865100) (lf 15906480325) (lf 15906480325)) (node (lf 1007707) (lf 1044909887320145928) (lf 1007707) (lf 1007707)) (node (lf 918836583665713163) (lf 972870983906574378) (lf 918836583665713163) (lf 918836583665713163))) (node (node (lf 3288653833) (lf 1008926169741606964) (lf 3288653833) (lf 3288653833)) (node (lf 12765696389844702937114) (lf 9150621013826612281444) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227925) (lf 666609715362562060) (lf 3227925) (lf 3227925)) (lf 981879282806915096))) (node (node (node (lf 1122436) (lf 9150359765465805717532) (lf 1122436) (lf 1122436)) (node (lf 2031801) (lf 136354475212896) (lf 2031801) (lf 2031801)) (node (lf 860261) (lf 84670650335258) (lf 860261) (lf 860261)) (node (lf 3318163) (lf 972865486348091414) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 1144008871808237612) (lf 13745439023113) (lf 13745439023113)) (node (lf 1026932878649893058) (lf 1144019866924957760) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2007267) (lf 127555697860712) (lf 2007267) (lf 2007267)) (node (lf 136347495104523) (lf 792723701753053220) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 53330676293649) (lf 704564) (lf 53330676293649) (lf 53330676293649)) (node (lf 14698569923) (lf 123152416637012) (lf 14698569923) (lf 14698569923)) (node (lf 2089087) (lf 738665113061720072) (lf 2089087) (lf 2089087)) (node (lf 1144024264971190283) (lf 882809992917844030) (lf 1144024264971190283) (lf 1144024264971190283))) (node (node (lf 90068884532267570048622602) (lf 139646433312820) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53332690001951) (lf 1130491476527284232) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522845) (lf 7969732107153134878732) (lf 3522845) (lf 3522845)) (lf 13422362648))) (node (node (node (lf 81000834017446539126980612) (lf 136349911810076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823350956091) (lf 9150449853951027707962) (lf 69823350956091) (lf 69823350956091)) (node (lf 61030076604459) (lf 1130496975964553252) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 1044931877552914454) (lf 3441003) (lf 3441003))) (node (node (lf 85232590957989897410068490) (lf 9150422824656682041388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57729259986953) (lf 1144024264971305032) (lf 57729259986953) (lf 57729259986953)) (node (lf 2040053) (lf 138004279394398) (lf 2040053) (lf 2040053)) (node (lf 918828887084204043) (lf 1044925280886259748) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 11476967587) (lf 105560230330420) (lf 11476967587) (lf 11476967587)) (node (lf 1777753) (lf 1026943867054456918) (lf 1777753) (lf 1777753)) (node (lf 17249067201) (lf 855785093397463048) (lf 17249067201) (lf 17249067201)) (node (lf 139646433148939) (lf 12348932166) (lf 139646433148939) (lf 139646433148939))) (node (node (lf 11068532857727317475340) (lf 125357211287616) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 17248821409) (lf 137997836992520) (lf 17248821409) (lf 17248821409)) (node (lf 3473717) (lf 76973196525580) (lf 3473717) (lf 3473717)) (lf 918844280247222296)))) (node (node (node (node (lf 872488965) (lf 7114227736) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 126457528238156) (lf 7449468971) (lf 7449468971)) (node (lf 128108474179749) (lf 101165002874900) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227975) (lf 7969732111551181389844) (lf 3227975) (lf 3227975))) (node (node (lf 1812111379) (lf 1144000075715477532) (lf 1812111379) (lf 1812111379)) (node (lf 141300197695665) (lf 1144016568390074426) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307430383788) (lf 1130531060959739942) (lf 130307430383788) (lf 130307430383788)) (node (lf 3506553) (lf 828752502127362080) (lf 3506553) (lf 3506553))) (node (node (lf 88521223397517) (lf 94565114216492) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829979607107) (lf 1144026463994544204) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905775325369) (lf 666607516339306504) (lf 136905775325369) (lf 136905775325369)) (node (lf 13422362635) (lf 8560262118987189125158) (lf 13422362635) (lf 13422362635))) (node (node (lf 125355399856260) (lf 123151745450036) (lf 125355399856260) (lf 125355399856260)) (node (lf 66526426767385) (lf 1117012562409242714) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 972852293685411848) (lf 3195149) (lf 3195149)) (node (lf 981870486713761816) (lf 127550328913990) (lf 981870486713761816) (lf 981870486713761816)))) (node (node (node (lf 11074183301) (lf 123152416636952) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 868438) (lf 1466419) (lf 1466419)) (node (lf 1108013067185963174) (lf 138003205521430) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3539285) (lf 101165002768404) (lf 3539285) (lf 3539285))) (node (node (lf 83417800140907063963435012) (lf 9372062967922403770396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 46734412161093) (lf 981890278997311552) (lf 46734412161093) (lf 46734412161093)) (node (lf 974947) (lf 1130522265537675312) (lf 974947) (lf 974947)) (node (lf 3506559) (lf 1044923081863004192) (lf 3506559) (lf 3506559))) (node (node (lf 2080595991) (lf 8486529189186280128556) (lf 2080595991) (lf 2080595991)) (node (lf 1062970472097415308) (lf 9372062994310682837068) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056379) (lf 828750301493461000) (lf 2056379) (lf 2056379)) (node (lf 1026922976333217803) (lf 972878686393663536) (lf 1026922976333217803) (lf 1026922976333217803))) (node (node (lf 7046832165) (lf 1117012562409111604) (lf 7046832165) (lf 7046832165)) (node (lf 1126020867820241050) (lf 1117019159479009382) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3277079) (lf 8559955859918876213260) (lf 3277079) (lf 3277079)) (lf 1144008871808172056))) (node (node (node (lf 1638537) (lf 85767678754844) (lf 1638537) (lf 1638537)) (node (lf 34638576050203) (lf 136354743648356) (lf 34638576050203) (lf 34638576050203)) (node (lf 860233) (lf 1130531060154433562) (lf 860233) (lf 860233)) (node (lf 3514795) (lf 792723697592205334) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 112161729380396) (lf 48929945346057) (lf 48929945346057)) (node (lf 1026932878649892996) (lf 109956934828104) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2023603) (lf 138001460576318) (lf 2023603) (lf 2023603)) (node (lf 864776894657298443) (lf 101166076379172) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 123708011454621) (lf 15435874356) (lf 123708011454621) (lf 123708011454621)) (node (lf 12544308436063486623812) (lf 125351439925332) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 14093884496544902529118) (lf 7969741112153366380552) (lf 14093884496544902529118) (lf 14093884496544902529118)) (node (lf 1008918473160097803) (lf 1044939579503476798) (lf 1008918473160097803) (lf 1008918473160097803))) (node (node (lf 11544125602) (lf 12482953274) (lf 11544125602) (lf 11544125602)) (node (lf 1843297) (lf 1130494775062216712) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 8560036924712169029644) (lf 3277089) (lf 3277089)) (lf 14630469656))) (node (node (node (lf 112711552835717) (lf 9150422815860589019164) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886466746) (lf 102261695610938) (lf 12886466746) (lf 12886466746)) (node (lf 109412288176133265261412394) (lf 1130507971080994852) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3285391) (lf 118759604551702) (lf 3285391) (lf 3285391))) (node (node (lf 102265051635858) (lf 8412580083304722071596) (lf 102265051635858) (lf 102265051635858)) (node (lf 57730333745161) (lf 9371927884122838220872) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121147495) (lf 5682227753418909384712) (lf 8121147495) (lf 8121147495)) (node (lf 94565113888779) (lf 7969786164642314584102) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 12013854883) (lf 109956800512052) (lf 12013854883) (lf 12013854883)) (node (lf 48934106603545) (lf 125351439925334) (lf 48934106603545) (lf 48934106603545)) (node (lf 1157564758855778496) (lf 972878683709308936) (lf 1157564758855778496) (lf 1157564758855778496)) (node (lf 1117012562409111563) (lf 118759604731992) (lf 1117012562409111563) (lf 1117012562409111563))) (node (node (lf 130304007577771) (lf 139650862661696) (lf 130304007577771) (lf 130304007577771)) (node (lf 7181492323) (lf 1130491476795719692) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 738671705165316116) (lf 3391803) (lf 3391803)) (lf 1026930672914726936))))) (node (node (node (node (node (lf 548883) (lf 112155958018072) (lf 548883) (lf 548883)) (node (lf 130303739076749) (lf 123158724870216) (lf 130303739076749) (lf 130303739076749)) (node (lf 1876069) (lf 1130507969470382092) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1044916484389912596) (lf 3350935) (lf 3350935))) (node (node (lf 112161730035853) (lf 9371810766343270563868) (lf 112161730035853) (lf 112161730035853)) (node (lf 1581121) (lf 8486484160886587736122) (lf 1581121) (lf 1581121)) (node (lf 7315742797) (lf 1103478676869480486) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 118753564753942) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 9371846803936382615596) (lf 1286173) (lf 1286173)) (node (lf 15638012101) (lf 9150611991234194735176) (lf 15638012101) (lf 15638012101)) (node (lf 17114800375) (lf 6493884492663606050824) (lf 17114800375) (lf 17114800375)) (node (lf 112155286732811) (lf 101166210433062) (lf 112155286732811) (lf 112155286732811))) (node (node (lf 29140078338083) (lf 1117002666804314164) (lf 29140078338083) (lf 29140078338083)) (node (lf 48934106505241) (lf 139646433312854) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293443) (lf 855758700689211400) (lf 3293443) (lf 3293443)) (node (lf 1144037459110920203) (lf 8560172060188781084734) (lf 1144037459110920203) (lf 1144037459110920203)))) (node (node (node (lf 2483134469) (lf 125351037157400) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622125) (lf 14630469716) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003074083391570215076) (lf 137998642298900) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 7969741118750436147220) (lf 3162443) (lf 3162443))) (node (node (lf 12013707411) (lf 8265123215508996046876) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620231053472) (lf 9150503900445091135552) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 61030076833839) (lf 138000118366250) (lf 61030076833839) (lf 61030076833839)) (node (lf 3391869) (lf 882806692772347936) (lf 3391869) (lf 3391869))) (node (node (lf 121506840682645) (lf 1035922479141011500) (lf 121506840682645) (lf 121506840682645)) (node (lf 42336231399437) (lf 8486484170782192386124) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445854497302812360888) (lf 738665108095549448) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 14630469643) (lf 7969786166841337839658) (lf 14630469643) (lf 14630469643))) (node (node (lf 15436406946) (lf 139646433132596) (lf 15436406946) (lf 15436406946)) (node (lf 16644833497) (lf 1035951066711900256) (lf 16644833497) (lf 16644833497)) (node (lf 3211535) (lf 5903624713299868942348) (lf 3211535) (lf 3211535)) (node (lf 1116978477548142616) (lf 118754638544984) (lf 1116978477548142616) (lf 1116978477548142616)))) (node (node (node (lf 319495) (lf 126450951569432) (lf 319495) (lf 319495)) (node (lf 12550824083) (lf 126458467762266) (lf 12550824083) (lf 12550824083)) (node (lf 7047274597) (lf 1130494776270176282) (lf 7047274597) (lf 7047274597)) (node (lf 3391835) (lf 972858889681436692) (lf 3391835) (lf 3391835))) (node (node (lf 10000416900) (lf 94563637559340) (lf 10000416900) (lf 10000416900)) (node (lf 97926681079912863791333380) (lf 1008911876761583680) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1007667) (lf 138001461477438) (lf 1007667) (lf 1007667)) (node (lf 102258473893899) (lf 8560036937906308562980) (lf 102258473893899) (lf 102258473893899))) (node (node (lf 6375858207) (lf 1116987273641803820) (lf 6375858207) (lf 6375858207)) (node (lf 15034056904) (lf 139646433149012) (lf 15034056904) (lf 15034056904)) (node (lf 2105589) (lf 6125057697579801018376) (lf 2105589) (lf 2105589)) (node (lf 105558888153099) (lf 7969876242132420296752) (lf 105558888153099) (lf 105558888153099))) (node (node (lf 25841543503907) (lf 1144037459110920244) (lf 25841543503907) (lf 25841543503907)) (node (lf 15101305037) (lf 138001460928574) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 7010456379322219577356) (lf 3244315) (lf 3244315)) (lf 125351036878872))) (node (node (node (lf 614411) (lf 1144000075715215388) (lf 614411) (lf 614411)) (node (lf 105015911211163) (lf 16643981418) (lf 105015911211163) (lf 105015911211163)) (node (lf 136355080093924) (lf 1130507970812559392) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 101166210138134) (lf 3457381) (lf 3457381))) (node (node (lf 10330573015638421438472) (lf 125355869110316) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12027736550504384708614) (lf 1117002666804412488) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1859763) (lf 16844931142) (lf 1859763) (lf 1859763)) (node (lf 85769020735499) (lf 8560172045895129923620) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 1335331) (lf 102261695397940) (lf 1335331) (lf 1335331)) (node (lf 52232775720983) (lf 136347495776340) (lf 52232775720983) (lf 52232775720983)) (node (lf 140754603163894) (lf 8560054936911655288840) (lf 140754603163894) (lf 140754603163894)) (node (lf 5772050443) (lf 107764488323140) (lf 5772050443) (lf 5772050443))) (node (node (lf 26941055131685) (lf 136351925076026) (lf 26941055131685) (lf 26941055131685)) (node (lf 193520556769312) (lf 138001058430984) (lf 193520556769312) (lf 193520556769312)) (node (lf 3309867) (lf 8560081960708442816524) (lf 3309867) (lf 3309867)) (lf 16643981336)))) (node (node (node (node (lf 1335429) (lf 1117004865827602456) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 136352864600136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 107598678058756990325784612) (lf 1130488178797658132) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522881) (lf 7231844334202947633172) (lf 3522881) (lf 3522881))) (node (node (lf 2214731789) (lf 85767679016988) (lf 2214731789) (lf 2214731789)) (node (lf 175926222913568) (lf 9150593969139103825978) (lf 175926222913568) (lf 175926222913568)) (node (lf 892973) (lf 101166210834470) (lf 892973) (lf 892973)) (node (lf 3424627) (lf 7969714100451206758426) (lf 3424627) (lf 3424627))) (node (node (lf 18143888187405) (lf 918828889097732140) (lf 18143888187405) (lf 18143888187405)) (node (lf 15638143177) (lf 1144024264971468872) (lf 15638143177) (lf 15638143177)) (node (lf 2039929) (lf 5682263782215928414216) (lf 2039929) (lf 2039929)) (node (lf 125351036878859) (lf 101166210727974) (lf 125351036878859) (lf 125351036878859))) (node (node (lf 6778429477) (lf 1008918473160097844) (lf 6778429477) (lf 6778429477)) (node (lf 53332287332377) (lf 1008926170412744794) (lf 53332287332377) (lf 53332287332377)) (node (lf 3514795) (lf 8560172030501967134728) (lf 3514795) (lf 3514795)) (node (lf 139646433312779) (lf 1044942872669372484) (lf 139646433312779) (lf 139646433312779)))) (node (node (node (lf 9463472261) (lf 1008926169741606936) (lf 9463472261) (lf 9463472261)) (node (lf 401453) (lf 868436) (lf 401453) (lf 401453)) (node (lf 61029942616103) (lf 137999849668630) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 8560081965106489327636) (lf 3457357) (lf 3457357))) (node (node (lf 29139004465171) (lf 9371927859933582409756) (lf 29139004465171) (lf 29139004465171)) (node (lf 5033730115) (lf 1035933474257272896) (lf 5033730115) (lf 5033730115)) (node (lf 202317522370608) (lf 101166881873968) (lf 202317522370608) (lf 202317522370608)) (node (lf 3506557) (lf 101165808074784) (lf 3506557) (lf 3506557))) (node (node (lf 990879889489084556) (lf 981879283881033772) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12249124496039062568972) (lf 1008918473831350348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056315) (lf 882780298318888968) (lf 2056315) (lf 2056315)) (node (lf 868363) (lf 1044936280029069354) (lf 868363) (lf 868363))) (node (node (lf 3288653861) (lf 7114244148) (lf 3288653861) (lf 3288653861)) (node (lf 50033349713947) (lf 1144037459111002208) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 6493920523659648335884) (lf 3326223) (lf 3326223)) (lf 918828887084204056))) (node (node (node (lf 4899086345) (lf 7527046286976412385308) (lf 4899086345) (lf 4899086345)) (node (lf 1387172460461588500) (lf 125359358771296) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7047274569) (lf 1130507970409906202) (lf 7047274569) (lf 7047274569)) (node (lf 3539291) (lf 738678302235164694) (lf 3539291) (lf 3539291))) (node (node (lf 84023517438318590189256710) (lf 1035922479140732972) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125907840344261) (lf 1035933474525855808) (lf 125907840344261) (lf 125907840344261)) (node (lf 111830139851395718072385586) (lf 134704671424600) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 119852807421963) (lf 792723699068698660) (lf 119852807421963) (lf 119852807421963))) (node (node (lf 53328528777241) (lf 13422362676) (lf 53328528777241) (lf 53328528777241)) (node (lf 6107619411) (lf 1117012562409111636) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 738665110377365512) (lf 2007261) (lf 2007261)) (node (lf 1116998268757737483) (lf 972874282844225584) (lf 1116998268757737483) (lf 1116998268757737483))) (node (node (lf 58827831861283) (lf 126450951569460) (lf 58827831861283) (lf 58827831861283)) (node (lf 69825498701915) (lf 1130484879457419272) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440925) (lf 7231844329804901122060) (lf 3440925) (lf 3440925)) (lf 139646432870424))) (node (node (node (lf 42334217805837) (lf 119857237147676) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126002723126591642) (lf 8043645209526441345082) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 61030211084363) (lf 137999447605280) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457383) (lf 792726996127137814) (lf 3457383) (lf 3457383))) (node (node (lf 85231410240267290920763402) (lf 139649520484396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 40136939708425) (lf 1026930672914841672) (lf 40136939708425) (lf 40136939708425)) (node (lf 958565) (lf 138003205521482) (lf 958565) (lf 958565)) (node (lf 94561490010123) (lf 8560262117887677497380) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 3422904355) (lf 981890277923356724) (lf 3422904355) (lf 3422904355)) (node (lf 52232641372183) (lf 1026940568519524438) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204511772862) (lf 7969786148149640167432) (lf 140204511772862) (lf 140204511772862)) (node (lf 136347495596043) (lf 118759604551750) (lf 136347495596043) (lf 136347495596043))) (node (node (lf 11068262641749675245580) (lf 12885606464) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 17248821465) (lf 1130522262853320712) (lf 17248821465) (lf 17248821465)) (node (lf 3375413) (lf 1044936278015803404) (lf 3375413) (lf 3375413)) (lf 981890277923356696)))) (node (node (node (node (lf 1597603) (lf 123151745450008) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 119860458373196) (lf 7449485359) (lf 7449485359)) (node (lf 128108474425541) (lf 1130496974890811412) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342661) (lf 6493992585651732906004) (lf 3342661) (lf 3342661))) (node (node (lf 3288604689) (lf 1035913683047972892) (lf 3288604689) (lf 3288604689)) (node (lf 106115691323553) (lf 9371972912422530613306) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676941) (lf 137999849963558) (lf 15906676941) (lf 15906676941)) (node (lf 3424633) (lf 882806692369694746) (lf 3424633) (lf 3424633))) (node (node (lf 1279039888305635340) (lf 1008900880974118956) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1044953874296242312) (lf 1035940071327039564) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1693419988130267224) (lf 6493920521460625080328) (lf 1693419988130267224) (lf 1693419988130267224)) (node (lf 12482723851) (lf 1044926379994955814) (lf 12482723851) (lf 12482723851))) (node (node (lf 125905692565637) (lf 1144026463994478644) (lf 125905692565637) (lf 125905692565637)) (node (lf 66526963769417) (lf 9371972930014716657754) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 1044909887320571912) (lf 3227913) (lf 3227913)) (node (lf 900805692213133336) (lf 1044942873072304196) (lf 900805692213133336) (lf 900805692213133336)))) (node (node (node (lf 10000375941) (lf 1144034160575987736) (lf 10000375941) (lf 10000375941)) (node (lf 1450156) (lf 15033172054) (lf 1450156) (lf 1450156)) (node (lf 108203214782563847118798886) (lf 16845832214) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 972878684514615316) (lf 3424597) (lf 3424597))) (node (node (lf 46732801155093) (lf 1026906484061798428) (lf 46732801155093) (lf 46732801155093)) (node (lf 124258908405955) (lf 981890277923536960) (lf 124258908405955) (lf 124258908405955)) (node (lf 958563) (lf 1130511270421233712) (lf 958563) (lf 958563)) (node (lf 3408255) (lf 1044923081460072480) (lf 3408255) (lf 3408255))) (node (node (lf 2214846487) (lf 1008900881645305900) (lf 2214846487) (lf 2214846487)) (node (lf 13758931085) (lf 9150611993433217990732) (lf 13758931085) (lf 13758931085)) (node (lf 1007675) (lf 5903651732698609958920) (lf 1007675) (lf 1007675)) (node (lf 102260219002891) (lf 855785096081817648) (lf 102260219002891) (lf 102260219002891))) (node (node (lf 7046832167) (lf 1026940568519524404) (lf 7046832167) (lf 7046832167)) (node (lf 12765696388194831515674) (lf 9371981942711529554020) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162391) (lf 666609715630997516) (lf 3162391) (lf 3162391)) (lf 1026915279751708696))) (node (node (node (lf 13422895236) (lf 9371720694350722990108) (lf 13422895236) (lf 13422895236)) (node (lf 16644571321) (lf 139653010145376) (lf 16644571321) (lf 16644571321)) (node (lf 8121032805) (lf 137999044657178) (lf 8121032805) (lf 8121032805)) (node (lf 3408225) (lf 1044923081459761174) (lf 3408225) (lf 3408225))) (node (node (lf 48929945346069) (lf 102266124582956) (lf 48929945346069) (lf 48929945346069)) (node (lf 918844288368394372) (lf 918844280784126024) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056439) (lf 16845832302) (lf 2056439) (lf 2056439)) (node (lf 774704900767711243) (lf 882806693040783396) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 87045020344130017658339344) (lf 14630469684) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14698569875) (lf 1117015860944044116) (lf 14698569875) (lf 14698569875)) (node (lf 69826975227967) (lf 6494001586253917896712) (lf 69826975227967) (lf 69826975227967)) (node (lf 112155823800331) (lf 104465953243198) (lf 112155823800331) (lf 112155823800331))) (node (node (lf 90068884532267569981440010) (lf 1144050653250650164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 69825498701855) (lf 1103472077786349576) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178785) (lf 8560027917512914272268) (lf 3178785) (lf 3178785)) (lf 13690830872))) (node (node (node (lf 81000834017453136196747268) (lf 7527109337371195686940) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 69823350956079) (lf 9371810782835944980538) (lf 69823350956079) (lf 69823350956079)) (node (lf 58830516477995) (lf 1103478676735262756) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 104465953177622) (lf 3457387) (lf 3457387))) (node (node (lf 102814874558611) (lf 864785692092792876) (lf 102814874558611) (lf 102814874558611)) (node (lf 57730333745221) (lf 8265123239698251857992) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007269) (lf 16845226078) (lf 2007269) (lf 2007269)) (node (lf 94563771711499) (lf 828755801064947750) (lf 94563771711499) (lf 94563771711499))) (node (node (lf 12013838499) (lf 1116998268757737524) (lf 12013838499) (lf 12013838499)) (node (lf 53332287348821) (lf 1035951066443415638) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018081) (lf 882806691161735176) (lf 17249018081) (lf 17249018081)) (node (lf 1026940568519524363) (lf 12348801098) (lf 1026940568519524363) (lf 1026940568519524363))) (node (node (lf 11068532859376786243596) (lf 126456722931776) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1153045214430691488) (lf 1103463281961631756) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3506485) (lf 972854491634925580) (lf 3506485) (lf 3506485)) (lf 109956800512024)))) (node (node (node (node (lf 1409359877) (lf 136347495596056) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 13691076684) (lf 4228243495) (lf 4228243495)) (node (lf 130307497435301) (lf 138001058529300) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260743) (lf 738671709057744916) (lf 3260743) (lf 3260743))) (node (node (lf 1812127763) (lf 981870486714236956) (lf 1812127763) (lf 1812127763)) (node (lf 141300197695649) (lf 9372062984415078187066) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449960551) (lf 137999850258470) (lf 7449960551) (lf 7449960551)) (node (lf 3539321) (lf 7969732118148251156512) (lf 3539321) (lf 3539321))) (node (node (lf 121506840682651) (lf 1116987273641623596) (lf 121506840682651) (lf 121506840682651)) (node (lf 12175256454401242972170) (lf 981896874993303628) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 141303956185305) (lf 7969660047360073564168) (lf 141303956185305) (lf 141303956185305)) (node (lf 13690830855) (lf 972868786359828518) (lf 13690830855) (lf 13690830855))) (node (node (lf 1026915284114751620) (lf 125351037141044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 103971162662587912732344344) (lf 1144034160576118874) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244301) (lf 1044909887320735752) (lf 3244301) (lf 3244301)) (node (lf 1008892084880637976) (lf 7382745158) (lf 1008892084880637976) (lf 1008892084880637976)))) (node (node (node (lf 13221666949) (lf 1117015860944044056) (lf 13221666949) (lf 13221666949)) (node (lf 3959857203) (lf 16643981398) (lf 3959857203) (lf 3959857203)) (node (lf 135255434215590) (lf 16845094934) (lf 135255434215590) (lf 135255434215590)) (node (lf 3424599) (lf 7969876226739257507860) (lf 3424599) (lf 3424599))) (node (node (lf 83418980732527781374738436) (lf 11543150636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 55530505183301) (lf 9150566950839874437184) (lf 55530505183301) (lf 55530505183301)) (node (lf 974931) (lf 138000521216048) (lf 974931) (lf 974931)) (node (lf 3539327) (lf 6494001601647080685604) (lf 3539327) (lf 3539327))) (node (node (lf 4228112411) (lf 1026915280154820652) (lf 4228112411) (lf 4228112411)) (node (lf 1679561) (lf 123151745466452) (lf 1679561) (lf 1679561)) (node (lf 208915397509228) (lf 7231844327605877866504) (lf 208915397509228) (lf 208915397509228)) (node (lf 102261695397899) (lf 101166881685552) (lf 102261695397899) (lf 102261695397899))) (node (node (lf 7046733833) (lf 1144034160575987764) (lf 7046733833) (lf 7046733833)) (node (lf 137453652033690) (lf 1144040757645885542) (lf 137453652033690) (lf 137453652033690)) (node (lf 3326231) (lf 666609718046916620) (lf 3326231) (lf 3326231)) (lf 426008))) (node (node (node (lf 13422895236) (lf 981870486713958428) (lf 13422895236) (lf 13422895236)) (node (lf 11585104751532957909034) (lf 139653278580836) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136904835916005) (lf 137999044952090) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539297) (lf 101166075904022) (lf 3539297) (lf 3539297))) (node (node (lf 18143619751945) (lf 11543412780) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630687899719) (lf 981894675970031688) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056419) (lf 1130522266477199422) (lf 2056419) (lf 2056419)) (node (lf 918820090991050763) (lf 1044936279626416164) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 12886220956) (lf 868404) (lf 12886220956) (lf 12886220956)) (node (lf 12544308436063486623764) (lf 1117018059967332436) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14093884496544902529086) (lf 8560036922513145774088) (lf 14093884496544902529086) (lf 14093884496544902529086)) (node (lf 1026932871938015243) (lf 104465953570878) (lf 1026932871938015243) (lf 1026932871938015243))) (node (node (lf 12483657899) (lf 119859250413626) (lf 12483657899) (lf 12483657899)) (node (lf 53332690018337) (lf 1130496974085505032) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 765688907433328652) (lf 3227943) (lf 3227943)) (lf 15033171992))) (node (node (node (lf 112711552966797) (lf 8043645193033766928412) (lf 112711552966797) (lf 112711552966797)) (node (lf 139650863194298) (lf 1116994970223018042) (lf 139650863194298) (lf 139650863194298)) (node (lf 109412288167125515646877738) (lf 137999715713060) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375473) (lf 12348801046) (lf 3375473) (lf 3375473))) (node (node (lf 119857237680274) (lf 8486367059599694495788) (lf 119857237680274) (lf 119857237680274)) (node (lf 12101532535098123534404) (lf 1008916274808094792) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8121147479) (lf 5903588682303826657288) (lf 8121147479) (lf 8121147479)) (node (lf 1116987273641295879) (lf 8560081975002093977638) (lf 1116987273641295879) (lf 1116987273641295879))) (node (node (lf 15235080355) (lf 109956934729780) (lf 15235080355) (lf 15235080355)) (node (lf 53332287348809) (lf 1144039658134208598) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 101164197330952) (lf 3162371) (lf 3162371)) (node (lf 1144034160575987723) (lf 127555697705054) (lf 1144034160575987723) (lf 1144034160575987723))) (node (node (lf 95119232770189) (lf 112163608428616) (lf 95119232770189) (lf 95119232770189)) (node (lf 15504023779) (lf 1130493675819008012) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 747678904554274836) (lf 3440955) (lf 3440955)) (lf 109958276907032))))))
set_option maxRecDepth 524288 in
private def p24361 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29ca32ac00b011641042c045ad8b5a07442f3c6550bcd331e6638c5e985f05d46174cc784ba32b2635c17504191886303862098b314f40fd81de989b00e40ff81750331310e2d3808a986f328412e8cb4985f14f40fc81e0978f30f45e34c2d8b2e167a615c25d03a130961a783cd0765304e1e68ba4981f01940e849e589da420a44cd01f014a04ca439c22d051d1e9613a828a8e5b150c29e869383c6083a2fec6b70bf71aa42fe45a3a09e176a13cc03d018d074e2f386550b4506361009062830b061405980b71131061640e80b90f49040e08181490a8a27940c2812d181e304c43941858bf61a4c4f28103030a33d461280d30fc9061629c8a6904f205240c2854113f241fc138814921020a9a0c2c53b14921cbc396854113f241fc13882a70a8a14f4616895f030a06340c488eb0202407c099807f013207ec50f8c311876074c18c85e7001619542c34c29987e156c6204c158a262ff629f86950d521a9a2f1c6870bc5040e081853b149214e453489e50bf627e483f853d17fa303c080815d14a60f3c6124bfd8bf61f945fe89f920fe035461b829b1852407c6198013036a06946174bfd97fa17ec29c8a690a7629244fc907f0a7a2f4c080815d14a60f3c5f84bfd93ca2ff2609c95f017228ba5fec7e500aa00cc8138a5b12be28bc0c780b71829040e4f285450a7614f46218c1318562ff45ea8055001a00bc099810297fb03543f249e597fa279261ecc3d185603945e84c3d81ba036c5ea4bc7987a31ac06c8bee93cb17ec4fc907f18521f944f2906d17a5279606c80dd189a310c62c829b1896070462e852304a9163e2c7863a8d2714f44f245fb8a7a279481a8cc712be2f1c61c853914d2134c26f852f0a8608fc13085fb0d6a17bc34982490496060c0c78a5b084611048418a670a461f9406b8cdea10713ec28950818a7614f408281010a8a004c00680a5033208040994fdb8d6e191e354864699eb14ec524853914d20f6451e4a9b846a0a2a34bc6990d2d2a4e2d6808a8c83190432e86bc8c6b1aa431a4a8d89e608fc12544458a7614f47ed8a8915362a345498a99079e111467a49f9850e14f44fc89e4a0ff14f453989f98a7229a413a89f8a0fb057415345618a060f4c2b0507b847e0922624cc4908ea315a7eacfd517a531ce0dd8c7297fb029480f4bfb97fa41ec5fc810917f541ee087810b181d2ff66098c43021a2ff283cc00d00a931d60e9808b208217925ffcc7517fe300a83bcc31182e2f7c83ac0d5019941ce0d781b517b131d60f681e918e941c602a85af001a407a837c5db0b2f1a442cb506d80620152835c6b50bf533ae217843319d52ffe0f38bfea0d3325c2198ce68b3b1a8c2ce4fc9899e14fc7e4868ca0cf16442b050659f721982831c039010141860ae82a8a0bf04d4085808b00e61694350859a8b5f151401780310261162e310808b0b1616ba82ec5a90115416e04582e50b524166348861ca0af059c0f1505585620dbc17350538026078a631d04718c541460198fe2a09f1a442dd504d8b761a442d4504b80c6019462448cf894a233a816c125205916de35085b6a05f022c81785928b9319f42e450498a7a05ec0f150398a7a14e481c5047823a40ea822c6a30b89410e108817503c518663508618a0831a8c2d3503f8a7a14e414b8280a07b025c0ab808b205e175a81dc53d0a76040281cc291050140de2db86a10b2516ce35185b2a06b14f429c8284a06714f40ef5031805e0152339c6b703431aa4339419b8336003c0d0502f8d421692816c037010140ae0b981a4a05306d46614685895a16362c68684a04f150c26f84d3006600d4213502589f6157c7ddcfbb0a21408e01a8fd2a0431404359c55f0b231acc2c886a58d4a14fa80fc53d0a760412805d00b0bf505fe0be817f09d5163e2c7869ca03b053c1f1444d89fa1134288411581da04522f8c6a90be1406e278834b06bd406628282df06e1403e29f83e5201e1a9a80bc3e309e20d2c32c863706bd40560a9828ca0270f84808c635201f1aa432b500d8a621582805c6b50bdd3fae12585f38a7e3fac2f9451589da1452347c68f099d40262e786378d3218da2b4c5390a0e15a2322c6b50c89401e29e826b04da09140ee50058b9e400e34c85f2a003137c26a8fce9fff14c42ae84ab0d661ad433f4ffd8ae2149a7fdc4f106f20d2c1ae4ff9801a005416b4ff782ee05d41374ff584de05d40ee4ff384f609aa296c5770a5903060608013033909be29e826e9fe314e42ba85529fdf187c2dec67d0b793fb629f86651fd71a643554fe982ee05e42754fe78622015a721c0a906b138167238e0506d2390a7f2c5090a550c2e18580569fc70c4c02c4fe1874214b27efc4f50a593f7627a85070a513f6e29c853d15393f6623684690a1214a42a084ea9faf0c3402c43f5853608e21f6c3f507da154a7eacbed075a2fc27e9c30900ad3f4629f828b0d4e1aa43044fcf8796154a7e6c5350636121c1d88fcb8a7e19147e4c6b50d493f1e29a8487063611f27e2c4ed0a26103434a86638d52198a7e1c1f11f8314fc2f586870d593efe1e385529f7b14d418d83b69f771a4c7dcc6b50d653ede27684ff071214527dac4ed0a2a13041244fb3891e08cc25941ad82f606b27d8c535079a0d3c1d84faf891a0caa7d6c233091e07c2288c4ed0a21) (q (ReplayFast.packedGroup 6 0x7548488c268d17010c60b868b19552a2e54e8c408ca7010c6548c3b184633c403280d506de41fa0a3ccbb194211d4661404d809a0c6484386530a7614f408280a50132004c419853d03c6051a419c093012a318c66346538012421218cc0090206194c672831908ea337218cc3190ca720cc8248653150f002484648338012040c29d853d106633b462881050026078c653847519cd20ce004804d210e040c29d853d151604140098099014a078c0a38093011a20cc543847518d2411c604483389ae137c21f8cab150a20ca545c0090206317c62390831891051e00481030086051c032808b0b521a442dd8a8b08ea30ec83a8c229517010c54541478086012c0a380670116413483b46538a7614f43294bcb8286310461d8a9d88ea30c2545cc4120ea309a543cc6f208e3032542ccad08663212419c539195a1fae2ad8a648d170dbc8484653820a179600981a486d718642c94319801214ec29e8c4f0142328a0a3c0090a7614f462b8ca90143414c082404d8286051c61f4009a06a0024050836b0632339466e84750a76013441945c59926339429d84df09ae10fc66d84331731156634586110c1e0a3a18cc31906d511de29e89de86d70024050809506d63284824847719710dae00480a1011a14ec29c8c7321260dac8248cab0ab6013441b436b814202346008c730012137c26b843f18fe10cc29d853921290c6612e80a1001214ec29e804d0fd507461448a6e834707a447840f399be4202051c2892101028681a800906d6412418c855908e2018c02181a301420dac82490890116169c35186290012028c2ac847100c6010c0d180a106d64124844808b0b4e1a8c31485e50b8a002412e80f501e6001c002809d020e07440f281e903ce14f429d800904ba14e45458063193233d42ad8081184e00f4641455986d64124004831906d64124651847100c6010c0d180a12112022c2d5867d0ca6169c35185c5001203a4614436b834615641b584d709be10fc05080090a7614e429e8a8915162a1c2528a9c8ab3068c2ac8a85190915660da81a3a06a028465c80a1196a04fc00484772092068c650447789ae137c21f853b0a7232d46448cc3197e0db62ad843317350dae12e81b51925068e03180430142410404585a70d4617140e28009186e03d404f8c328143028409f8cd1207e11c2050c5390a7a0a1405081a32092002418ccca719da336c674816f8a7614e429e825d0ab62a2a050c5390a7a0a140d1904900c6010c050821d0116169c35186290346412464c40a18346412400480630086087404585a70d4618a40508ca3014733944578cdc8143018c021808b0b4e1a8c2f285c5001214ec29785390a7a0c6412e8a89151603d42ad8559000a028c0508bcb03a205bc24484771f910c662d5867d0ca6068c82480090a7614bc29c853d06322f142ad909915162e7c1b6836b1952425e12d905788e611bc7e44c998012018c67b8cab19e222be15888ae8bbf00fc0614471827e050467041a3a06a068c64980090a76137c26b8539212e336a18ec10b0639068e8438c7f027e018c021808b0b5619f432980090a76137c26b8539087e068c64d8c9f0ab642645cd836505be10b464c8afd061e32720d1c13f00c6010c04585a90d22177c004853b0a7214f42388433150e2e6c12e855b1956415c0d14471827e018c021808b0b4e1a8c2e280090a7614bc29c853d19ee2f2c18c816f04ba2a2454580f508e211dc2ac80a301423f2284ec61b21371a8c31450998ab60f6a63fc0090a7614e429e8ce9192a33b42ad8a8b04ba329c0d88c2f18fd30066428c591801425e672843f086642565cd84a11731424e6038c59194541fe045904d019d334629c853d026a0a146334c73995a31646064a858a7a078c0ba8c72863332b48248c9f036241fa0ebc215043e3222004ca850012024c04a8c6d197e0fd466840eb993633dc26f84d70a7a33a421f8433153100265428cf1001240d46704009950a33dc0318043027e088c04585a70d4617142f2862901d641240048caa81d72a1467b8063027e010c111808b0b4e1a8c2f28c9b01d632ac23a825d02da075a075ca85193633dc031813f0086088c04580eb036a32fa075c5a70d4616042d286a10b362a1403180430a7a31640ef81e3181607940b3801d00ea01c418c80eb001540a60da8cb499cb40d46724a9da052327a03ac01d00e92a161d68a85195214e429e8a9d02df339c12e816e950b0eb429e8a84998f02540468c04953b0a1466e4a85a092078c64b8175036232020eaccf706de31020b7ccf319e2156c542400984ba14bc29c853d08ea0eb41d78009153a07540eb83211792155c0b7421d82e2328c10e8ce49853412c29d85390a7a331c54580f5013e30a2663ccc704ba30c4655855b06de0f6a848c0d5019d423e02180d9019d2a1629d85390a7a2a2c54283ad06de30ea846c1031892317a67acc09181a0eb4457c47506450c7629d85390ab60eb44574171843633d20b7c17102de12547e4400984360974003800901ea0c740eb508b8b4a022a844d041042a328a843d0870442088c6495087993e087c6725085988e06d46255083985e06c462250818a7627c2536c3d914d941fe6568c2f1905418e03280671951410610d8213196933d61118cac99bf14ec29c853d149a09d44ef49f993f2) (ReplayFast.packedGroup 6 0x13d429243bb8a760eea1dec53b07790ee629d83b8884313dc210442989ee10a2212c4f70849109e27b84268a4f13d4293452989ea14aa269c4f50a5109b629e826c84d314f413443bf8a760efa23bc03300b10c2e01a830a801300245f8447380122fba238c00917d911be0048be2888b00245ef43af80122f6218ec00917a10a9e0048bce84b700245f4421d80122fca0ebc5730aa5074624b8552834703940ac41718bea05be34385ea82db0fc40b24147824a00dc0654103a06a009a075c3d31245033604d80d30199022e00a82da804f009c29d853d020a004c045853d03c5022e013853b0a7a041400680e90116040a051c00917cd022e02a800917da2f7c23a8bf480bf004c80f4027804e4124846805f004e022c65a800917d241246518cdd0a8a150c0ea805518fa082c018802f0b5e00d40f38c21180e051c66c405f82de017c07580a302e205b466b417189a6135c2a0805d00aa16bc0b2825707420c4c29240a381d6009c05185410546017402a800f09be135c12a81a908c610e2075c027209200240758bf482df009c82480a300122f7c6548ca10a8a150c0ea8055041600c401785af006a305c6018bff194a051e19e810d064e213a051c05f004e41242a181472056028a0b6c16d1999051e11c800905362f9a02fc027209200242a1805f028e2fa466e8cb51946339423a816f00b200c4019802f0b5e082c5ff8bfb10a505be6728cb500122fa4189816e828f150402f82a7004e41240a38cbb18d232a4144825d0345051e013805f0a820a9c0eb817104ba074482484d309be135c2a18fd300b20c4c18884390842051a0adc1730339051e26b854109a6149412e854502b60fdc222814708ea0a2463741d78a820a9c8248cad209232846308289195614ec29c83ad08e507462a2853b0a8614f4018802f0b5e00d45fd833d10f221ec18d887682e341240e8408b801205c45f4405f804e412482580090a7611c402f8be919ba328c6338ce1075a339410e84750ef2336c45786290d46169c045808f2062301a02fc05f19e233cc2ad8027209232a4634800917da151429c854303ae40ac604812f041e320408581eb10ad017e013817100bd075e26f84d7005e01641898439035505c681590490a86028e11b9031041d009e01380a3188e312c0048bd3035e06dc622905118b9028e01380a3192632d40048be903aa06bc63e416f8952338a0b6c53d04ba05c2075c00917be3f540b78bf08147009c00480a317da325c65d81d504b5028e0138009014603ac5ee9031063103ae07583192062313483940eb801214f45f181d501d6003c017872d03c103ae004805517c5028e051903101d5028e0b680a282b714ec29e8a6f14e60eb423a8cf68147150401382a703ae028c64b8cbb18d2011c144809719e200245f68c6919e604fc031853b0a7214f42ad808b158229dc2d280ed0d42221c2eb85af02b60f7c7f38cee8147009c2378541004e0a9c1d780a3063a326a1d7c541054e0c7463640a38a820a9c29d85390512028c1d78abd09422b021d7c13f00c6025c02381d7011616a4348861d0a820a9c18e8289075e2f2402384df09ae14bc29c853d087e33a4158843305ce29c45688acf0a06425a051ccf7075a028a239c55b158111be2a082a7063a32fa18cc5430a7a410c0ef425b835e32020b6c02704b605b4237425b8a860834004853b17be328465583ad04b6238a0d1c53b0a7a29bc29c8a7714da33c20b6c25d004e075c09f80630a76150c29e820d03460c640f4809111e21bcc1d68c9b011605b42d641a3801214ec29e8fd503462f32237c25d0a7600242a1853d17c632fc1d681d5041631e447881eb180a00bc8168fd31fce306465b8cbd06b629ea1b6c5ab01150c761d680f283a3002429d853d17be2f8c5ea8fd504ba074218cc543041a14ec29e8c0518160eb4478825b97fe0756019805482e311d44fc40eb801214ec29c8bf51faa16ec5f8405f801215145fa8fd517e22f540b78bdf18b204bc18e8bcc804f009c62f8c47189e137c26b8539087e31442198a650ab6316a013c0eb038a017c8498c2f18fa009c649804719ca3374031853d03c6059c66d82b1086630e404f800b0b021a8c30d905519c1017e26b84df087e14e402f8cf320d21fac678405f82e2135c26f843f00be135c26f843f0a76075464f8c95193632741d6842d148d075629d825b148e28d467581d519d9096e29785390a7a0eb41d78cf7179233ac53089e314ca11cc237825b0aae3f220b8c4d709be10fc004853b0a722f745fa8beb1faa0db45f840eb88ee423426b800909be14f421f80eb17d233746498cdb19ca10cc23a81710b8903ae26b84df087e11dc846853d04ba03ac679906913c503ae23b908d04ba0c641d680eb19ed11de8468ca308ee32a22ddc55b149911de6568bc50a76137c26b852f0a7214f4653843f150a278c5238a6514c2096c1d7855720ad0c6629d847682e32a6407688bb0b5e0152075c47501d5017e1898469204e0162026c03500bd002681a804d19ba0024026810302e2324c8248ca308ea33920b8c319205201360b88ce7009a05c40048103209233b423a8ca682e30c640048103009a41245438833179605c42dd46538512055a2ddca870a7614f408280a50132002408180430ca6019c04585a90d2216ec545868b08ea))) (q (ReplayFast.packedGroup 6 0x374605980b9103121863e38861016a267a67bce1b1c3a0da46fe4cf58a7a154a679c50b0a5d33c624a832a99df15ec2a94ced8062016a675c4cb049933a61608ce787f6102a672c4bf09823252670c483079e338426484bf08f2338e339855c99c30f3c2418c3319b9337e245818f049a17d42fb85c50c2e1034264835e996f0ffc65b4cdd879e0ec266dc49f07fa11e266cc49b00fe083266bc2cb05a20062045c00d011533461518225095933367b58d8305de3dd22f9c4f30be5331e6ac8f0305de3c12661cef71e0e11d478746838c521a0a65fc509197b15e42934cbb872e2a7265cc0b5192d32de2308420996b311c1f14cad9f72157a655c61706b932a612585f90d3e1452653c5c50be917ce2f9856e994b0fec2064ca389da2ff422d851299430c6c23c4c9f88aa103264ec31b0761326e1c78c99869a0d7a64bc34b06fa0d7a64ac35f1927092c644c5f90c7932162d2858d09551a1634285a499072f4423d4c818b4a31fe2c684ae98fb14dc2d34c638a6e318a63cc48d0b511656158859498e708fc7f54c2d879e0eca03ac01d00a630b403a4c6f8b1a16925f4cbe90b1131b6606835c98d304346e84c678a621224252902098c712240e586a520d6097a630c173034d0c8e15882e7213a0c8a62fc2b108660b9a62ec1c11e19316e0fd808498b314042af4c51891630aa627c34d076510461fd8410989b08cc7e84c4b8b1a1a6a624cfdb0765303e12884d283a707a403881d3181d311e31285a88d4700ac35145958b021652622c04520fd31060b581eb181d30fe2b9852e85cb10b41724c3b84ce076a61cc47b186f09c40e282689867187435e864b0c0e128423c84bd0ab9182e801860a98630f2c03f8132985f116c22a89ca951709c45454c2b87f21032614c34b06ee0d7a613c6250d79032e2bc8552818b032c00680c4984b12842af4c2389e21692610c40b0c5219d216ec4f30b490b5616a801105b930662d2858d0965305e29284d90845303630b85a898170f3c1f14c09890a2a12603c34b0c6a0d725ffc48317fd301613a826298071234567447d89121a942dd847c98031694303847e8bff17fc8018a8c97ff128423e4bfb82ba0a925f7c3c517dd2fd62dd862a97e718d41e98bf18cae0f825f7c0f907792fb62018018876b0f3c1da4beb80c6019c53b834d0c922fa631b835e97cf12341964be3897a102a5efc403080200625eec4db07712f6611981f297ab02e408c4bd386f62a725e8c6070b492f3e138828c979b14fc25d851497971a9411f906b04c92f265fe8510978b08fc1324acf80ce01841964a8580ce01945424a9d97fa145254cc06300c2054408b4a87950e1922545c14905492a1e34b8514950b0fec23f4a77869a0eda539c5dd0ba129c600681988bb3055c2ec807094db00ec04140d1808a0dbc82a8fef01a127e6087807091e313dc0ce48bb879204ca457c02305de0b941b58052910f221c7a482f91e89221e17782f31e8d21ee017808290f3126c19e4877806a3f5a42bc0a5023603f2429c037018d213e188805c90670fc41a34129825208e4150c2a10aa51a6610286988fd7014c61680728ef30a5c11c46f3855a0b8a35ac15900e617662ce85d88b6b16d42cf46b18026031a357c23f04bd1ab600b819c8d57033c2de8584840f081c2a946a9852a154a353d06b0d491a8e1ad80be8d433fdc0cc469986720212348c48b0b4d1a3e167849720021082346c33701090ad629f860f05190ace15a82b309d51a2e2b88fdc8d0f16442ae467d8b5219de31283e08ce30d3415e835c8cdf14c4833466d811e417a333c0651855030601e80c0819b04dc0664665826e423a03ac06100e9197601e81988cb714c4812464d8a7a3fca31fc4f51fc1014e021805288fb14cc23e447f8a6611fa23dc53308f511e62998478876b14d41da43b18a6a0ec2207c4ef081d1046277841081df018c077407780c201da078c06301e103d603180f485cb0124172407180c201c2190c06706410b8e02482e285cf012417340d1808a0342067c045019d0c7e033831e80e70184039424d89e60932125c4f30495093e279824e86c713c41b1436189e20d821afc4f106bd092627982488647019c191451389da144a2aec5310ab9097e29b825e876f14d41db43b38a6a0eca132c53704c9098e29b826284c314dc130451789da145a1aec4f106b9157e298855e8ac714c42b1441389de104a205c4ef08151036277840c8c771a6434746318d3219b2317c6990c7d18a634c86648b4f1aa42d345838d22160a2dac6910b69189e350908a8aff1a842bf46118d42189a307c6110c1d181630886048bf318442fc45ed8c2217b22eac6110ba9170e30885c28c4b197432d461d8cba193230bc65d0c75185632e86308ba719742e946078d0e19da2f5c6870cdd1776343862e8baf1a1c31245c58d0e199a267c6b5099d16ee35a86708b5f181c30b45ad8cfa17722c0c6a30b0116ae35186148a7f1ac429f45a98d5e14fa2d3c6a70a7d1696356853e8b131aac29f44cf8d1a133a005c5890015161e2c3800a8b0b161400545838b06002a2c0c581001515fe2bf800a8adf13cc83d456d8a6a30922b0c5310ac115ae27a8ffc8a5b13d4296456789ea3f92211c4f70845155e29c856e8a8314e42b6426b8a7a09aa297c5390acd14ae29c856a8a4b) (q (ReplayFast.packedGroup 6 0x337284bd09706f226aa5bbc3d916ed430e305828ea18300440ce50bf89a2154a065c4f5019542f65e2900b0add42ee24f8b64a17305d4213465b8942196a85bc38b06ee2bc285ac2d3032e109a71ece311c7a156c71c4bd18a622f42859d003049542c627684f1134942be2518c58a15b132c132479f816e02e43cf50ab86ee2e12600c533180142a629890a789f6328a5e8cbff09062f42852c23518311fc60a787f0a1470d8c850cc89049d427e277908299d3114c674509986fe2d0a84bc38b06ee25fa064c0a5019142561c5838d06ee2bca849c38b06ee1fe2848d07f103e423e1c08812916f120c45b50838a661214841508d86be421e266824a979714dc5e548b7891622da841c3fb1801412e29884fb15392ee62458bb897fb2ff428b49678a6e14cc4b3502787160e344c34fb7871a0e3c3e64efd88863bf2000c21500011ad604786b4886b140421a41a38126068a068c14501a1327e2458c9e9f2b121484142fd9f2a0bf2670c4a119c103d60a080f499d312146744c33890630ca4fcc02513f1199e10d866699b70f147db4c57804a412a208c485082131462418cda959f110c62840cd808a033231fc5770c7d1d7e031806718ad1bf62b890268df715c42b4462d89920eda2c7c0f9077a13a4137432d80c601945e241f5823202e43b541178e2218b408b875f0df607d4240806700c20cb42ee86fc822f1bec0fa84810dce1d3408b8781159e29cc54c411783ea15442a4848100c6019c030858f07ee05241968a73022d1d7e2a8875f1f6f03e41dd4a858a6214d43bf475f8df613cc240806300ce1dec29a85a90c3a29dc3b5475380ce1dcc7d8877a8c5b1c4437d81f509022b3c2ee86fd0c5a13cc24085a50a621e3a3a5c4f30a6e169237ec4f30902169429b873e8da71374134462d84f615242a0458f8df607d4240876b0c5a1d4c1d0878d0da61dcc845858f1f6d18b60338061057a0cb431686371ff61dca37dc4810bd207d237ac4f317a117a629984f300ce01842d285dd065907d627985490902019c030806503ea126424b87610dea14cc5e88bff19b611fc3b2872b0996142c29585e91f8207ca2f4c27104661d14631908683eb07d4279854909020184032875f09361bec3c485330bd207cc119874b17a214cc031806700ca2ffc66d847f0f161cac26586a50a1641ac295826504f61cf22f4c5331f8107d624081f50dfa126c542876083eb12040328061032607d42f490030bda13cc12484c70a7d1bf624086fd150b2a141fd86750c52327a845c0b7192d327e0c78c9ea10f1cd413d87648e23421c38887070936422a388d08d0e1e12040338061065a18ac2dd871088fb14cc23e508da10e1264845c22f0ddd4226281855c8e232a1438850878e22422c33a86290902421c377849909361c3c38383fb08aa4224205508b89022a143878499210e1bba844c2c30e11421e240806100ca421c33d85ed03e5421e2a4848100ce019466d8bff0e5633cc38a5085802600340ce4c4b8966312c28b508385861042747c483091a122c59a4dcd891e2472634cdcd18d23a3a840ce511af941fe7288d2d1ca2036c69e4b0996122c2c24f8b0e9613128c2508b08a0f7117422d8b06880b0c4400242b389d60acc20280189f7713ec7dd855ca0ef09bc142504382f60772761cec3036a410a83ac37d07060e245ab50738922102a834c1af1a4d419e1e58132a0bf04740415057869a0d7282ac6350cae0f9a35ac0250d69311e245841287df311c1f343e987d20fba829c199084d1766087808f0bb1373608781091b993e06312860c9e5b3e047bb84751e5941360a2836f019d3c5e0da8f16a097043c04780728d6b043c35a5049864e01ca05fc025011e02fa70ac1b50376385270bc1b11c2d0a7614e8552886b128c21a4f8f8bf2093a1f7c3ef0aa53e367c68d7905f23d827c6c2f305d635da6c5c1b51e790bde17882f71b150bf68248f8d05fa3e3a824c2f905f63e6a7cac2ef05ea0bcc7ca50478926064c1278ca70825410e0d88ecea083364c1758d8ea05306bc6b650278a0e1492812c4c104953f4e1ff84229abf3f4c6af4d3788da11ac1ff84268cdb018c3364d0f8be2093a67fce7901b23a9a05fc10f017d0c7e158831e99fb17c412445b58b6a344467d810b1a1d16d62da8cff021a34da2dac10f021233f205fc0730b6a02fa2b5c5070ad540661a59018a0430b7c71a50018932154a7fec0b706c53fce1a5835c9fdf18247f2c235051d39661b48e58915f0ab44574ec39d8606ec77d4fe1835e06c46b74efd98a21a2665382488cef19dc3444ec59aba3bf47624fdd836a038c70b4f9f9a56035c68b4efd83763bf27cecd7d01b634b2791c0d31a59394672880d901be3802728ce0d01aa3942755c0d91d553c866bf8e7f01aa38e278acf9d1e423c542168f229f3b3f747ce842f1f3d3f7621884331f553f6e7ea900c9faf128c2ae4fd58cee1af235fc28b0c1e1afa7e9c1af1ae13f261e285529e9338bc68b81b91c453d1e0da81b11d993d161ff843c9c3706d479d4dfd816e30a22e5c055001e06920e9c3c50265016615682eb05c500160178058800705fc0d2400184ba07a400180ef000200140e940038b9617242f385a10cce000c03840f5875a03d20e9c21303a5374601f82da912b181c325486190c237443d080b71129) (ReplayFast.packedGroup 6 0x4416982cf0746016c279883d07ce196434b851122be465c1f74bc9967e2d5c1c28ae08cb715f466e450d9f7626cc7bc4011892e1434008865a90972c041bc8b7a907b39f46be8e3701aa1f7a34ecf091b1635f232dccdd092e1a7426e8565217209a2286c4970cb64374008850d0d3b0f2c24b833d20a601ec8c291a28cb7196c24b80108cb720f466e857d0796125c19e807b000a42e48d1919f002609a406382950532196c84a90908cb7125c1e5833d00f6468c2018421088242e48cf826f01d233742be826905320a541389053230a13e400980c7000a20f41d190810cb620d4323882a8cb7144434e884b0a66196c8ae8bc89097212c8918828907b125c0088cdd0afa0e8c1e58497067a01ec00290b92346467c009883d04d2031c8d08295053241fc41f483d8afa004c1228403018e09a42108271052a0a64220908114ae20fc32d883ca0a713942748359084e03dc7fa4011802e00442009052a38327541e789baa37f0dfc4d851bd8a0e463a8c0d18123770c6c4af46478ada0f3432351b992be255c8c98954a36f0ff424f847aa36b14d429989baa36713fc4aa51b1879a26c24d9d1af137e0f344d951af87a60f3c4d44c33863630ca7ddcfbb138a11644c151ad89da2ff27ddc9b51356270c4e38fbb138946ae24a8992a353467c13551a5a32e13cc8d28feaa34f0e6c1c083970ff146962669194a347467c00c80f7229546868d08389073a2bb28d0c7fb070a2092678ccf11721467e1228247003146767768d9903763d3a7f5c4f31fd5466e414831b100d46660b1812ca32f14d42998b9ca32b292c51f8a2114ce0f347e65193863646028c8c5350a6629225e6c69f1799303e2b88c0ea31f15d48c6c27b0a55462e2998a431432462635286451f79461e18d83b4a30b13dc29e8245080613aa678c4f3166233c449c5183863633828aec48322b946061e686471f6145fe1e9917d8a0612842ae517b8906123c497515f8906457a8bcd179090e12244885179928e125459d512b897e09c423d83b3038a44aa7bbc45f0a51243e241890e9bdb3ddc7b383271bd945de1e98ab699e3169418d85dd19e11afe35f855ea1130f64844517589420c6c7e3917108f2071413884c904da03a47de511f8842447c214510f8312092286ec49721b9337627b849722810ed629986a50c8a169430383cf076a337407484c9097e11fc33781c5221d30ce1a783d918660ec28b9c3d90ab945c62508479097a157a8b7c5f50b8a327a8b6c5310a6a2e7a8b5c0ad22d305240964c4b8466116462551358a6a44d28b3c449183144861bb9120a02f0ddc80b5165846612ba8b1c18307fe45862208424a2bf123c4a3515d891e25228adcb4d22b22d8a159c50b056540761e9901c921f1234247890ea2b30f3c7eb50838ae2420a859c48f091624fa654c4ff21fd12ee85984bb098e32a28abcfc50d2a132c67e515589821a228a9c4910b5143b61e790eca2a3400c675514f87b20f3c5bd514d80a2039a8a5c1dd04dd42ce27690b2979313b45e4510f84e209b2859d0ff0b1213048594673894a443c3398c58a17342e40ee51499f622d128a3cfb1168d45161a78b4499cf3ec44cc4b81a21e19cc89b44fd89fa13fc5c04cab99ce32ac3344fed9fda339a8a1c0b706bd42e620190b8a28314f47e7513f89e23f2a4dcc6450b7626e289ec04105b144ee24485a8a27303a40e2826ea26f1294280855ca26b0d34636513387b22dd2898d00309820922897c0b719c944b61e68b7ea25703a41365129832643da4e0c55b1fa11f3e05a87ce9373443c4dc90c51381449e1e9855c97db10a421182d317d94496653824ea2471894890c3d307c1447e2738ff4a23b183c439511b8306108a88cc4f1146e294c1a5848917d1445e1bd839115d931b62788c6ca22b13c488a85a88f2f02dc3cb51158c2e422a889cc932115233e46788d4a223271c25289c0a107141c297432f8586121c27885a90b12420c30a8629065e07ac7ca458f878a163a7c7cf8f0a7d2436242890ca21f0ff42528478918b122424388c4966b2cd42498491121d2cd649f84951669243624484871219443605c8ce4a21700e404151098702223a86dc1510569339667290daa20f0ddc5915055a0aa0d8a882c1830491440e0c78c2aa20317dc2fc86170a7e13141b050878172421c1b050ff89e62a7280bc3d3202d43f66068362a1f70f4c65a50f986f6228287bc53307f6121487acfed081943ce05c8beaa1e305440a68838a1df053c1f747f18fe222027ddc4a107b23eea876c3d316dd3e067c0828e8c8f191c5f850eb81d22f1286bc48b21ad43a600a8011018d439e22e84aaa1cb13d42bb8552a1c715cc679500b8aea14ba639d00b0d5d300629b84f318e518b630b8668897318b425b84b908fe22541db462d8d4a3004322862c830306040ba8422a19b266c86689a2950f13ec1c68a87218943861c6839115fd437e22c8510a1bb0b3c65b50db8a2a1a542f8863521194366266835e992b0dd464a50cda19a269a86bc45117f940962d385890d2a400c8128512a1ab117c865c3ff2195434e1ec8b78a1a330341b0463b81d209c431d823d04d5433e2918d3c9faf14047eb50cd99c2267221bcacf095a06bc21b50cb8a1210e2864c4a316c5431e801824e8f5302e405b87a8a1270e3c84950c5869a)))) (q (q (ReplayFast.packedGroup 6 0x262e07c8f4f01d213cc4c5890b0b5218744e08aad13d52b5e1a68fbd07660f645904abb96663fdc5c94aad948613cc1a6918a93d72d2458a8fbd069e2cfa4e0c4f31e9e242c226c5a90c3a2d545c78baf069a11324c5c0f91e9e13cc38f898b1382120c2d3853f0b521a042f6861d13d6128427980f91e9e120c2d3868113e62a1c47249eb81f2196c24b80e9159624ec5c982331b1629dc4f5849f08ea2eac7d6845f22352a1e11989ea938303e47a780e909e62e3c49b8baf158e0d34119848f0b4e16a4340861d076627044f5c48f095d262e07c8f4f09e6245c5aa8aad16b220f446ec233094232020d0c6810cfe06847dc855d0ac612f461c478389421a1a38fccdb00211a5e14190068b8f14c42998bc28b0702b409644bb89760e0451244bb921e03ba1e8c37b146d03be07c83c5097602b4678800f229613a41de4011802203bc85888c507a226f44cd91b50e3a26a21e8c0ef07a226940088995138a42c41a689d323623f321e8c01101de42c41e891b512be160c4a8838d2371160e462898b063616a430e8ce687a3267446291b50e3a26aa15dc9c3131e23148da829f8b521a9430e8fb90b7645d214ac0b7193503be00882951496465c8bc84f30b5218541e880ef053e2954510831b06560d6c8d2429fa1562eb2077c3d1069a13cc8cb91790b52185c89a835f015a02c405d8a6701de13cc1a6919481df0ae41a684f322f2465c2c490030b521874083825916621e143c18939053e0aec7e680e902823fd4077823d0492160c2e343d1a32e13cc8bc85a90c3a2d5c5b38b1b0636452214ac011052a243c1e88a27071a292429990ff0aff13fc51a45178a9210a227ec8fb0ce22aea1e8cf4f169213cc38e8b6c858b0e54897429580220a5416289eb071a0d3429a84f305d2243c2d48589226a185c30e90030d2e0ae41af80ad016202ec2bf84fd01d214447fa823d0a2e0f4412444fd871a0d347de85150a2e3ed48b184fc8c270ffc212457f85720e3420388dd0afe03a42888fb507a2145a2bfc71f0e420e3453b82af058e184c2bf81871f6927ae48584f30a6a242651b871d89fe2f4a338cc67094a0ff461c444da1a60eca162c9091452284c517831b09e614d42d4861d1f622892147c153051d0a561628011052a19c44ab88c512a2253c1a691bb08991c6e1a682bd089a415c18d863523822fc2338c953058b004416244fb8716113615e835d06560e5e2ee8638858b041c27d83970ce20b1452591791442196489a82bd141d0f460c19160858b1134162890f071a13cc8c88a050b520af430b835d097e43fa162c44d121e0d3429a838d09e609645a691350b5214fc34a82c5057a0aec30b861d0bf21c7438d8a0d11b60d7c7de8fcd01620f4407785c71f6a160e0c38582889b285c4878535071a13cc2d285a70b1a1a5446e89ff089a287428584591f66463c4f546719e9e242c5808f4f121646843384397945213ec51889090da62a1c1cb8a00950f13cc2d386951402237c2268a2d0a16463c62589ec89f713ec56b8dcd150e45e452584f30b5218745108ad90716410a56ccb1120a62c32543c90f071a37342798a8720962932543c4f30b5218941c6913515b20af45088a8714192b6651183cf07c12b5e27d890b14aa13cc6e686a50b763ee42d4861d185a19c41c890e115b245d457b467189e616a430b8a19140e19c452144fb9b9a13cc514890915ae2d4456f8b4f09f632ea56bc90909e62b5c5b38b1b230e2daa56bc4f315ae28bc8c38a3295af13cc56b8b1c9213242424a84871239242658c848912113f2e7e58c4ea0a70c6c8624ff58a223fd48a58427001e154467848c5918a46ac4685043857a44d2813c98b13362e464d1831b21990a7e598829f17223ef45d64cf1810a04c2580cb3116022eb415e8cf09fef0d347de4fbb801e005c16b4b4d8c6a169c29a84c50a662d341ae4f4f8a6a14cc5c74e438a223fd42114ad7a0960e5c56b8adf230e2b92543c31b150d3736299916c985b2c0c5c98dcd072244d25e6cbcd0bf2092426384c115392cbe1a68c2c92172cbc243848912152cbe5978495126d373659982bd1605362e201840123452d3659482bd15f1261e28884970842108c1668ff7234520f62418dcc8da714d42998b4c8cb70f2c24b807b05a60cf22bec4a121cd15968ad8b688a23139c201914a8a1b09ac12291a28747031c8cc42b3845a0a2a14fcb91069a2d5a14ac295130e46fc4e24295852a409c1cb897c852b260c1c8899c8023336c66e849709ee14f400882cd059e0b4c14a829f1c86467c8d183a300260604159846a8747467c8d182690aca410a14fc295002233742ba833702c6419a14ac0110da6125c32d857d00220b3c32c83a305a60b3466e829f0a22143414a8bc88afb0044167865907460b4c1668cdd0796125c27b853d083a20f42be8fbb13663bb47bc8295053a362c425cf4f035e3c6a41ec011053e1b4e16986d3107a452c07b80c6907b091c06346d385a61ac214fc65b00220b4c1668cdd092e0a7c288883d05321b4c829483d90960042288c18123450a7e1e5865b00223374288829f107914460088441059e0b4c16686591096052482984f90a21414e8d1904380260d648c24d8ba0862f268cf826890970f2c41ec3370265196632c9095234e207c83a8b448cb32f2488b884a8a23) (q (ReplayFast.packedGroup 6 0x20f42508233079e467c0d084ae85a7143414f89430572373411884f105a626ec4df88cb12de45ec46e42d3869a1ac41c5835d0c66191438d8b2f01d20b4a38dd15d22691ac62788231118626244c282d309120f3c0748fca853f0a7c1188950853f08c414f457d86f20e4c412451186fe0e6440943b587162fcc7fd429f864a373446283b5138e270c4ce89b509e20a7a1dac325118a37342888b91064a231429083b5130914464df899b130213c41c585a9224626a2286c2310af23374462850d138e260c4c7899d136a0af484b89c320ae18e431986071f7219148ba450d92a223142868511172214861c5871a8a2326248c189848a1b26fc4cd8981057a0e2c4d491af20263fea27dc3a51fbd0ed618d84f1069a0ed427d89888463336c118426d801e1ac2118c71f04da46f411843a3857a0e2c809905684631c7c136857919ba14341188511121e28bc6e684f30b1218dc2d386570d4a3ee42bc85210746149428489068a432e7c8908b728a233734288823109e6121c3528fb90c8a16ec2908a27063645d48a345218a420c6c7d890c51481148651a917f1499144638f826d0a1a08c48de857919ba287c2bc8cdd0afa14840748a13121e13cc6e686a51f72288c2508511163e2c9c338c3d31fad144628884f30d4a3ee41e7893509f215722becdcd09e615e466e890f0b1218dc352864507fe14242928a1706ea284c1a6835f0afa02dc0748935102115f61a6835f165e02dc40845219b9a243c50b84f30b5218742d386b70afa288a286c71f04da15e4485426d8e3e09b42b88cdd089a10ee128856a87470dd4517834d06be02dc41483cd07c109b666d83a304621c7c286826d07fe142421d8521149a0ffc284852109e6373448785a90c3a288c18d8fb11481159615e8c6c8a433734279890f0b4e1a0429084a10aca23ec11784ae8acb4594471452189e6243c2d4861d0aca0ed4074831b126a284a136c50d1b9a08c42798521121e169c340826d0ce2243c53284f30d4a16ec47b8a2284db13cc6e6890f0d4a16ec2d386b7120a291c28084a507fa157c23d8271038a09b4074893a9243335c2104905876a0f3c18d9137143919c65cd89311582127c8b2457d876a0f3c597831b226e2c5a290c50d074608c424b865b120a0b4c07484831b9a13cc4a182b90a4215f457e8b9b12622b0411991668afb373432d82d301d2120c4a182b90a420b34513919f1b9a13cc35285bb0b5218742d386810afa19c4523452189e6169c2d486810d6e18744a48521226a0e2c508452196ca2ad4490852115d125261e78b2f226e28b24a1c65b092e240a49dc4f30b5218742d386b70aca291c51a83d3226d15961da8b2f0636284a286cdcd074608c438f85650876243c53484f30b52187428483ff145e14340748a49126b13cc2c486370a7e17e41a683cf126a15242a8852506ea0d7c8b58cb4926b390c211823d220910ee38f850907fe125c32d842308420b348d18173087515966e684f30aca243c2d386b7120f27ac5344565892e196c16980e9120e24142b24907928620f2482c2cf1207362c21045659b9a169c2d486810d6e18742b28903165e2c3c5df84491291240e5cc8abd15f224bc290c4491f6514365178b2f14910e8e38f83a3121e1484299845f08ca110427985a70d02240c4828fb30a19240e29984f3121e169c34084a1095523de18d8c508747336c1d144fd850609aa1d1c71f08ca125c32d82310882117c29083a301d213f427382450332109c166919e8747196c24b85110d42109c166919f07960e8c8a544fd890614cc27988f70b4e16a4340861d09fa15f4286c9070a1a25122becb2f0afa240a27ec53309e6169c34084fd1f6624165508ad10a1b127c87344fd8a661a942dd85a90c3a169c3408b2f09fa128428648f78a6613cc2d38681120a23dc49084a1046a12b2482c5330b4e1a044828b65156a127c28649058a661a942dd85a70d0219c4250850d155d148638f84650a420d1a1d1c0130745148666d82310e3e117c66e8521126a125c232844109e6373432d898b01d214443508427057224ec31a85a722f6123c82b838b120924ee47586b70d0224ec4f5ca4922b229824e0c013002e0d624c5c4f31316250e8ae917b165e0f3c30e86bd091e3f5c4a1498b9b9a169c2d486810c3a262c4a4c93b1291262e5978b9915f2128c873493b9f662b5249ac23b156224745b48b630466128c7a142318e3e08c449a86fd06ea294c299893a930f0b44212493b9452239488c80b70fbd24de05b9112926b15c4485ccdd089b11941a3423194ae1c7c118857919ba294c298890b09e6169c2d486a50d6e18742dd844d22ea336c521444d8e3e08c42bc8cdd143108c652b844d121613cc2988a530b4e16a435286b70c3a16ec66d890b143245d452142278462089c1b6450d845a12b2226c44d09e61c7c49b85330906169c340850d159624ec16982330882117c256849f1755143622682d30cb61c7c22684f3126e14cc24b84830b4e1a0435b851108be1a842508427059a14341388c59158a2a1c49a4937926e2ebc563823305a614c4247844108be169c5d38681094612b2169c497223e0b4c4c3444d8e3e03a407c8f4f131615e466e890b089a270407484f30b52187455d8a4309e616a430e8ad6938313cc2d4861d13d511367a784f30899) (ReplayFast.packedGroup 6 0x28ac197893f0a6613b41c08924865f03ac00880ef14560e34197438192061c72197ca5b0a6612244ad8ca9147103ae077801101d6297213dc49309de169c35290f70d0216ec25681e708f5064e13d85750a8103be07780eb03260e0419743a3a26216221c0ca530a6612142778908865f13bc0758bad1272271422a912883272d545ab8917133a2cfc25d84fe81df0044481838109de0cbc1c680ef07462f340c988d521ad0e8e1c0832f01de0e3427780eb002246d46178bfc81df0e341d188c501dd0e8e1c686d312bd0cbe1c084ef01d623748cb832f0b12400c31483a306ee2e14495819308220d6c12743a381d613bc8cb85a90c2e292c1a6835f015a465c51f83a3232a0f3407483cb22d232d2197d19709de234c4d889bd1f6e274c29083cd065e185c30e8cb5189e2654614814901d20f2c2c148dd81d6299c075896109de14cc2c4862911ba064c47648dd81d60e047ca88c514411b4e8d9853311b912ee249848512390e060758a3109760e0227fc19307f6114427f8fc487031b4c2778907070226645a1891308a244a2483c4ef21ad12ee0758a3112a612ec462c0f9118923762778a9c919b44e47de43a394ce23b451f88cd149503ae1d180eb0022293a414ccad0cfd0e8e07583a314a515861388560865f14cc197466b8cd6183c118828a874703ac47280eb074628da3c1d16f04910e8e0758cdb074612148de8a571486140c1ec8783032624ba3c1c0eb19b60e8c8de8a571486062c24289ab126a0f6449745618a060d3c1ec8c4920190e8e07583a319b627cc47282331486295c2508561211228da2b0c48518fe1aea1d1c0eb11ca03ac1d1844108750e8e242853309de44a41d140eb81d615e484184f50022158466d8a5f12b613cc3c18b9516fa242c4834783802203ac2b08cdb2106297c4ad89431b9a13d42bc882909e643b43c1482989024504486456181d600444b589710ac215e427a88dd1052242e2409141166920a646e853109de162431b8a49120e2d0c14a8828920f14c42d386b7124609c435286450ada03a480348dd89de14c424285a70d6e23744858a348ac303e45f784e904d609c407584f50af20f1467a848112e214c427785a70d6e158451e80f909de14c427a8579078a33d424086a50b7609bc0e2890692e325ac841801119b6373448184ef0b12293431b8a33052a1fa24b5d083002225ac66d89b3126a14c427789030b4e1adc2ae896d8942257a4b5d08312c52526074812c9277115466f492f894211542ae90651949248e2b08a3c865f0c6c197490b87a625aa075c011120603aa46ec4ef0b4e1a9435b86450b760f3c1fd84a10ac644ac2ae4697871e02dc2c48feb0c6e43621d9c0d51ce503ae075801119b6420c6e6869701d20ecc46e801121da420c6e6890b16fa25244d6490b8a0615b430e86bd0b52157427984a11391237600890ed210637345ca8b6f136e128428184f30d0d0ece5bf8b970ada18742d484f3139903ae34b80e92106336c6e689711216420c6e683b301d623744b688e091bb03ac2778923127624ba1d9c4ef2106373446e83cf0b4e1a9435b86450ada2cbc1d984bf0aba12845a148dda10613bc6e685a70d6e23744b5ca350a0615742508a4891bb13bc6e683d311ba2dca485c4ef121625ac35286450ada2cbc554496b8b2225aa4b8c69701d2420c66d84ef1b9a1a943228a4d0ada29024b6c5030ada187435e855d094223aa4b5cab722fa2af24a4c4f321da1e0c4a1c503147124ee281878281d70f3c07549358a062552498c3cf07a6208a485c3cf22ed1a5e841869688f70fec23d490787f62416250847a9207120c85948f78a663fb246ac5350a6624ba344c689194915662ac84b291a31f748458a34919b15b430e8520918b0f2c1dd48c394ee225644a847886570c6c19548538a0e303a41ec4ef225120464868b348ff713bc87b47cb8c5a104a38fc2c3195512c611784b08e3702dc64946b1825a214c097465b816e428a288c51115ba0e0c3fb457d8afa2bb41be87fa8023336c008456988ca1bf2290c5332275004600890830e3d0e8e2b889710466169c304828b04e215a215dc50b0a5508c613886fa8343034c1f1401184620aec4e181a100220aec11889bb0462264c4d187cb135e0e3c8c042bb857608c44ab42bb834200441d18231133a271c27882ba874706841d18011859e196c24b801108ca240a1d1c3a30462269c11884f1069a265c4d98fcc8a1b447429f43a38462409c278834d079e3f344a841a18342004214fc22f0959068611881a10882117c14f857919ba243c81383a3131e270c4da89c7063644444dc867f09550e8e28691c1132626141d189ba8a1b243c4ab850d131214844cb450d89420f3c2868521132218ce2808ffe8a1b460c4bd429f8342117c2208dcd04620d1c66e851f053e270c4b8899d119a120c88884f105a708cc342429f8476373414f89a712da20f446389a3094208cc6608c18853f08ec169829f130225bc4dd88cb071612841198f5085a7275446a898912f227441c58233093e3d4214fc23b079e0a7c468898512ea273c1c5823309463d4214fcdcd09420a7c1c58fa6853f13c4461896b091231bc7d941a19b9a08c428681a1138e270c4b8899d119a120c27888dc8343143414f865b12860b3411882d3118e268c4d3899b12da))) (q (ReplayFast.packedGroup 6 0x1e8c44b80b710c5248e4918a231a0e06dc6814a23837207046ec49239bce2c5c68548679002248a3e7ca230fa51ea63d487cf10cd2e664278b32972b06cc0dc8d5496fb09d44f04b6d9e922db469181b51c552db65be81b71a292cce5998b9916da2e545998b9916da352a5cccb33037a06fc0d98d56972b06dc6a34b9382a63e041f1419f85b2005c0cf4b4984ea2d221b9c48706e52e4605c8fea821731a40854b8f8792075a44ac31b090e22541d84b7d837207047114b7589363f3a5b9c4dd09ce10e25b7c48f18992db60dc81c1037e3afa5b1cb6316da34040f38d0696db07a40f58d4a96c734146a481ed1ac52c0624b8bec88af125c210443f87fe10fa197c457065d075e29c81d681f703ec0ec8bc881f7006407d91a88487114c58040af848602bc1254b5796ae26925acc7bf0fb202e43ca4b57858626525a9ccfd0996103a4e5c9cb0316234a356c0410d5a0b62499c18f031224ca5a8c4cb0491190e30c864286d70dac56d4a6d862e23de19b8a6c906f121447b4813913602dc43247c38f861e6c05c8812904b209441b884084cb08fc0e58264969b127c2554b498a6e3f4221fc513087d0cbe0c7832e968714d42c44b358932108a599cb331abe354a599cb33036a06c47694b339d8e06ec77f4b2f80862cba120c24104952cbe02280491a61084e021809504260db2479c551025d230601c80848d7723cc0c788c08c67125c21445918886128c319455f8a66120c2af860708f245c425b85908abf1aec2d284b50abd2c9e5938edf1e8206bc7864b27964e06f40d98ef8964f3b340db8ec0821b2c9c08681091b9d2c9e6e4810f1d19042e6dc8e0b02163842590ce090216383a58cc45b16312c7e0c4818b13952c7658e895b0312239a58ec18f031622fa58cc45508962ed258bc1b51bb900860108052962b3e7407280d91cf92b5658a80e515a92c566a880db1a4d2c4604f80ce81e3027c0784aaf826e036455746279c960dbc722421f843e189a459c01d00a50666019819d03321264210488391661e8c0a98882856f0adc1344b0f8626001419e83468a2705ec0d244bd8062031a197c513097a0cba289d1570a25067e020819e8b87170c31e4af9894630ac57c8663161b09c43408cd096030afc255868320e52be68579065159d06460c8856e872f0ddc7d783971fe52bce219842f1ee52ba6157802d0b092b7e09080fe82ff05fc0d44adb85620b8a56cc09d026a03c23f5c2f9064e1faa0d1c3df0276068a56bc2990aa517ee2fd86088c4718d43114ad581b23982565ca8d191230a2563c2710a552b06139828a8d3f136c5f745158a2a1a7c3078fe4957739fc7558d7e956b3d7c2198f568bf717ec1304ab181da15b2130c23f04c12abe049815720de014a556c0d501a63512267c537047e133a318cd59086635e221bc3f909161adc35c86bb0cc618c42c6843694c3034c53048dd80fe2372550c49b216927e604789f89433126450c4a9d83623f72530c13713251c6e8618a8c8d3713c487e45d7a11608fc38d40c3807e3fe406144599ff22432180c7e50ae60d0c297908319e6283451e84f914ce29841c3845905be437c34d85d700a20c02543c0b91519045608a9005151929c6241848d1675261671b8d7d01aa39f2055c2fd1b1a26146cd409189b61374055400181220002529d03f004d22ee0ae88ba944709d43e84a198806065421141818302078a4f5c133025e029413c49d5803203dc8d449d39dde366c0d88f1c939f0f4c33e49c987362c520f8c1cb03e1270e7288d3d1e4634624dcc23f137126fe0e286ae937726ec7938de503d63b424ddc9bb03ce07b46f049bb9baa07a476548d784ea235a4dcc27504c126be44c85529347004c538499d9e3236540da8f4c9133226409749979322384468f80d91c05264e04d80ce9323263c69980df1ca9263e06980d51a8524c649888d293173ca46b282ef1e550ade27484e7056d262627990b0930b0bb46c849839eb226067bc855b1ef925ee1ab88d49217242c4fd4979892a07da4bac1892179244e4898d4d1e8e3b024b8c23f18c525ae0c4856e92872acc13a8a7e926325a40e589d28d1b00ec34649139262244a49fcfa91f16156c7d249359a6a0dbc6c945fd84ea40342fe8262926306ec0d78d58924736047a081b51e1924762798bca922f09d44ee425f84ea097a412c931105e0f644124511a126144241bc837079a20b2489cef91e8e35aa486c03f018d242e13a89e681530f2487240a7814e02a4275490984a2149a483c0b7202d20064008ef9037235aa46ec3cb10f123561e283b8918b08fc4f048039a1e1a02400c1b703823562342c2350d091b4e40086d307260de44164801968e20841c38ae88da72bd41be880287ef05741fb46418da619041c9837d15e50e461c8839d10251ef61bc83930f851c7625087bc8da72d1440f838715cd1906400837910550ade15b919e8c530d341a58ab6895b0b0c256458381f21ac22a0c54114d515760288d5084f7140c13d855c8a83140c51f45218a1215dc1d084ff88c6149225dc50307b20d3c624855c895b0b0456d447b8742214a208c34100210e061a6914486e714cc8c4432fa2aa103213dc64106e503be11781c281d7128422a827a802303bc008832f126603ac5a98ba3091214cc276871d16e90cbe07580ef0022) (q (ReplayFast.packedGroup 6 0x2fa2671c25519b5337e7b78f0908663df266dc57b20c132862438ca099a33bb46cc81b11e3531de0da8e6c97b706bc5ed4c7198e206d463b4cc19c46385c68b43b3876638b265dd0691a512d8e0d88e6483d32d8c4dd80dd03d132d61b78e6a96a3198c2f88b51193d32b629a8bec995701fc24d82109953126405442bb8ae60aea653d037162126d628484d293673a241b78f9a859f0b3c22b498f931e092c26384cd21a1145e232851708ca149426c8424935726cc4d589b4994b334c2d5c45520f5157e03080671b950f46250855e858f16e42d582c687370e6c1e84c9b8092416a555c34f15550d5e1ab83550031324e03280671e69322601c819c990314c429b8a9e98eb124448e4935926a367a634c4f301723e3a4e3c367162126ae4e383d913552e968998ba495eb0f3c1e68af495e73e5c79884751f2120a67c18af31e190e261c488290fce0dec3ed482986fa0e5451f43898fb228941c48a3082b701040ad48179052205a633c31f213a2b6a17fc3791ff6188c17f4b0f891624824d3c48d0d490a36074828c924311545f6483789de20da44ec4ed204921368118b0e907f11847e9481f8c122b1c80a45fb9db63cf40d78f08851b17ec14640db81b634323d4c7a9109a227405989a69027122c5f647cd943224823e2c83f102a02e43e247a78f4e204c05a80b313491e9e40f87a701721f3262fce811cbe102473c4c5d9c262ab472b4689847e063c34449c9872a272262cc48b1015313e2819126920b120c48241f1891207c22c8c48b0b21084e0328212989b0f041dc4001827e0002625c1b518b931262bd8bc082f70f1c0bd48b3811a22ca56cc36500b104260848ad895fb0c4467644b98a6a12e2344c4850d111c7e242871e925f121449740eb8a6203aa4c7c4f12201190606b898e870b0e143204af795d62bf41e98af6962304f45884c3987f22ebc221862d156530be1e98fda985730ac0084c2d846a2e4a615c49b2281305626d918e981f128c6424bfd88c632fa5fdc48d09552f0e0a9838f07c51566246855883af0f1c0eb4949815a25224fbc4f113ed2f061e483f6977b08d42ac4b3f893633d2570c48f0b112b7627b9000881b02e41b1424d881a329c12648298942128c5de48179782127c5e147f99d5e3a0c06c8d8283ef01bc7e081f68bcb13bc2788ae28afb20a42554391894617921c2c57d070a0e422bec57d07120e5456e457d8fee0dec3fc45118a2215f45708817070e2cfa0f6c06518e907a60f681e91b85093611f824c959f44945674bf9831e449464f4bf79cce03646ac4be989e22fa25f8c4ed18292fb60c78bd389e6169429f85c50bf22d44206469789e61a5a5e6c0b71231162e024858a977f12846714baf86ee0c8a5cac5312229268609b81588f930b3c31947a3807e43a416c41ed80d207a472d81ed1cdd190e3d18643016a02e43e44643903602cc4d0439f87be0d941718643073d09f613e852a971b04bc01b812c96f700f401c813087eb072c1fa4083806e020a48bc91713dd05ee26884d702f5103e0c7840f049d162e2c58bae965312442428b2896e313cc7e84adf95be3c9477a81b11b412b7e5ca8d61037e3b22559c2c320e5261e1ff8461130d1c6e0a680b30e35103e653840e84bb3d74797825d1d352a4e245832e8acb12342b249f7816a2fa241fc83f112202cc4cd483f816a02dc42f439ba0ea20fc1ca839b167d26162a482a2907f41d45bd9075071e2d12415cb7107a62e321e8c3d1107e207c1bb882a901f26144078e0101c634b2407c0dd01ae34621e8c80f07a2205a407c38d211d1a0e4028809071a203a333c57b17f51796245844307f212ac341840a83df07bc0b8824887eb120c8db412b8932109a07bc0f704de07fc095432386960b0c1ae4091823e024214ec0c51385086e0528ade81a3152c09940998132034404c89f70bca33ea04cc0991b5d05ee24d8cee813336d404c823902f636ac4fb8cfb177e369c0498043179a36fc6dd8db70276019c82e90590646317a0bdc2370aa203f6289902b041d02666da823713ee33ec021809903ca0a7411c81fd040636b46d4806502d606c46d58db107ea0a446d381331b66024c09c821b152606ac0d285e702f6199c07e429d84722fe45fb829d1b612a26203846881fb03f46d242e585ea0b922f2d02b151103465598daa813336fc6da85e51b5610cc6da8da3013236ec0688db6979b08846df40e5812603940294bcb83f208da4fbc5cb1b562f244fb8dbc86470dbc6d1417b82fa05ec0b9820904d21de40bd8173041e15440be826f1b5a10ac009813301fe0eac6dd8db71b7e368c23a836f06452f26189805c977f0a6c6d84ab3836e06bc0da8dbd1b52414467d4a89837636a24fbc1b303aa36a22ffc5ff04c1242e100868c85670acc305910e91df14cc54448d993ee09d44f148d791b2235c47747cf8f9e1fa2463c90b14d507ae06e80e301ca37ea0f4c1e903d6079c6e241e99b8207a472e48519566221405c8976909b1ea441047938f26231c42880b71099231e05980b5118d1e4e3d8879301721eaa544c5350a6e2a225daccff1aed2ebe15682e4973f13dc0ad43a7874e333a58bc04105b501d6046807495df0dec5774a23879a293244bc00705c5218e4318edf1e1a06c46c0486390c606e40d98d4c90c73b040df8d588f47) (ReplayFast.packedGroup 6 0x14c487d8a8b0cdd1eae0c5818f0f55301e2a482a897e3140c1ec868686c7122c1b149cf8a62273a549cc07189d29a62988c0e939313bc4e449eb8ff6257a4a4c07f079630c44a4812e939316248a88c12929302944864683921a0cf2287c4d7217d005e00b90c0890b143c4e4868288a32a344a48260840f081c4f5432f88a229a45498485065d2a4e53484850a662fc2534ca9312bd0c061808a688d2313bc3484db581722d021b0c2c306c1352e29885888ffb202c40c82bd0ff91fd640287f495df02dc5774cfb870633ea33ec48d0cf92d362468b4c95f3122c57c458b85da162a186c30d1a9535261438d48985f140c61747c5820e1f126d9c133014a04122c1c3c50b0536c66a682ef1db129f629b853314f9133e1a584ce884713dc21184df0aa52fc68d98bf09b5f1234259461388c2184a6d6cedb1afa06ec79e4dab861e31226d4c3832039369e02a8862927b122c49e4d9b845e3b426c6cec32052356a6a9c2351aa536265478a7f06ee2a0a5d4c44b17510b2601c82c8965712345954d879662441c58d4d53845e240254ac4551529223e6a9888f069e224238fc34b06ee1c7a6a9c34d0696227a45acea11cc603646a948a5916a226c1bb88a486c7114c1b142d3891e0b4a5dcc48317712df68048cb89643120c24f8ae8895b0af440542bf857e12b2086c31b097102660868b21013127ce52b8b7d13e527de1be89f6955b0cd424e42f785ee2ab46914d859b12361c6c282f51f09361e17d82ed1b0d1fd63fb87f50ff93596247848b0f6d344e69e8d131d4d2da63ed87d90fc61f5c3f08c390fbd2d565aa84a121912d7e29d8fc8922f245c5204b55a1762da2343c5310d0d20ae4158b54966f12845b542bf857e2cdc5af4d15946627b413a89da966f0af41608b36857f0afc1608b1a98b3123462c4d058a763412689c2ef1d51304e27790f48fe735243f94b9798262e5a67fc49f1b1931766c08ead01b23a025cdcc5d1056110c8768d64905720ac5cd83cd170531765aa844319fd2d564158baa961340d461f4aab9c922aac6cd497996122b7a17ec06f12f10bde62e80df01b2381a055c0ab05fa0bdc5aa45b585f216d216ccd13035e345200ac01505b1363e7598d8f01b23a123fccb090ff12ab65568d349b4b06e40d28f1a9b2f227423649b58af226d26b4cf0901ba399a205cf8d0815359e6b3842f08623dd26b3cf05085a3c3a581cebb1b3603647444af79d8a3f846a881b51da10ece57b81b507652bde71380d51cd52bd61f68160833f10740cf4219843208846b44887910e06d478882ef1e252bb65768af715ea2c0a5bccd971ace11d46d04b5585fa410257fcfa11f3211d4799457d894215f2205c40b1ec90c0e028830295e3117c65f46778cee12ca572c3d30b21188e3118af115ca0ddc57f46238c4642dc1bc8b788c4742645aa440b9afa0bbc7b7436389e216942e282c10816132463642a5850a0a9217fc2bd05fd0c0e15e80b50606188c1b14d439a8a433c6a14da3857a0b7c17f4d9f8a760f1456e4d3789920d82561c48d17f60f9c1f084b3042e04ec81e4aa9800a3562314c62915511f9624185a68f83125c69b863287131f0428783888f831f043f2895f058a28ba3e0c45b09061f0247cc22f11f125ee187846c8b0725ec2c1488181aa38ea02dc1a9001e016a42dc1b51e6d1f0629991ac8f2f1f043cb885a8fe3220487887f1158512460468490899f13cc2674ae387962b8a580c2cd160122662a28898859b1004166455f80c6157a641c12701892ba62998c828123049c04847eb8aee242221bc455086d124601487ea81ef091c07b42438922090a449c06715d117ce29b85f2910322043d0815311610e36449838d221101f603e803f067936267c48d8905de3e1a402c2c1057e2012555c0d51d112aa65558aa89b2b05741e488bb014a04ba2d7c54904150b2610080848017002c2d782c89b1b12845db4d8ba1da33fa0f6c47503d9236646c8a6496ef02dc3f4482b90560f3c5bb4c9d869a32726a3cd47041535968968b969ac713dc24b81d688af057400842cd859a115a6b0c039007a04ca6afc3c919dd355e24c8cee9673120c2468b388f9b12643e64d4ba0563d12449d0f911253526441814d02a220ea6a3d10b0419345e23b804d085134361e68baa9a0f02e45f44d058782154a67fcba51715301e60386b699fb0ae47f941f7892a07da305c56f0c161e9267dc3d32026325a359c5310d652bb657b83cf07b22bb2678c07f079604ba61fc57b20f91c6e11a871a95ab2b5461f8e9f01ba393a61fcad51a7530561fc8bf897c704140984bdd879a403a583c23904151e5e3e0879693ef0d2c4fb4813982a0ee21bdc37b10252c160a88fe495df428484547c1817202d43e0437ba1060dea3fac2c30fe92bae0a88ae7891a0fba571cb3f08212ace5ee8c3e8c4f189c703497f89363fc2145c28b038a089466c489d8936032a409cae312fa122c2c789208bcb163c409437b8b560dec507420f893601fc107437b8bca2acc2c7889d21ae0dec4bf489d891616942e2889d17c62fc244ec48b113a0d6c86b4ab3960a16ac2c78483160e46b45778b068fff122c48e462d875a2baa2c7c53312be14cc57284c715e224dc3ff44ad95ce12b45834323956618b419143578b1e2fbc0ec835695f3110c57c4ce78696))))) (q (q (q (ReplayFast.packedGroup 6 0xba400581070922376c09281211d463a4c65380e4819f04fc174800b060a0c247848d591e0a399c1b48f0700262b6c6ed861f11ee16f403dc12100f5001e30c85b705c6001c067413f874a144478440c981923a4a04ed19b104501ee5888e9280e70bcc1b4801386d622ca005c07b1ab235a43478ea307e205843478ea307e2002c6ed807b1ab200740468c91020e02740b18347064a0f2c7828f071e1e01cc158859f0b36416430882e506423c3466185630026365a04ec3051e063c14156830f1e1a0ba43478ea300f635646258ef9013a3a4c08d87f2813b3c140058ddb00f6356404680610d1e3a8c3bc8f01027e3c3c6b38223193501ee427809d0e59002e3478ea311120494712800b00f6051c6ac8fe7013b3c2406b8e668017205c1a3868f1d4622240928e25001635640718f09061e02741648862813b1a3c7518889024a38940058d5901c63c24187886680171a3c7518889023a3a4c03181251c4a0274002802f20460ba418883131e063c247868f0506b60124156800b1df212a478748178d1e3a8c44481251c4a0fc478480e3102d22263478ea3206235640b083f11ad1205e8188d58828f1a3c75181470fe7389406a8e668f2f1704073468f8d1e356473380d30e5b41b4712400b83aa316c7608ef7005a10240b5800a8d7b213c784468f80962fda04fc09f1ccd1a0e27a85711855074627b81d08c6715e4232868e8a8704c40e290ea8807100c50c84651f75138e28483a889c31424292433b8f2e1fdc44480b312f905fe24c8d171432040c05284f7166a3f4c31984d909c2154c0d3833b0d2605fc8c68dcd15bd138605280c5166a136431984991fa6345c50c810309ee05fc2a981a706761a4c8c6897908ba388469181b11c5505fe27b849902062cd47e984d909ca345c0bf825110c5114635e87f288470de480c437184ea0dc218cc49f05310b361fe8b2083030e2440b40a58302029214cc38914cd06061a0816300270604009841d11b9004e1e5807f1956004c052cc3119e2029403f83cb09321a0a009c49909ee0a8427084d709be138c396805f0a86004c4868130830301fc1e5849914320b345808181001a1a4c214842313aa0a644a44181859a2c040c08c31014a33c20c0c3cb09ee12640c08cd914a60a820c0c07f059a065c50c83cb093207e427b831903022b5c4ea428d89e614dc24689a7056a14fc835814908a10a2e14680ad151a17bc2f8906b0c120a2c357428d879601fc618813102920a3213dc48f04f5263e278898e88a317e42284b97829e302a58fc6171a6d125624a84f30b112ba6279853315d2132c7f546b18a0612848b9454389ee109c2a184ea840f42146b082070d620672103c207033527e6430832f0f4d16865cb887483d707ac57b4329932a0624488422788da32920e3c3d31faa313a0c3c5a10652019c04789f906da055c0c381c7044e3f0a4e5c4ef1b5122561a788949283304c46944ed89da2c7c4a044ed831e272a1d1c4ed0746328a6adc4f70a7215d40e84d07891e341a6a7c5091eed31ce6398a8c9a93134c28484689a8314246e4490782a6241a605c38f1815207e05b838f103e34e62f88635049613348a14171845a05c263ec4f318f934c6117817092d72dbc61b8fc283e3132c64f4171831207c40b8896a9a570d941b78e8891fb08d411788fc8abb0e1c2ae48a58a621ea460e438d871a22920d0c95912a625540d087be96ff2dfc6958d93036e356a695c1c11e2d2dfe7a58d6d03723bea562cd9106ce34c2549cf1306ce39a24cfc04900ce41724cbc4550fe1220e099812f014a12f235ec8831a92053c562430d861a32da312c45f1669182e48c8189133d158e00881de88eb35ec6bf83ad1a710bee4cb8d8b16fd0bd617a82ed05f635021f1c2350c150dc62798537090612841e88c7d0d4a1adc8358563075a26e2170c34b06f21592163c475095d09ee0c485f2819b0d2c28083d306ee313c549827b0d6e1ae435e86350c5e1894614837107c600ac06682e1058d06861bb83d30696313c13d86b70d7a18d431281a1192d34a62bd8d248957120c2554d2589ee37825cbc0b914612d8e2798f8e912f16dc30c836f112e413254ec9c11fd1265e6c58b9683d72d8c0f58997035e36341b48d28932f353c1b48d2683d73b0c0dd81b51cb103860718a9d01ba37fa06dc99703d6036c32080e11a49036e0f580db1a21212e4258eec96c737641b48e5d16c634aa6aec36f1b3123e611a88f885eb3ac417a8d3e95572db45558d5d01ae038c69581b71a5135761d98d5d036e35ba555caab01ae038c69a4015801a00526f0c4971f7d37666c68ece9b9f37ac68482ef1bd103460b180d09b6336c476b4dcd8f52128c321497189e625c26e5c467163208726e4c45f0a4d37161ba8c4907352c0650c8019032e2c02201c499080606542134dc3879e404c64c4dc18a760f0c44e4dbf8906341a605cc0b202232625eec53517b936f627a8dbc912b0f3444a4dbd8a7215c45ba4dbb86f2341a6dcc535079a19f214fc48f0896128c14f4c6f891e0a7e637829e984f0f4c4e64b6189e213cc4be49cd87c2309c7eb46b180be1ac20e8c3cb03a122e645c8b61139936de2518bba96c302e45b04da989e213cc4cf4c13923e02e442a424387f6128412147fb831e1fea607cc29202236a2545c3d30a06) (q (ReplayFast.packedGroup 6 0x359c41440578f56015a072ca2d184e2892067c37709e2273a064c0b50166254a05fc95512c60f644ab40bd800a220a04fc4f71aad024e70f8e2903623482044c3cb00fe150c1074083878e439203dcd83036a3d0a03bc6311b0501ce2988b0e80b308d4587866b0986327a029c48b031e24842638efc8093062c4644045808a0cbc11d88fd00a601240cd82571d9a015c5e48d6b01ba39c202bc7b703121f1a024c8fd009208ec1298f4080a723f4024823b04ae3d044bd8f3c8093116c022c23b1aa6066c27682531d99010e5e989ea80772b245d68939151e05c44e2402b8712354a012ce5f1a9a036474e4021804200946d081bb1de900960e081bd1aa900867a98d73037e3b5200fc237180d002e7268fa31d163e5c7d58ebd1bf23ea406b814507be0112003cf051cce007c00383690d79001e00f800700423894733809b1e0e3c14158804900563a8c033803b15b6002c2dc909b0b3a0c7c19083ab1e160eb47498043020e04746ed802500ee16040f281670392077477b404385d203fc0068056806b099c0f1400b9e0a399c0108e250136002c01a403b8042389404d800b0c3e16f401ad04d1e15007e01a80211c4a356400f80071cce026c7838f0505620124033800b1e1e3c2c0a2904d0d5616e42df81672136188419082e71986129c6228095011a3be46ed81fb03b900d60678e66800f00847128e6701363c1c782800b064a00d478183271bb6001c66380831e15001e0108e25013600ac751800b005e21ec82f8fe7020e3a4c784813d05d60da435180070b6100d673383251e0a00d46ed8f0b028a00ec6ac830b1e120da40108e251e0e002c4c985bf0c422b6c17888771e1900ee783800b007601cc784403b8056010c75140359cce0c94782802b1d460084712800b191a324447b811d1d2604f401a8ef92046356400f809500763c24021c305106500ee179836900a6001c2c9403591ee00ec34c812880573c2c09d8f070042389400580bd1e0600ac01a804300b20ba41888d591e0a024c0298597133d016605e8f031e0e008471280591bb60c9c62b859d00f63c1202cc043017a3c1402c8405198d016601a80211c4a02f4781802b1e1604ec783800b013e267c82c859700a62b6c02c8d5880f700d47838f0b0276019c024809f1885011619386b480873c2405e8f031e0e3c2c0218f07017a3c0c78580211c4a0d6c157800b05d20e7c782404380ce04ec01a80290086356201ac035008a356478280599e160d9435e40458112008471280bd1e0600ac785800b008a0ba402985931e0a225c7334045809602f466380bd0096016404480211c4a3c0c015800b00a616642d683a5008a041c19d4035806a399a02ccd591e060084712800b00f63c2201acf07017a3c0c0108e251e16298402c8d59006a376c00280211c4a026c00582e901063c1202cc5bd0b3202240108e25017a3c0c015800b0096016205ecf0b02760084712800b017a399c0728a61209e176c05f8089019102fe7858e6701ca0084712809b017e0ba4783813b00ce002c6228093009a3562072c36f1e0903260ab8287045208e477c40bf9e160084712800b1cce408c6ac801f0126014c2c988971e0902f60108e25020e043c47b8dda808700847128f0906b63c1c0058e67013600146ed8327017d00a602182f9012640bc014409f811e024c5548dda810741341b785bf0c421bca03dc2f906b61fda022c3f100f63a8a01ac1370042389404d8045021e0094033800b1916323c53085b9209e16f42ce85b30bb6315c05e8325064e3c0c01a830905ae0aac0c3858480f7002c1ee815902763c2a01bc0970ca500a601180e4804303140108f030052376c0928ea302423a4c09a8013020e0f7400580371ab2008c04981590bb6165c02cccc700a500de57e8f0900423c0c0148ddb02423a4c00983c91e0a0bac01b83451e0e3c2c1dd83650c5900de0108f03055a2bf478480490052376c0928ea302423a4c09a8063006e041c009808500b2080462d8ec11dee3c2c016816b15b2186c04f858080b30f740058ef9012e05642ed905915b23c2a010c0291bb6049475181211d2604d401b8107002600848118d5880433c141ee800b191a324404981590bb616b42cb80591d8200840dd82f31df23c2434c83e880b31a3448581ff1df2084c77b402980f63a8c02c8d5900523c0c0098c8d1922020c784830507d20cd416a8419083e218a041c10700163c1417988b30b3216b40d18f0a80f7041c009811b1d26399c005813d07e23c2c78489c70b72411407883ad1e0d016601490231e0500a6014808d20da3562014c01300523c247338afd0572041c1ee800b1ab20fc475189a10bb6165c66388b28053399c06480290c3e01647824029820e004c1ee800b0b7a16b458889a11d26046c75140139e0e04fc174800b1cce00a418783131e123c146ac8369028e004c56d8ddb0c3e020c2de83251622319c74983ab043500a67338f0700f63c240148031007a218a03dc13f05d2002c57e8d591e0a033c0098adb1bb6187c43388630b7a01ec0c640cf9e0a0dbc78540299cce00a4064c3671e1500a67338f07019e3c0c09f82e900163c1456d861b0c3e16742de8b111d260324083811b02423a8c6ed8029011e4122064c00b027e0ba47828adb0c3e16f458880c8828f033c7818023027e) (ReplayFast.packedGroup 6 0x150a066c5791fbe1a2c520812b080e11940c380cd002615e43458a411fbe1194203818705be3dba095c68b14be004c0728c148187004c34580c3148204ac52f83f9193e19a430b8a3321161fa2095c5790d16030c52080131fbe101c232818705be3dbc066c3791465030e27980130af23f7c34580cd080e11940c383b50186103c09543b58af23f7c06684650026128c072844109a61a2c5128407030e0ed450a82bd1ed50ed626c8497084e060c0d088e102f6370451b83b51469068640184b0819b15e47ef84d309b2137426d84f51fb215e4009840b086a0ba425184f301ca3f7c22084d30342093c2fa858d0962033447341a18af2004c20582e909e6134c58e80cd819a068221ac4f309160682205ca39031e2be20d0c013094615e47ef844109a613e42c240cd8946122c2468a1b02f628ac0668a4e8257004c25185791fbe110426984f90b0a1204247890f0a1e0f1c47240c38af2134c0728013081e068420582df094613cc7ef844109f213640958183086a030c2c28483145d161629886b30b4e2c322c0c2a303f209a221ac6390c7a17ac2fc8ceb0869102e2988a4f14560de467382e1091e286c0bd88e683430ba40d043b58716370a061c3792035004e4da858514a2004c2bc8fdf136a030c2328a0a802726d451d85790d163f7c4da80e50b0a004c061846508160ed41bf898088172e0c5d58b0b06fe38dc20580311fc50ed61bf8c2e8187160407285791fbe11044da868b14ca29640c7853109162722009c0130b0203942bc8fdf088226d4061846511d20ae48238a58818716144da8a510af23f7c4da8469080e160434581870af23f7c20e80130572160427989b50d1628ec1bf80c3128a062476d40c386fe0ed44e7848f1235004e2c2857909a6135c4da8fdf0d1613d40d588770186165c8748dd11b822dd441585df210a004a2cbc0c30af23f7c43b8581136a1a2c407884900e6210a2c9c5791a923f7a061c5791fbe21dc4da81ab0b0a03943458465083a030c1a38dc11056024a061c0c31056004a061c5791b3e3704061401380263b740d88d7e8b0b26d42c2848d091e28744da857909a605ec4744585989216042bc8fdf136a1a2c2c28465145a299451d8531069621c46dd8a0a8b0b26d43458a650a62160407285791fbe11042c2818f139116164da8a5885fb08bc17e436185861f2c1b04581936a25722bec0b9016e1e6a2b1c0b50f7d06864da857915123f7a072c0e50342158c05c80b70f29158e072856310d5150e5148ae50a8628aa072c581136a31242be8a2514521f641c180e48afb31242c281a10b0202dc3ed857d0fbd16160d089b5145a02dc3f141a18ac606822c0c68b12c62ddc519457d87a60ddc4e641a1936a1a2c42c896312ba312425181a08ac703243df80c901721f622a1c465081e280227fc95b06ee12d68098dfc864b03144308e4680eb391c7c980b905820af43d08b751015006623981e509ea0c946e08825153a366400c8075007237da16cc1891249038629e809e81af0b6407084b501ae32ea270ce7301aa35ba16cccc11c2a0b6225ac0e11f3d129e0dd8ed8892711942b5432387f20c8a248ce531a7e035470744858582196a22dca290fbe2bbc51b441f8ade095a207c37f184d101628484fe87e70e842bb846504a23f7a1f1c2351b5d0f7e29987e48747063c127840f163e17da1cfc4f316e217cc29f8225030618144df820a86d7120c853435b8cc6063c5a94353892617ca17ac3c915b90b3e26c82ce83f70bd40fd430388ba0c0a10dc577043500de09c8036861b0c3441f435187fe189219ac53d019509f61f9827c86070e4c181432b890e0caa197c4851b0d0c7e2478bd88617120c2be419f8082067a172c0b901da2b1c2ff42cb84fe009a0c3ca1114120b940c389ff091a110427990a9141e117c5348a0a830f28240c3845f1416128c5048497064a040c0418a07059628020c3c18710d2110450789e50d2a17c431a830b03061f0415c908714010c2e434830b049d061e05288db03120f2c24b831f13d20f8c4ec8389030e283a18fc0a511b60624247858f063e0e8c507431f8af20c7a185c0b914010b9617282e78712283a172c7d51422163c17282e706160c7c43480b3065e0c8446d432f9b82040c5028d2514022e5c503432189e62b840c490c6863f029466e88db13b234c4506430b8faa0b9c50882511a82282c184c4a308963e0a173c58f0aee281c173869714010b9e2418a0c85cb28443ea8a0313fe12345ca8a008597033450141cf87fa32820e6c4b50d7d04561658cb680db122c595406b81da04542ff8a8d027217bc2fb864520d6174c7de8bc502320d441a981cd039e01b4035865485c739d46b880d51c5d095e4b288c504ad0b5e5fc84c3161d0b262258f40856335ac2918d70855b01440e1c18f046a070c5a885e0855702dc5144257950228a449b87ec84532bbc514421b8ae215e44f942138f76234c05b891e841f0f0455941fb9d6e3acc1778d4483bb12840e341c98d160a4c37d41a3846a2d220c3c53d21ca00420b8c45f09c105ae1e38b3e82b302e44c741578676190c16f87c2828f325c7fe82bd1405051641a8b4f07262bea09fc1b31a0504f66eb8ddd0362342a09ac3791edd04a62d189a082433d0c77081bb1b05043e54981b1158903fe42d8d7481e3))) (q (ReplayFast.packedGroup 6 0x24c02d80998192387202dc1890f2638b40dd81af1a3e016c713409382e22c7470e8ed1045e1e4a01cc019046d00860cd8497046e15e40cd817118c2144423b847309ea01d40cf80208033008c00085790182024c0ea833f003214942848c61007201d65bf8b6d1556055a01cc01303aa0a6c19980ab01b61f5200cc33f0002126c060809303aa15146e08023002615e400c8171032e1074630803905360a4410081f9083a0adc0808098807313d4010c5110236221c68f8d331b222bd432081568033024c06085451b8213d4009851b153a126c0ce803900321bec8c7829103c6083200cc0010046024c24d80c103aa0cfc0098017227a15146e084f50a362a740ce8039210a1104288857903d6087c14d80db0032209403a80210649087e1068513110e046a0f5c0c91a3d046e3ea833b0766347a049cdc100460004049805d2046145c0c680c90016046c702818f05f506365e486fc8127126c6e08023000215e40498171182e1194288818d0356002c668882510562bb416f80511b21063600580130df606ac14881ea8127063406485090a0e046c0c781ab05f6024a0c6c5790a4a420c064811b031e0bec72380930a22118c0d5411b8016387c70e882501af0df41c18a288183126c0058579113a143c2928009206221dc19e4009801211cc1b3831c80470004009857909ea0f2c615818d004630c46e0807f05362f8c8428caa8047063400584f50af230ac00080c10236035c3d687d106a6008a06bc013031a15e4005800109ea30ac060811b033602dc514838301ae0a6c6cd88de823706240c78bcd00ad03060cd824d19ed00061678013018a063427a8579024a030400580ad185609344818001023623bc10f8383053d087e4628fea8237004c062811b079613d42bc8125001602b4615818d01820934000821f077a136c292846302ee116a167c013018a063427a8579024a0304836800b015a30ac126890315aa0a7e2f987d0818315e427a8b7500fe32ac14d8898800303141e5906d043e0ba40c684f50af230ac056800b0182000444e824c800313d42bc8125018a0f2c06080cb113a2ab4000424d8312063c49986bb1596246210fc0c5031a13d42bc8125079614443d18ced08e6227458e8d511dca00041778ee8831b02743198510824b031413c89a302062dd2011cd311089000677280131cc2041c1438d5100462abc74f82930536049408d8ee315ee3b446ea8e910a260004765417787061f8456787e281cb057445d903101b5035e05689912062419a061c19b163a3872060d07108e502762bc81d10c66030a010c48b195a2052005c00b013a008451e83fb17f2035c3ed4021804215e4284852508be28e204ec00b018a027401085790a1214942318a030f7e014422f89ad13321ef41608d1f009a38fa04ec00b10ba02743df40218042255204ec0b51331008600580210fb628ec51c886d07f202cc5fc4021813a15e4232852509b205dc2b48013166a1f6c28b82d100160314060818d053601540248021035a07a40728926831b02740bb87db0016145c062902301b505de3ed801318c2002c04e80c508ca05dc14d81d5155505de00580c502ed05e623282cf0a4905de0ea80da81830274005903102ee06ac060417788ca29b2060d0310016087c060819b210a005c0c68039033a05dc0bc910b0026002c27a8dc106b21f6c555851b01920a9c275421fa062002c00980c50fb6012606d829b0091011e023821e81932d64064886b016e2162085c41b08d1026606d87d50f2a02642da810a813b1f6c005809d01af2554059886c813b017450180510016031468f83931449012606b8af68017002c2bc809d0092002c2318a3a813b14942848a3a8093280c04e805d049a0a7c24d849703361f6c0288a370732354416c804913590b660c782d8853f0f2c06585110185093604e83cb0af20fda04ecc49068d002e215800b049a0a7c04e8468853f15e427a852509ae2dd45e08346813b093400584f5014a126404e8d5f068d09360058a0312aa1f6c028844f11c20e2c077c189049e17d42f180ee826b14c414f40dd934609e2005c01301ba40c409a86fd20da2904126829b2046112c251800a849b10ac0d581d50896128c7928ef5035e3d4a06ec0dd026b11942208955026a09343ed838b816e2892126c4a312aa15e427a8a3907f2122c0c78d0f049a312434089dd18562fec50a4135a106290206ec6fd1482112c2518e8b1b423ea406e87da8257005c58b831681cb24b42528928813b004c29d8027018601741498471187a0272061c05d08e502fe78f8f51035e06d477881d51b39004e06180130af23f7c345895512c602fc4ad8465129e03947eb86b90c5e108c4a940e5818615e44aa8013129e0b7c7ef87bf1792014456240bf818603944ac868b12c6004c2bc84d309b6164462680be81cb030c34589630026128c2bc895509a613e421b8670819b421413c40c3818615e47ef8307019a030c15c8013072215e426980e50026030c095868b030e03347ef844110ee31242518531018a04d40bd902111c206240d04135901e1f6c3eb82e10fb104ae2c984070af2030c06680131fbe04d4345812b030d04d62bc82b9002603947ef84f514061f6c51b8399139a0e441e78a39146a10645af886d029e04ac51b8a2507164152095c2df026a) (q (ReplayFast.packedGroup 6 0x3ae81d875e81cb13d408b8d0501ca1b0c87986ce81cb018c03080b717d6051c371863d0baa2f5206ec3c71139036e03180610dbe1b243ac80c396fa2f52060c72300020dd41d080c103ca1b6c0ae83c9017a030c054c1170151030e03290330889030605f85cf200618dc06080b9211903063df8cb90e1502fe031806117aa158c08c40b1a27e29da055cbd50e25026653b876e8127024c39480990daa1ca404980990efa1c4c3b780b7071e2faa04cc72701321c8a04ec3a500010266381806700c629dc32786050c961774324863700020dd45f5857909ea018414a80b9065a1b1c3618c2b17ce1b22049c73101261b44049857909ea026408b8b5f0d8502663df86cb00c6018405c8bd50b9e18dc61486cc812715e427a8723022e2d7c39486db00c601840a780b50226020e2e7863718521c9203ac61518f101b6033806100ca2f9c5fa8bfe80b7045c5af404989e643ba01cc7f90fa9008e6358210804314fc7f585f9047e093c0c488f480272ee453880a522bd002e60d8c1f0aa500260b98c88800315e400084050155000601c818d0026002c004806d01ae00e4818800100ba01d414d906d0042008c0e9805b017e01241e98a22804700e400980750016002403680d700ba0084148906d0b96075414d805b1792008c04988610f52190c221893e80eb00e402a800f0352002c004806d01ae07548368579109601d45e4852509b6235405f89b280eb212c5e480750192024a036c06d00720084041408b889611544214083801200045b4406d80ba00e6000800900721134036895312b601b40058001001200e4220804912a230e44ae406d8016000400480390882020c0458099091601b204cc01300160024000803908820124041808b07f2146c64f86611f7219c48058a32811700040048b691456002c0048013000200e4220804909fe0f4c2eb851b0116402c54b408b8016002400980010072110402484ff07a6146c8c78a5e8107004c0058001001200e422080490a36020c5ad884309fe175c1e98a91231e2eda041c00100122da4005800100721104516848b031e0d2c05b8361143901b688186690c2e422c5b4404992b228a402480d716d101260368049211618e42e2808317422cb40c782c3188d020e8818a4e809320e44048323107500e600480010016004c2bc85250dfa136c04c81ab068e04ac01c83170572022c4868049013a036c4e98cd101062e6c46a8dcc813b20e44208391107502660d5800b000202ac04c823701860ba437e8b33013a03744d187bf16da0c5c66b816702ea23045978b7f0182036c49180e5017602c44ce8c930b2a22ca061c0990012002c009895914521f7c2eb809d04ae06ac00880c5009102662bc852509b2135c37e80090016126459a8a190196318404c80c30fbe036e1bb881b10420f4c78a40c38186039406d8d2b1f4903966ae8d3281b706e465a8da481873e6c78981b91b21030640d882116aa112c1e98faa8133002c00480d70dfa02640628127078a2c0c05f8da51b3102fe225882a815700240008346813b31844d182790133004c06d829b155501d64258e6106de3ba2004c579178203240058001068600242bc81710a1214942208099018a01d450485e5129d01d61a180750015026616a80c50faa03243ec83791c7e20142564009818a0d0c00580090c861f8c505807580ba01441c38d1e8013026400580130686017400480c509ea036c14d83ed013a042c6308074813b004c062834300ba06ac02440998686000400587d505be113c3eb82ff0fb1024e31381b31c4e0d94549408399ee043c1b783651c05020609e80811a0206e46e94081837e04fa01cc1ab15bd008681181d50a2d000601c800100330d1402e40018af2002c01c800100123492000c083002600043df800b0072036c14d80190042012428980e5012614840d488bf001e02040f44093963a15744a74083a0da031401c8019004200043df815d178e2b546948b1c8073002c00087bf12b20e0c01c8093013a026400c8001117e00640cd800b00021efc1c180830032004c00087bf053640b457b851303d10266009801900021efc06d80c30536138411788be812700e400087bf018a058406d403980720f0c005853b00021efc4ac83830032024c06280cb0132257c24b881301861e4c43080eb0f51026600c83c3001614ec00087bf0706032c4b38481092e030c3c98861031611540214093802640c400580010f7e25641c180190af213d4615809d00ba257c836819b080a419c14d81c900aa003c0f081a91376233c05f40398af213d401c83cb1856024c818906d20f22f8a049c019001600043df8959070600e404e819b0106002c00987bf12b20e0c14d81c913564672041cb1d15a9016e7238e8701a63ae200cc0c1079600646e08039800203143df800b00721bf40e48bc901b500e606287bf12b20e0c4d580c91c8d006624d800b0af205ec01c80828003002c2bc8001078e00640bd889d007314945e480088047031401c40198002008c00c80210016031458e8039819233da011cc4900010066000834500ba006400540218016066c1a284770033002469440018af20064010800102f2066a000c5790042101400c8023000200e40058b1d0132035c06481770fbd00e624b8465182d008600c8023000215e428880210072) (ReplayFast.packedGroup 6 0x38f43218b5f16ea2e6c58b8f211bda1f5a046ccbf0356218a044c0b719f5011e8188cbf0356218c1008866803b32fc04480930356007414b8866803b00742bc8cbf012606ac151820110c5007601a8cbf012606ac0038d8101123a040f28def003a023443382971eba050c04c863f02c2041c03880470b350266044809902ba03140648e3a813315e427d4093909e0002044ce8103ca0a1c7568137011240c402a8def003600c471d80d30bb102262b5808918ba1fa42518f82811302246c08579197e06ac65e84dd1d02024c06a8c5d1c760a5c4318bcb0b02215c12e89e2812715ac424884709423e0a044ccbf0356219a041c41f12b101e61c48a6280eb3dfc2188f7080db14dc58740678be631f46428681037a12ba032c07f1175018e056808880c313c429f405b98fe308a01ac389006a024c38c403580b601943778065006a016c03180610d8a053405981110ba618347f2406580ca062438140658e0613cc119806100ca07bc26380c2806b00d436d405b80c6019c03685cd0c8a01d402d872680db00d403686da80eb29dc1db834f0ecd01b605f872280b701b403a871500ea016c01a8093041e1b643828959153205442e9860d179e1bea03ac06d00f2024c3a8807501061e1c54c85cf0ee218dc05c8c290ee9020e02d803501d6028203cc20f0e5201d404987190e462a6405c808280eb024c01a86dd00da1bb410786e500b615c428386e1103e1b0a036c06d00ea019c0328bff0cf6181403c8093023101e6033806517fe19ec3028063180a1c5a03ac09300da00d4031806100ca1b9c39f874d180a180c2e981f512bd01b602d803501d601d403c806d01321e04050c3c1022e439204cc06700ca2ffc33c861518061c82036c5310142120c03680990dbd02863738761153229cc601409980ce019454c85d10baa181c05e407980ea024c3a6806d0e8901d6298809300ce019403a874d09062ffc30382dd0e0901d602d83c3006a03ac24d90e500f213941aa80990f021dcc1e9850300e90266033806517fe16ec241853107a2427c352827109e203ec550876880eb019c0328075177e2ffa03cc3c3077101d6373878102a22a642ea865f07c9016e3c6805b01261d3c01a86eb00ce0194299848300ea16a435285d30b762a645ff8785041e1e4203ac4f30e25016e3be876f006a1bac03180610156018c03385cd0c8a026201ac731012602a401a801100b600d40608717006a01e403286f100c6028428185fd00e902863a380350de209d4072407980b600d403c80a101b61be41e986f681b700d402d80790142036c12b83d30e71036e01a805b00f20284031806504c61804303816f0c0a14c406d80dc81cb018c03282630c0205bc030831e81bb0184032831f0e99036e0338065091202f623f84b70a7d0286031806100ca1d4438080bd0e8501e602d803500f2036c1e980a081b71c043a1806300ca25d438a40bd817a098a060c06100ca1d44380874301821c52050c06300c201943a4878713c21be405e8c0480eb25d4382405b806a018c033806500b6077c74a405b806a016c2b8853909ea048c06e405b80ce018403281df1bbd00d602d803500ea157c033806100ca02846ef403580ea036c34180a500ce018403288dd1bbe157c15c81d9006a0cfc6f88df51be6156c3c787550f16120c60483fb08a6308206dc07500c2016c03380651bbe157c1338df10df6046c6f9806700c2156c6fa405b80ea0f1402d80f902c604ba02dc05b1b7a02944e580db00b60294072806300ca1e2439f87ff12bd0396033806517a1036e03380650f16427c3c7405b89ea036c2b8805a81b701d40318061021e036c1408dc70202044a06dc10f0216018c032875d0f0e2784514848d0a62301427886a680f31d1c3ba82750e7101d627a80e50ae2016c03a807f00f2018c032812b01b61d6c39d8c750e19036e03180670a6a036c53b412b80c601943ab873718ea1c2206dc4ef0c3a036c8a9870681b7193c302861d09de0cb48a9873480f301d4031806700f21cf43bb870f065a180c30e8a770ed101e603a80db00fe100c031806700ca078c74a407581b601fc031806700ca3a546298c5503fe01e41a8872b059a1d8403a8c0280f3036c03c807f00c6019c0328e8f02561ddc25c878880f301e41ab412b80fe13bc031806700ca3a3c62a86a5213e19143b58a770ef5046e542806300ce1dfc3b2877109e229dc32286a5090e1e3a08cc733065a1c12072c07f01c9044e3b282750e69043e03180650e8a1ccc246891d0e0903960728765091a1e3c2f4871481cb1c84036872e81b7036c2b8807f00c6019c032872901ca042c087877f0f1e123425c410f80ce01845f3806d0c5619143a9410b81ca03e4080c06300ce01840328be70c5641ac080873f0e9a30143c7410180ce01845f3862b0b7641ac246806300ca01b423f90ad0e850396031806700ca1d143b2876117fe338433d875b0c0a03e4602873481b7048c27a80db01bb045c2a940a98152036e3af805f0a7a078c83140c380c2019418f848f1f81030619680bd8c0205bc18f409381261cc400083a1018205741e480bd00ce11c405440c181261cc400083750e4603ac06087110f7e1b6406580b507822fac38640c181d6030400083a106ea15ec06180dd01ca036a061c06300c21b5c36280c30ded)))) (q (q (ReplayFast.packedGroup 6 0x62448a40c180ba347a00cc0e7030e15dc04a8375016a05b40608019029a27b431491430bae18f453785f9049e062418188fb02d62a8a00cc18706ea223c448801900b2222c2988564803301440738187016a031400c8d1908ba148c69140c1812a030455b418b80aa17048a6416d80a2025406280e7016a062c0b68d1083170ba402e40e7935202544b7885f029a01444cd80e70b8632e2073c99b0f8a0e4c073418790de02544ab89f1148613cc582860907be29220bcc375021505ae005816a81c7063c5a840d980aa195a061cf671afe0bbc7b840b5816602dc4484095812a0262050c86f221a289a04ac001012a043c1ba80bd0a6228d40508a2706c62912050ca27001602d405e8095021e030c1a5800106ea03642988579142e04041e3849719ea02843ce8d070f690366298885f0f7e266c4d4836313ee030c4db848f131a040446540b5813a025600082e9074202340648a27146a02d404a88a6816b00041ba834b17e60d7a04ac82f016a290a020c3d3146900f611d8d5304a6378a005c18d0015008e514879f12b1002e00584f709aa134427a80230626334c0c3800b00460c4c66980d9196240ac0de8c7a804713dc27a82268017008c005803d01b231c406c81bb0362321a01ec00b0a2603642a6820b031613dc27a81788047002c5eb80d917c22f6c0058bd701b213dc27a854d0a26082c0bc4017966e2d9a005c18d0016332402080d909ee15340cd801711e20b6c19b80228017036427b84f519622f940cf8cd308da119c187842b1996333c00581b5000d002e06c8cb1012a153c2a3854d007a002c07188ae833f03640e08cb082f30e24276403d807a2e7a0afc389118d036606c819f02be0a6c0bc419f81b208e427a829b033d03662a781af01b240c444140d989ea095427a80d9006106be062854f0a8e13d42a681af04aa002a0d7c4f709ea27e20cfc15d1b8a0e9a0c6c4f504a9036663280d917c9062e27a825518f5061e21e8b1881b3036461a41798a9e13dc2a384f50a9a03140bc417d893e36da0bdccff176505e64fc800a816b02d46074177879205da0abc3d3185904660a980551fdd043e087858f02322c3c4a7410f85ce0dec86a8a0b129e055c506810f0231055e0bc82e70b1e2d840ab89e911b608c45b741578faa05e4173837b10a615c428385390896253c4f48a01103e281c654815710d105e650187d5129e28042eb819313b105de29e90e482e71154344416783122d8a08dc3fd0235055e05b8375050e15c427a813d020e053406280550b82039c02581570932059c1f58cf504f9059e70985231385055e1ba814d016e01542e080e700a20dea0a3c9590d5e095a00ac01505aa243403f8be282870e244b0413d8712050c09e85070a160e2452e838914c6110c1078389232e1554180849f0d221a042554143827a083c28391970a16298c4c485550602292c0a18d631441050e24f81cf0b76269a09fc389146104f61c4850712c2141c52a81570286141c09e814702ae04fc0a185070a16298c09e898902ce05cc24f8a2100ce279a0b9c4db11aa141c59d85070a16298c2258555170a36e46d1808c82cf04fc283850b14c604f426e869f14e2059c5c28b9d08960f34323867701d208d43268ad282cf127c1fe8a3f1496225451041578a0e055a09fc507027e055e2998a66827f141c2858a63131204fc8af85a711da0c643408092827f050c09f813d0a0e02940a3ca3f14ce21d41a58dbe8287141c518413f827e141c52e413f8a0e142c0298a62827b141c1cd413796da035463b82e28257123480741239b6604ba013c0a32072009a08dc505099d04660c3894e822f063c242411389e60b32088c4e909f9043e22387fa82173fac2668be8806f04e410a80370b5a03aa080c3c7013f040c04f406b88ee01342134035806a01aa014c035005103ee01a8ac281d700d41b640e5806a310a06ec0350b0d019e24684f300cd036e0d381ad02fa41da061c53105c102a60c482fc80b3016452280bd015102fe02e80be8183053444f40bf9b22148c6c940a9949a141c42987eb08be1f74046895705d2289c5238a35016e117402882df0152148c71a8ced1af102a66c98ced1c89016651380a9017e016452640bf815208d452680a9011a257c3358ce88153255c0468a27031e02a405eca4d0157141c80540a98fde0e4c24240a18bae277a046ca4d011a02661c48a4a8127112c2584091871226f2046c957140a15c4283808d050e016404980911695024e02c8093050e15c4283881f013211ec5c540998ae2141c143809081270a1c2b8850700b220c4048c465121102363ee8a35144e175c4f891bd13bd022e1588d6e80ab02dc69c40478986131c0c787828073123c0a8850c80630e243f3401d997a32fc26c801d008e06ac003803903aa015459a80310366022c74e8e5f01a6386201cc047197e0074000856b011a0e8422e8038811b00d465f801d008e15e415481ab000e000443181b91796080469e8d091a5a086409b808f1b0613ec1828d790b1635da023ccbf012606ac433801d012632fc0d58007008e10bc0dc8d82808f15e465f8001197a135c049808d040615ac27a82a107d613ec5328cbd00020074049808d0406135c27a82a107d6136465f856b052e011c04c87cd0122058204cc00107d615e427a80171906) (q (ReplayFast.packedGroup 6 0x52199c3bf002903e607c8014865b0f1400a43298782005214bc29705050c9606288a4864713c45f8431d880e1fd218cc2b922690c5e1fe85010a62073c18d834d0cea230c31d8672860712ec1334301920a30dc61242ff88a6043a17ecea90a463ad20fdc1fb021d0bee11f81d881cb126c07242e9945227b486d81b080330e2400c40178712005a173c38914b900f61c4803c85c70e242a0402187120082109c389042500ee1c4803a85c30e244a042dd8712168216dc38906510b3e1c48930859b0e245d442cb87122a52162c3891b110b061c48b36857f0e2464042bd87121e9a15bc38910a10ac61c48942855b0e241c042a18712171a14fc389229d0a561c486e885230e2437f428187122d1213ec389147d09e61c48a8284cf0e244d84263871229d212dc389159109361c48b1a84870e24510423187122442116c389132908ae1c48b22844f0e24553422387122cc2110c3890ec5087e1c4888c843b0e2442a4219871225da10ac38912d1083e1c489a4841b0e244fd42078712247a101c389127108061c4890083ff0e244a541fd871229520fcc389167907d61c48a9e83df0e245c441ed87122ec20f5c38914d507a61c48b6a83c70e2453c41e1871223d20ecc38913cd075e1c48a7e83ab0e243a041d38712275a0e4c38911d9071e1c4888483870e2443e41c1871222f20dfc389125506f61c488d283730e2443241b3871221d20d8c389113506be1c4876c833f0e24538419d958e2a6a009c3890025062e1c48a67094229aa0bec389128e12844a5417b87122e545354169871225b44eb413982fa05ea095c23513f9025e1e78a28806f025c01b41239b6a228a063c22f046a23fa061c349069a2fbc00a409f96f61a8204cc123002902561158ac0810308dc1428984804f11740874025857a043a001c0030792027a00cca7f18022692001c0032062365425e88ba8007000c00c801b19c50066001801b0032135c26f8dcb1b5610e200cc003079201f410282030036006401388bb1b2a057448683890fce00940c58bb4804f000c12a801b87420002001c3c900ba006c0ce8003040a009c0654003879205742bd819d0256017400d80810002148c001846f043a06f41d74003987e0674000815d079201742bd812b0036020428e852321060a142c18b3300060692040c3c919b6028c102807c803722ec6ca80c7001e069400c83c900ba15ec0ae8b2f021e0b54095809903ca006c66d8db11b9e344c0618ccd000e07f4047813b036208840b4898b03da35ea00dc0190792017445d819d000215ec0ae8d95165e043c16a80c7003604ac0f281070a4607ec5cc80810522023c56f8d8500e2088c09c8094833b00640ae838905aa01743f385ab08da0afc6c7418d87120afa0c5c38914ba063c5ab418786f2043a0b8c5510a962b1c1cf416d89360f1c03e416b9ece3d8c1d68e96829b13cc34240039382000a0a2c5510421018e2b78a8d0306018a092c20f002902d629980b48017002c092412b8016081a091c00b16bd045e0058b8e81e7002c6af40e780162b8a072c00b03ad0386005897e817b002c61540038016000a053c00b16e9026600589ae811b002c053407f80160fa203ec00b19dd0196005855280bf063c30540418786005200cc00b079205742bd849b02d601945ba807f19e201f402f819d0d250056020808d002a027404c40158fba289c00a808d021e0af44ab8099003202dc00083751ffa18f42fc8a8d017a238c1e48117148a03844ef40bd816e0624851401581ca285c0058099003202342bc80bd0aaa2b8c073815d0af20054152812301e500561e4849b00fe005419e4123801605741e4829102462c2419c86a881e708dc61f40e78af2074405282371611039604c8001074a0236174808d013203940208001074228d404c800106ea039c0e38a4281cf039c2518a4681cf435404c40e5813203941d08001008301044f840e592ae0264072800106ea0ba40468a43146a1f7451383d309690396522804112de010455b82e9011a2ae41e9850300820ba4046818f125e2af2020c04112ad0306224810e8083289c02081890fba02dc12785f70c2e234205fc5230439016622a81c28083010452180590fba289c4838a348083238c02080bf148a0d145948099050e0e843ee82510c7e11041898b15177902fe00580990aee006402c8555050e02fc5ba8ae301e609fc02e825a817f29140878059142e090c5244041801601642aa82870132006402083c90aee238c17a849919ea0b2a020c8e3003202943ee80590a6213cc5218a1702a6010409540598132016452680990ae2141c51387dd103e290a059c275073d02860c4822d09e625aa04ac59d01c9006600c87dc81230b040874019803202441628a2680330064048857f10be266c0a683950a29006604a8019011a0244298836b157902465258957012a061c00c810f01220fcc5224091803201cc04640198032024405987c500320ba404a80a1157e05145a7814d031502d6241810a81430e7405040b38032217c456839d016a3394448401981660304455801905d2227c1c382df1ede112402880be81830254059887f0032039c0c3857702e222a422982ac8167031407380b30032061c2bb82e9012a0144060839313da053438d8fe5046a117453d86090ab217c4589824f02d6) (ReplayFast.packedGroup 6 0x17d4138860707ea0aec03c407d801a049401e819f037a08c414880f3151a0c6c2fa85ef006a181c322821d08f20f240ae84c9076e03a40424065865a019201ec07d03b200f4121406f8a660a6201ec193020a067c01e8093032a0a6409281430a6613cc24a81890b52400c1248fc30c3a133411e88cc807b021c037803c820b064c01540b1825e3654082407d833e0a6429980b103c60854279807d04c6071463c85a50c2e1634587823507c60b9c022844b093201e40eb8cb704f20b1467e41c5842a13cc29981250636269c2d285bb0b1a314403c8573042a14e4587823505ce011424c883f05ea060c0e18c6903ad01f60e290e300f907160cf82990162078c0e282570aea14e413c81cf03ae0b9c165871e839f09e412b8add065a0b148c941c5842a14cc0eb808302270b1408540b18326067c14c80b10a66025c09281fd028613cc2d4861705ba04fc614827c81630a640f6830b0286067c08982e7048614cc04b81fd028613cc2d28607027a155c13882e9016203a4088820b1f8e073c0e2807904de11845b9420b8a66050c27985a90c2a044410582b90655082e24c8cb703f3127c03c4113880e044a0f6c5730639038602080e081ab353472f80d51c31079e1b787da833b28ec1ec8d0c81a7034c7194181827e06040c5c48305310606150809709e21a942dd85a70d6e050c0d980b902d33fac0b4829882e3184c03c40bf864202fc0f44169899608f4260830103d5051e7aa810f1ead01be03781b2822f06240e441158c1e0a3a079c299093e037e87180788167142c03c4083838602e40eb401f8796067c009c0b3065a14d44c486a50c8a020c079801f01662624041855100260cb40eb89ed03d209d406f40f3865a14d44c4853f0c1e152c09e80f3033a27b2079c32d0a6a02cc4c486a50c8a020c00f40b3865a14d44c4853f0c1e1a94835855100260f2c11681e3044e02cc0fc813d02e20f2c11685510026078c16d85f2816717cc11f855104be1e9405981e70461037e33784bf01bd020e07983c9065a0f2c0418223079a08aa041c48d0105044601281808107152c09e852b04e226241e4832d0a6a1544009808302220f3412d8257073e2562088c32d0a6a1544009826704f20e7c4f740838a6a14fc2fc86a520d604441e6825b028e020c10181e71fa1044613389ef037e08cc5b840f387920bbc19640df9f9a0a6204fc2990142262404f80e901f2090c1568372813f004c2a88097013e037c079823b0056028414c85330902094c27e8ecd09ce091c122835505b6335c61184250c2616342208b4d00f1037e04b80130022057408880df11e5044604b8011001a0a6404980e901f204440b4830303a504462998320808b009c2594013822e07ac08880450532004c29a84f10d4a3ee4358827c81e703cc0ca4085971a0212079c0f30142025c24e40f38a7a03cc0c5408587920574042812e8143025c2084093812e0722022c11703d2025c1038111008a01e425180930cfe3ee47eb83d9050101160228027012e081c08b81110a6a262400b8c6e808b14f40ca80f313da025c103848f022214d40228115196e0b448cf80a1041d044607c81950a7a03cc1968117022200520cac0970021045e04b81170021062e02280978532050c04b811382260b9a0c0d0932269044e2998b0e812f044c0098329014a0a6404b818b02861264191831b09e614cc5a186a5200616ec23c8fc7099607141248183160d025e1948195022610ac0c08003028613cc14c80a50026090c0f5831b062e025c5c04195822601e400180a5053212640ca8cb7057207b411181f9065e077411541ed855a0c6c195862b0c8a0ec414f81ed03d20e5c0f74195800602941a341138326065424c8143053208e410581c5061a044c03c430d8a1610fa0cac1950652126405282990286004c186833904850c3608b850b0472094c0d28347061a1184433433980f2127c29986f5039d0ca607c832d06750c8e0fc824d064608aa03ec34300f211ac060857b00fa0c7609e852e85ff04f40a18125000615ec10f824d03260b940f1407d85fe040424c818119f201f419482991f460c2e18d824285ff01e4173800d182a050a0ffc1ff03ea34c414c406f839201bc12142e385f6092a12ac31d0ff9034e68c810f1c6902fe0e980b90381007e64e8298801b0034064400f857a218400080a305fe02fa006c0ad079222ec0ae8003025a003c80f800d06820212007c0ad000615ec0ae83c911763124079801f067240c404288c1001e034c2918237034a2cca069c3c902ba02b445d800301e60ce4460808520621a3409682551b5600c417b80d305ce261c225807884ab15ec00180f30672021400788c120621a3411b8c3f04e230ec24e829906a21094220846b19e60b8c18581ea81bf05741e4857b04aa199c81a801e81a7037c1a980d31a7e102469d43539a4e102469740df815a037c06a84910812393a1a8c35106a50d561078189040d0d4e24e8299082a2bfc5bc810f15e5007e1548065040a007a1a8c0c10b560ffc03c434f85fe20da1a6c2e7031e050a1a5c3a909c6149a177c29f03da0f340f7410f85de043a179c2f3021d013e027810e85f30be408742f185e2043a028c051021d0bb6176810e85d70bac08742df85be043a19ec37f021d04161d58104802b0ef400a433b8776))) (q (q (ReplayFast.packedGroup 6 0xaac4ac40618026040c065405b804e348a007c00f054d00c6018883b0cfa2032022c1f1127500f605b80550f2d00d60098441089600d42b5803d14760e0c02289d102ae25ca022c44b008a27b40448ad0808b0e0c11a81531fca2e4c30483d300aa2d9201ec013088211542b5856700720dd44ad8455007a27bc08c8b40807b115401e89ed01122b3201ec1531fca182402a8a2a806b004c22089590896115451480b7006a159c1ba8039007702d45d14039a196004a01aca29016e28ec06b80b5174d00c641d884907a628ea014cf6f00523aa2016c55b1e7d00ae6968d7900ee00861b48a3a803f08e443340198306120c5b140179afa3d940878f6e8027050c00f818b09e6005c015802d0062008404181e1006a006480180131686038201ac02b0042005c04182e28043007c0c9818100de00c401684f30316080c6068020806304fc14c8533002e062c0b380b9036500b6018802d0542007c00684f30316169c2d2853f0d6e181c2fc816905c500c601a818b007207a40f7817b006100e6298801f001a062c08b8b62805b0394009402b802e062c15e8c008043005c10382e1185206fa00bc01f002e004c6ad82e7053205cc00f80170026356c05085390aea029c0f0829905ce0b2c41e4017802e00ac0108097005a075a00bc02b0042025c15f818b0be60d340528017005b02dc0184017802e019c126402b803e008400180970033062c6008019057e044a010c01f031600840ca809f01260a8400680270312093c0d085f900c2005a010c02103fe007c00681d9031609ec1038203019e06fa010c2bf1312062c010401f803e062c14c85330056083c0dc804504cd00ae01a8299007200ac00f8533038e086415b84f1031614fc2fc8321150e08040c082628057062c00f803b007200ac0a184f1053214cc29f86050bf200f402d84a10059016e54381f4805b13c4299853f0bf202e412785a50c0e175402d827504ee07545c88159015e090457484cb005a11e4157889301ba17242f38c4109822f5407a868680b713c435984c1172100f614c81c10386087c4dc837101d2010419d402b853214cc00f8181005612840be80bf03a500ae01c84f1053206041ef8681031600ac257403980760a64299801f03d227b40d8824d058200f40c0820713120b4c01c8027068a28a201dc299007627b429981e9058200f40c082070466007c0d8898906aa07da01ec9ed0316075c1588235039a068a01dc299007600f40c5801f038614cc13c804593ee00c201ec03d053207ac2508181031607242998044807b00ec14c818b003e14cc13181c70302080403085ed0152086201dc18b003e07ac2788d4b200600ec0e38a87043100ee0c581a2803f007c12c80a1007a062c09f81eb053214cc04984a100760116119805a80770a64050822713de30cc194401f82860bec0ec803b02be007c02282b303910116279820118c60a6200fc20d0076057c0ec8143003e0a2c121401f803e0a3201dc1430026076429b84f303161a9429f906b0bf200ec0228063040101160ec827b028500ee0a184f30316076429b85a502de0a6401d81c9039606247d6403b802602940364035827e00d401880b7016a0a6201ac01307360d141c24013827a402c121803b006a00f40a1823f033e0f7429b89890d4a19147f580ad008a0a042b68db915622f74074838d0292004a022c03d0a6e26240cf85892006050c2b78183007601142d286070bba0a64195831b05720b0c628817105cd00ee01e8143008a067c29b803513121a942c48637200601a44f6856f030627bc5d783771fe60b9c15c803a80d301c401e8143047e14dc4c4819f006a14fc307806900f205440aa814b052a3fac04a81090b9203aa03cc19f007a14dc4c482b504e204f42ab4013833e004c0964069807a14dc4c4819f02861a94835813d00d101c60cf8013007a050c29b89890d4a41ac09e833b01d201a613082710aad01160a18299008a0b9c0c6834e808b00f44c4819f006a0f742aa8299008a01c432c8537047e3fac05689ed131216942c685dd15ce2bac0a481b1002601e41038499025a04cc1cf80e900d20a2448e82c717cd01e629b89890b12400c2b781e506a901c629b86a520d6162431b85a50bba0444849802515ce19f434d840d06623fcc636813b011e02ec1ed83490ca20ccc2ce80e904ca01c2022c5371312089c01390a48077184c14c811b00f100d614c803b008a050c0fe82ff027a000c0068125007a01f40d881af006901f6092803d0aea0b9400181b280db050c14c817305cd01160f6803d0076067c4ac85f303060114220806d05ce12647e982cc80db2564036803c808b25640cf803d0be614dc12d803b05322c3c0c1874b0b1a14dc1738499046a01140a6883f03f100ee01e825900fa00ec01e819f010e02141098c00810b021c0928573053200f40e584f30a6e067c3a58c7d123a25c429f816f0c0e182413885f9010a3f1c110822704e60c7c43981910cd9021e10c8125053208b418d803d04b20b3c0de85730a6e262423e8b6f04e2021203ec299007a01f44ac8d310405021624f80b30a5501f601e8299033e049403e81cb010a08b404381b901da0432043c299007a072c0928259033e0f240ae822f010e19ec2f681f300d202c2043c299007a0fd406f4085807a072c0068a8d18e6) (ReplayFast.packedGroup 6 0xc400c8a2e802b004c011800314521234062805700da00041ba80c910d6053c024816118210036006806d002a063c22a801b00da032416b401b8026122c01180030af202f453e8042802b008c515400d8046284c00680150026008c00780010a3a006c8058b46803701cc0364015801a008c5a0400d804628ac0098023000628a4246806d00020dd40c785f3001a1f4400d801507c1006e0098023000628a4000800f0a3a0f4c8c78820802b01b40718656801b004c22a806d031e003c0008523001a0054775836f1de500560668013001e0004291884f05ee40ac14d813712690036009845500da063c00780010a460034066884f1a6a0bdc815829b026d0036009800f0002148c73140038026003c00a8003018a006c023805d05aa00340008523004e3904427805b04a90056009801b008e017416a800d0046003c000852303360114013801504aa3b9a02ec01300360034841802300da0174410802700be1ec40c481a10942207202fc0130002040c24c807e80bb004c00d800d0002003c291805f00060174062805a80bf004c00d800d004601b4013805101de237a023c013020615e4692804680af008c3ec40478026040c0b6801b001a008c0cd8027008a00543ec404580be01b2012c6390b8a0112011c01300da008c2988025016e420c3f440258026131c262806d192a0002011c0250192011c012806d016e1f5c00980570046126403c806d004a02dc056800106ea123418c8013093200040078523143201b421484210306065c20085f30fa22f7c4ea829301ed008e023806d004a02dc62c80230fae1f84161806e8047004c023806d004a02dc00680b900020dd414380230f321b0443082c308aa0d6c32b868101f501be009806d004a02dc0c785f30fa211540008375082619a430b80c306b9015e023806d004a02dc0068057019101a658787e080af01b402b827b00d1015e3d7805700d300443e840578026003c000851d00da019c3dc900b0e39011e009806d004a02dc0818579008e01a402b81d10191015e009800d00da15e402b85f30fa202f4037406980d20092037cb0f10c101a603480c8808f01b405b848f0906011c0348184808f004c08185790f2607446b24025804a123c24188eb0026122c24684830902040c065801300da00041ba8a1f0082326431e85f9049e060c52d80318026003c00085230af21f240bf4025802600040bc806c802b004c00d8001001e148c71080c519da057445a400f802a03240128015018a38d4007836f1c71009600a80c51c01003e512801500da15f4009800f004a28ec00a80c5006211942258e3a8063004c012800100fa0054062806d03360b6470c4025802601c400a8325018a003c03684f300020dd41d28a3b001a03044278d1900a220b40128827026a042c3d9848d0202201a012c0910745003e018801315e201c400a806d09e600041ba8579008e063c007800d1172021401280b9116222dc5454025802600041ba8a2903ba2d72007c01300da011c0c78af117fa0054040800f018a206402e806e801f004c036818f15e22ff400a8b1d149e003c16a8a1b018a0094719408180262bc404086570be218d4009806d00020dd412590d9145502060098af1197e1104038806d00020dd42bc83e107ce05241548225010228ac05a8bba8103004c03684f30a620f3c60c8481066a010474740478026011c5788bfd002a031470c86ad08ee034a023c013197e11045788bfd002a01b40008375001a011c51480b91162228424580910f963fca023c01315e201c400a806d010622e402380808107004c578801500da14c40418b0f010b048c0364083802632fc2208af1002a00041ba857907a630bc13882a3044a19dc24588608103004c5788071002a01b458788b8806300c4009800107e200540b04031802601c42bc82a4803b14042818a3a802b004c041857900020214187801d197a005408f850f0ad6115c0404015802600040428305061e32f426c80150aa210841e5808302ba3a3c26e808904d6049c196856b06222ff40a4847502d600740ef803101e231840438f2101aa023c62f84091101023e009853500da13cc000837507de2e92043c7d104ba110c3f0403180260004042830f010605741e5832d0a6a049c2b5831117fa01b42798375033a3c84018401580260004042830f197a136c041815d0ad600542bc850f09ba0c145fe833f011209ac043813104da069c078801d033a076c7968ded143d02260098001010a0c3c2b5831117fa020c14b80db10cd021e009808500020c3c2b58579050a0a8c1028080810b004c041815d0139020e00980830002021400183a4810b021400940838026020c042c579046e0aa2041c013000201f6187801c80f3004c2bc809880db01b4038c0ab002501b6009895f12aa01b400d895900020dd40ee896280db004c00087bf074a003403680c500e2148c03c804d00b7014402d40798026000403680c5074a00343df805100f2213c68d407980261efc028800100e2148c03680c5074a00344278d2305da3472038c01300da031400083a5001a1efc028884f1a3101be0288d1880db004c00083a5000601b411b8cda80db009c0098001074a148c02e815d00061efc17b826d0cba069411b8b9880d3004c2bc8103014d003e1e38013018a227402e800e80c7)) (q (ReplayFast.packedGroup 6 0x28dc3ef8013800a018c4ac8a2906ea08a40c78a57015200ea001c013000a001c1ba80030022019c02b802700b602a484580b7004a0122001c00700061efc3f487e3002f02a402987e080070014001801706ea006400d4003800628ca00dc08312c500660a98dfd15de00f431e81bb0229005e5208a2512aa1f6c09e8071103d004e002837507a60044512895502321f6a003c009068e020c005800f0012001400380bd0356004a003c00f001606ac0518005000e029c009c01b003d001e0038061000a0dd402380ff1002219c489808908d21074117808b1e76043c79c400f8012004c007804500be031401c80c91c76383422580aa8027004c00b8009000a017c06280c91c1a30740558091088e38ec18a829d0019005e0048005002e006c06280c900be38ec00c8e0c802f01b4021805d00270024007c3a50009003603487be8013001400480c9018a38040058e3507e238e44e181e68017213c0024009800a213c002807900de0024005800d069606ac00f400d8026001403c806f0832039c16a400b800a041c03c808307e202040068095001500360028079001a2cbc0078051002e00dc79d4017821e00dc79c400f9a5a35fc6b58d7905120dbc0084009800a041c03c808307e200240078093011a014455d8d2d06de35e2007c08300c2001403c800b828e35d2004c00507e2020c03080a300f20f7400489c3011a35d473b8f5b1c623d5c752804f01360dbc094866480130014136807900de11643d1800f007e002c04b81a91b4d0016004801700fe01144e58005068a204422080230a62008464240178012005c002801d08820114189819b0242008600b8033000a008c29884a3015e32bc60c848f12790076017801d00420d940148007002e00cc0028075015e3cfa014c0330355008601981ab0042001c0db8f728043005c79d401d802e00cc0028a3b014a3d0479d8017085a3d0a00bc005008d002600280470066002400b801d05be02ba00ec0050149005e0258f3c801300140238009014a3cea004cf711ede0d9c73d4005810a02540028009000e00cc01180170102260c015802300f606d401640058102001200bce77156a3d5c0108f58800b0014189801700122c9a00bc005002e010426c9023033205d419f807f005200bc02084dd00e6152401980090046351c0788a3b16720d9400e826f04d203a42b080f8803b008c00e8085010e0184662866e802f0c4c002c033002e0204002806f00fe00c423484d9093201aa00bc0810066005c01a8469083a0024489403580fe0282019c0810065002601a8513010206ac036809d006200242d74035835601b4018854901f9005e047801680470204011803380da01f402e803100de0012011c0850066008c01a82351e7a3cec025c2eb05e63ce48118d6a806b00d42208085006627440118045176e08d42458cb317d900d6042803300fe2eac0178a3b06ee2d92019c1ab010a00cc05882c880670214019804b006a01144b18a5f00b2009a01ac08520a21b4c2fd4033800e01ec03b84331c3500a60028f3b1eda3dd402680851ee200cc7ba821706260c1c01a8d791ec200a41eb83d5164900ce0198f75042e00d4026c4a91ee500d618983071af23d841938deb005204ec0a08ea91d32047402f4029813e00a2002c005068d00ce11a8064800b00cc017804d006a001417582f11ed23d9c79c905106ca02940a28878806b00bc79d8035046a0042019c033014300bc01a8a3b0c46127c7ba82f31b0500ce03680310a920274017808f0d5a0d1c19b8211006635e42538f3a80670bcc6bf8d6b06ca0292017c02f00da027403e803100ba15242a58081109a005c34e815b1b5900be0408033005e31846d6402f814200cc0d68f3d015e40ac10485af005e3f8c03940339e7a001c34e85fb036e00cc7f18f7a81433df47b78cdf09463df40598f7b010a02840428f7d18c204e476d818f12c5028602282df014102ce0408f3d09523df2050c49f170d023e0478d7905f23d82047c2eb05e635da043c073010a0284049808f010e0ddc7be8f6f085a3dea01ac187067a28a2000c001006902c6000812a803f000400f40af8002031a009c177002502ae00084508153124c009408b8116004a052c00111f1028610d8012813f00040b1409d9a9e004a04cc00101a1025e6a08012812b000414140938002245a048c0010fe1023e00088d8811b00043e740898002235a043c0011a29021634580128107420c0094081800208e203fc52d002501f62b3801280f30e8400940739fbe004a038c571002501be2bb801280db14240094067800227b2032c00115490186000827e80bf00040b2405d88c6004a02dc0010fa5015e000894c809300044fa4047800208ea022c4650025010e2938012808314a4009403189a6004a013c00113f9008e0008ad08037147c00940198002265a00ac00104a1004600089ee801f24343d180130a32105c046400d80260dd40fd84410a460bf46a1810f1d4d000e000801312a610ec23284631456014c5164001802600040078103002a00342bc81d1004614740368a130006276c29b8067145e402c2508a328007005400680030032126400840198026008c0018a290002040c00a800d0af20744509837500ca28bc8c98a24802b0034011806d002a284c064849700c2010429a832111be) (ReplayFast.packedGroup 3 0x2a001400483a50012003c001806d00ba010c0038039013e002c00084550fc1002e66a8c5d0019001e818906d0131000e00480070006004c005801100ce00141ba805b096a015a005c009000e000c009800b000a0dd461687d8801700240038003002600141ba800b0fb6255406c8bc28017002400580070006004c00b87bf1786195c31a8c97015a3c8200bc00506ea00643f1801b002e1fa200dc00506ea00643f1801b15ca1f8200dc7e3008a0c22009c00506ea25645148a3714a21f7c00980550d6e3f5a001c009000e003c001801b146e256451483d90fbe175c19482568037))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24361 : (runProg 6 (evenMask 217) (s24361,get4 s24361 0) p24361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h46 h56 h64 h76 h84 h90 h91 h94 h103 h104 h106 h107 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s24361 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4847 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1114,Z1114⟩,⟨(R u121 Z2541 121),Z6052,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,(R (R Z7043 u28 28) u75 75),Z3594,Z3594⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4985,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1603 u79 79) u87 87),(R Z5552 u107 107),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨Z2772,(R Z6380 u101 101),Z2772,Z2772⟩,⟨Z3827,(R (R Z7255 u28 28) u75 75),Z3827,Z3827⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5245,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1843 u40 40),Z5691,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z3029 57),Z6717,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4251,(R Z7588 u28 28),Z4251,Z4251⟩⟩,⟨⟨(R u65 Z856 65),(R Z5355 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2248,(R (R Z5807 u107 107) u117 117),Z2248,Z2248⟩,⟨Z3319,(R Z6846 u28 28),Z3319,Z3319⟩,⟨(R Z4659 u117 117),(R (R (R Z7767 u28 28) u111 111) u119 119),(R Z4659 u117 117),(R Z4659 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4867 u76 76) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),(R (R Z5462 u27 27) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2607,Z6136,Z2607,Z2607⟩,⟨Z3651,Z7093,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z404 1),(R Z5022 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1652,Z5597,Z1652,Z1652⟩,⟨(R u56 Z2827 56),Z6452,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3866,Z7409,Z3866,Z3866⟩⟩,⟨⟨Z683,(R Z5276 u106 106),Z683,Z683⟩,⟨(R Z1894 u39 39),(R Z5718 u107 107),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z3115,(R Z6745 u111 111),Z3115,Z3115⟩,⟨(R (R Z4327 u27 27) u91 91),(R Z7630 u111 111),(R (R Z4327 u27 27) u91 91),(R (R Z4327 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5377 u90 90) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2285,Z5838,Z2285,Z2285⟩,⟨Z3376,(R Z6883 u119 119),Z3376,Z3376⟩,⟨(R Z4745 u76 76),(R (R Z7832 u99 99) u119 119),(R Z4745 u76 76),(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4888 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1244 57),(R (R (R Z5480 u27 27) u91 91) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2666,(R (R Z6232 u75 75) u119 119),Z2666,Z2666⟩,⟨Z3722,Z7150,Z3722,Z3722⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5194 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1726,Z5631,Z1726,Z1726⟩,⟨(R u57 Z2941 57),(R Z6529 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3973 u76 76),(R Z7491 u28 28),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩,⟨⟨(R u7 Z720 7),Z5301,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5755 u106 106) u107 107),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u126 Z3195 126),(R Z6786 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨Z4413,(R Z7695 u28 28),Z4413,Z4413⟩⟩,⟨⟨(R u20 Z989 20),(R Z5398 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u126 Z2377 126),Z5868,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,(R Z6903 u75 75),Z3433,Z3433⟩,(R (R Z4787 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4946 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1470 u30 30),(R (R (R Z5499 u27 27) u91 91) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2695,Z6304,Z2695,Z2695⟩,⟨Z3775,(R Z7211 u75 75),Z3775,Z3775⟩⟩,⟨⟨Z559,(R (R (R Z5213 u27 27) u91 91) u107 107),Z559,Z559⟩,⟨Z1779,(R Z5665 u106 106),Z1779,Z1779⟩,⟨(R u121 Z2959 121),(R Z6592 u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4083 u106 106),(R (R Z7530 u28 28) u119 119),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z5325 u27 27) u90 90) u91 91),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R Z2161 u46 46),(R Z5778 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3234 u64 64),(R Z6817 u119 119),(R Z3234 u64 64),(R Z3234 u64 64)⟩,⟨(R Z4539 u117 117),(R (R Z7741 u28 28) u99 99),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5424 u27 27) u91 91),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5986,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3509,Z6978,Z3509,Z3509⟩,(R (R (R Z4807 u27 27) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4852 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1123 u94 94),(R (R Z5448 u27 27) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2576,(R Z6080 u101 101),Z2576,Z2576⟩,⟨Z3615,Z7060,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z305 7),(R Z4992 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1614,(R Z5562 u117 117),Z1614,Z1614⟩,⟨(R u62 Z2781 62),Z6408,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3831,(R Z7288 u75 75),Z3831,Z3831⟩⟩,⟨⟨Z653,(R Z5258 u106 106),Z653,Z653⟩,⟨(R u104 Z1857 104),(R Z5698 u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z3046 121),(R Z6721 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4275 u90 90) u106 106),(R Z7593 u28 28),(R (R Z4275 u90 90) u106 106),(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨(R u20 Z875 20),(R Z5362 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2252,(R Z5816 u107 107),Z2252,Z2252⟩,⟨Z3327,Z6854,Z3327,Z3327⟩,⟨(R Z4679 u117 117),(R Z7780 u99 99),(R Z4679 u117 117),(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1187 20),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2612,(R Z6172 u75 75),Z2612,Z2612⟩,⟨Z3663,(R Z7104 u111 111),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z422 65),Z5030,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1658 u94 94),(R (R Z5608 u106 106) u107 107),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u56 Z2885 56),(R Z6472 u101 101),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3875,(R (R Z7446 u28 28) u99 99),Z3875,Z3875⟩⟩,⟨⟨Z693,(R (R Z5281 u107 107) u117 117),Z693,Z693⟩,⟨Z1934,(R Z5728 u117 117),Z1934,Z1934⟩,⟨Z3120,(R Z6751 u75 75),Z3120,Z3120⟩,⟨(R (R Z4343 u27 27) u91 91),(R Z7644 u28 28),(R (R Z4343 u27 27) u91 91),(R (R Z4343 u27 27) u91 91)⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5382 u90 90) u107 107),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z5845,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3385,Z6887,Z3385,Z3385⟩,⟨(R Z4750 u76 76),(R Z7851 u119 119),(R Z4750 u76 76),(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4897 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5484 u27 27) u91 91) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u56 Z2672 56),Z6248,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3737,Z7168,Z3737,Z3737⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5199 u90 90) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1736,Z5636,Z1736,Z1736⟩,⟨(R u57 Z2945 57),(R Z6538 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4007 u76 76),(R Z7500 u119 119),(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩,⟨⟨Z758,(R Z5309 u117 117),Z758,Z758⟩,⟨Z2083,(R Z5761 u106 106),Z2083,Z2083⟩,⟨(R u126 Z3201 126),Z6794,(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨Z4443,(R Z7714 u99 99),Z4443,Z4443⟩⟩,⟨⟨Z1030,(R (R Z5404 u90 90) u117 117),Z1030,Z1030⟩,⟨(R u126 Z2390 126),(R Z5942 u111 111),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,Z6924,Z3446,Z3446⟩,(R (R Z4794 u76 76) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z4954 u27 27) u91 91),Z247,Z247⟩,⟨(R Z1495 u94 94),(R (R (R Z5505 u27 27) u91 91) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6328 u101 101),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3782,(R (R Z7220 u75 75) u99 99),Z3782,Z3782⟩⟩,⟨⟨Z599,(R (R Z5217 u27 27) u91 91),Z599,Z599⟩,⟨Z1818,(R Z5671 u106 106),Z1818,Z1818⟩,⟨(R u121 Z2963 121),(R (R Z6644 u99 99) u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4113,(R Z7548 u99 99),Z4113,Z4113⟩⟩,⟨⟨(R u1 Z814 1),(R Z5338 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2198,(R (R Z5785 u106 106) u117 117),Z2198,Z2198⟩,⟨(R Z3259 u119 119),(R Z6828 u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩,⟨(R Z4567 u106 106),(R Z7746 u28 28),(R Z4567 u106 106),(R Z4567 u106 106)⟩⟩,⟨⟨Z1079,(R (R Z5431 u27 27) u91 91),Z1079,Z1079⟩,⟨(R u104 Z2491 104),Z5996,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3530,(R Z6993 u28 28),Z3530,Z3530⟩,(R (R (R Z4812 u27 27) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4858 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1128 u94 94),(R (R Z5453 u27 27) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2585,Z6111,Z2585,Z2585⟩,⟨Z3620,Z7078,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z337 7),(R Z5013 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1637,Z5572,Z1637,Z1637⟩,⟨(R u62 Z2789 62),(R Z6412 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3854,Z7316,Z3854,Z3854⟩⟩,⟨⟨(R Z673 u30 30),Z5266,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u104 Z1862 104),Z5707,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z3092 u64 64),Z6733,(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨(R (R Z4299 u90 90) u117 117),Z7608,(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨Z881,(R Z5368 u90 90),Z881,Z881⟩,⟨Z2256,Z5821,Z2256,Z2256⟩,⟨Z3341,(R Z6865 u99 99),Z3341,Z3341⟩,⟨Z4731,(R Z7806 u101 101),Z4731,Z4731⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4877 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1196,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1196,Z1196⟩,⟨Z2623,(R Z6188 u75 75),Z2623,Z2623⟩,⟨Z3677,(R Z7128 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z450,Z5036,Z450,Z450⟩,⟨(R u1 Z1672 1),(R (R Z5613 u106 106) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6494 u28 28),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z3879,(R Z7461 u99 99),Z3879,Z3879⟩⟩,⟨⟨(R Z703 u94 94),Z5291,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5736,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6757 u75 75) u99 99),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R (R Z4363 u27 27) u91 91),Z7665,(R (R Z4363 u27 27) u91 91),(R (R Z4363 u27 27) u91 91)⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z5388 u90 90) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2316 u46 46),Z5852,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3412,(R Z6891 u28 28),Z3412,Z3412⟩,(R (R Z4774 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4927 u106 106),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5489 u27 27) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u56 Z2677 56),(R Z6268 u99 99),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3752,(R (R Z7192 u28 28) u75 75),Z3752,Z3752⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z5204 u90 90) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1754,Z5646,Z1754,Z1754⟩,⟨(R u121 Z2949 121),(R (R Z6560 u28 28) u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4023 u76 76),Z7518,(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩,⟨⟨Z774,(R (R (R Z5316 u27 27) u90 90) u91 91),Z774,Z774⟩,⟨(R u57 Z2100 57),(R Z5767 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3207 126),Z6802,(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4467,(R Z7729 u119 119),Z4467,Z4467⟩⟩,⟨⟨Z1044,(R Z5411 u90 90),Z1044,Z1044⟩,⟨Z2405,(R Z5964 u75 75),Z2405,Z2405⟩,⟨Z3455,Z6942,Z3455,Z3455⟩,(R (R (R Z4799 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨Z268,(R (R Z4961 u27 27) u91 91),Z268,Z268⟩,⟨Z1553,Z5516,Z1553,Z1553⟩,⟨Z2729,Z6350,Z2729,Z2729⟩,⟨Z3801,(R (R Z7238 u28 28) u75 75),Z3801,Z3801⟩⟩,⟨⟨Z621,Z5227,Z621,Z621⟩,⟨Z1826,(R (R Z5676 u107 107) u117 117),Z1826,Z1826⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6664 u101 101) u111 111),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4195 u27 27) u91 91),(R Z7563 u119 119),(R (R Z4195 u27 27) u91 91),(R (R Z4195 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z830 1),(R Z5345 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2210,(R Z5791 u107 107),Z2210,Z2210⟩,⟨(R u126 Z3291 126),Z6837,(R u126 Z3291 126),(R u126 Z3291 126)⟩,⟨(R Z4587 u106 106),(R (R (R Z7751 u28 28) u99 99) u111 111),(R Z4587 u106 106),(R Z4587 u106 106)⟩⟩,⟨⟨(R Z1098 u30 30),(R (R Z5435 u27 27) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u104 Z2498 104),(R Z6020 u111 111),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3564,(R Z7003 u101 101),Z3564,Z3564⟩,(R Z4832 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4862 u76 76) u106 106),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1141 7),(R (R Z5457 u27 27) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2598,Z6128,Z2598,Z2598⟩,⟨Z3642,(R Z7085 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z387,(R (R Z5017 u106 106) u117 117),Z387,Z387⟩,⟨Z1642,(R Z5577 u117 117),Z1642,Z1642⟩,⟨(R u126 Z2816 126),Z6436,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3861,(R (R Z7355 u28 28) u99 99),Z3861,Z3861⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5271 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1876,(R (R Z5713 u106 106) u117 117),Z1876,Z1876⟩,⟨Z3105,(R Z6738 u28 28),Z3105,Z3105⟩,⟨(R (R Z4319 u27 27) u91 91),(R Z7619 u101 101),(R (R Z4319 u27 27) u91 91),(R (R Z4319 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2260,(R Z5828 u117 117),Z2260,Z2260⟩,⟨Z3355,(R Z6878 u111 111),Z3355,Z3355⟩,⟨(R Z4740 u76 76),(R (R Z7821 u99 99) u101 101),(R Z4740 u76 76),(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4883 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R Z5475 u27 27) u91 91) u107 107),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R (R Z2660 u99 99) u119 119),(R Z6200 u75 75),(R (R Z2660 u99 99) u119 119),(R (R Z2660 u99 99) u119 119)⟩,⟨Z3712,(R (R Z7134 u28 28) u111 111),Z3712,Z3712⟩⟩,⟨⟨Z459,Z5046,Z459,Z459⟩,⟨Z1712,Z5625,Z1712,Z1712⟩,⟨(R u57 Z2936 57),(R Z6508 u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3883,(R Z7483 u111 111),Z3883,Z3883⟩⟩,⟨⟨(R u7 Z713 7),Z5296,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 Z1966 104),(R Z5743 u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6769 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R Z4387 u107 107),(R Z7689 u28 28),(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩,⟨⟨(R u20 Z980 20),(R Z5392 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z2342 u101 101) u111 111),(R Z5858 u117 117),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3424,Z6897,Z3424,Z3424⟩,(R (R Z4780 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z4937 u27 27) u90 90) u91 91),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1447,(R (R Z5494 u27 27) u91 91),Z1447,Z1447⟩,⟨(R u56 Z2683 56),Z6280,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3760,(R Z7202 u75 75),Z3760,Z3760⟩⟩,⟨⟨Z551,(R (R Z5209 u27 27) u91 91),Z551,Z551⟩,⟨(R Z1762 u106 106),Z5656,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2955 121),Z6572,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4059 u90 90),(R (R Z7524 u28 28) u99 99),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩,⟨⟨Z780,(R (R (R Z5320 u27 27) u90 90) u91 91),Z780,Z780⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5773 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3230,(R Z6808 u28 28),Z3230,Z3230⟩,⟨(R Z4519 u107 107),(R Z7737 u28 28),(R Z4519 u107 107),(R Z4519 u107 107)⟩⟩,⟨⟨Z1054,(R (R Z5419 u27 27) u91 91),Z1054,Z1054⟩,⟨Z2413,Z5976,Z2413,Z2413⟩,⟨Z3470,Z6960,Z3470,Z3470⟩,(R (R (R (R Z4803 u27 27) u76 76) u91 91) u106 106)⟩⟩,⟨⟨⟨Z290,Z4971,Z290,Z290⟩,⟨Z1568,Z5540,Z1568,Z1568⟩,⟨Z2740,Z6360,Z2740,Z2740⟩,⟨Z3808,(R (R Z7249 u28 28) u75 75),Z3808,Z3808⟩⟩,⟨⟨Z635,(R Z5238 u107 107),Z635,Z635⟩,⟨Z1833,(R Z5683 u117 117),Z1833,Z1833⟩,⟨Z3018,(R Z6712 u119 119),Z3018,Z3018⟩,⟨Z4227,(R Z7578 u28 28),Z4227,Z4227⟩⟩,⟨⟨(R u65 Z847 65),(R Z5351 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2244,(R (R Z5798 u107 107) u117 117),Z2244,Z2244⟩,⟨(R u126 Z3303 126),(R (R Z6841 u28 28) u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩,⟨(R Z4633 u117 117),(R (R Z7763 u28 28) u111 111),(R Z4633 u117 117),(R Z4633 u117 117)⟩⟩,⟨⟨Z1103,(R (R (R Z5439 u27 27) u91 91) u117 117),Z1103,Z1103⟩,⟨(R u57 Z2509 57),Z6032,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R Z7036 u119 119),Z3570,Z3570⟩,(R (R Z4840 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4848 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1115,(R (R (R Z5445 u27 27) u91 91) u107 107),Z1115,Z1115⟩,⟨(R u121 Z2542 121),Z6056,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,(R Z7049 u75 75),Z3595,Z3595⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4986,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u91 91),(R Z5557 u107 107),(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R (R Z1604 u79 79) u87 87) u91 91)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6400 u119 119),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3828,(R (R (R Z7256 u28 28) u75 75) u119 119),Z3828,Z3828⟩⟩,⟨⟨(R Z650 u69 69),Z5250,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1844 u40 40),Z5692,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z3030 57),Z6718,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R (R Z4255 u27 27) u90 90) u91 91),(R Z7589 u28 28),(R (R (R Z4255 u27 27) u90 90) u91 91),(R (R (R Z4255 u27 27) u90 90) u91 91)⟩⟩,⟨⟨Z864,(R Z5356 u90 90),Z864,Z864⟩,⟨Z2249,(R Z5810 u107 107),Z2249,Z2249⟩,⟨Z3321,(R (R Z6847 u28 28) u119 119),Z3321,Z3321⟩,⟨Z4665,(R (R Z7768 u28 28) u119 119),Z4665,Z4665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4868 u76 76) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1149 7),(R (R Z5463 u27 27) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2608,(R Z6148 u101 101),Z2608,Z2608⟩,⟨Z3653,Z7096,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z405 1),(R Z5023 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1654 u94 94),Z5600,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u56 Z2830 56),Z6460,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3868,(R Z7413 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z687,(R Z5277 u107 107),Z687,Z687⟩,⟨(R Z1897 u39 39),(R Z5723 u107 107),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z3117,Z6746,Z3117,Z3117⟩,⟨(R (R (R Z4331 u27 27) u91 91) u106 106),(R (R Z7631 u111 111) u119 119),(R (R (R Z4331 u27 27) u91 91) u106 106),(R (R (R Z4331 u27 27) u91 91) u106 106)⟩⟩,⟨⟨(R Z943 u27 27),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5839 u117 117),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3378,(R Z6884 u75 75),Z3378,Z3378⟩,⟨(R Z4746 u76 76),(R (R Z7842 u101 101) u119 119),(R Z4746 u76 76),(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4889 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1245 57),(R (R Z5481 u27 27) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u56 Z2667 56),Z6236,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3725,(R (R Z7155 u99 99) u111 111),Z3725,Z3725⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5196 u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1729,Z5632,Z1729,Z1729⟩,⟨(R u57 Z2942 57),(R Z6532 u119 119),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z3975 u76 76),(R Z7494 u99 99),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5303 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u126 Z3197 126),Z6789,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4419,(R (R Z7696 u28 28) u119 119),Z4419,Z4419⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z5399 u90 90) u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u126 Z2382 126),(R Z5871 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3439,(R Z6905 u75 75),Z3439,Z3439⟩,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4947 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1471 u30 30),(R (R Z5501 u27 27) u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2700,Z6308,Z2700,Z2700⟩,⟨Z3776,(R Z7213 u75 75),Z3776,Z3776⟩⟩,⟨⟨Z561,(R (R Z5214 u27 27) u91 91),Z561,Z561⟩,⟨(R Z1787 u39 39),(R Z5666 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 Z2960 121),Z6596,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4091,Z7535,Z4091,Z4091⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z5326 u27 27) u90 90) u91 91),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R Z2162 u46 46),(R (R Z5779 u106 106) u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3235 u64 64),Z6818,(R Z3235 u64 64),(R Z3235 u64 64)⟩,⟨Z4545,(R (R Z7742 u28 28) u101 101),Z4545,Z4545⟩⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z5426 u27 27) u91 91),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5988,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3512,(R Z6982 u28 28),Z3512,Z3512⟩,(R (R (R Z4808 u27 27) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4853 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1124 u94 94),(R (R Z5449 u27 27) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2581,(R Z6092 u111 111),Z2581,Z2581⟩,⟨Z3616,Z7064,Z3616,Z3616⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z5004,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5565,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6409 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3832,(R (R Z7292 u75 75) u119 119),Z3832,Z3832⟩⟩,⟨⟨Z654,Z5261,Z654,Z654⟩,⟨Z1859,Z5701,Z1859,Z1859⟩,⟨(R u121 Z3055 121),Z6729,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4279 u90 90) u107 107),(R (R Z7594 u28 28) u111 111),(R (R Z4279 u90 90) u107 107),(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5363 u90 90) u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2253,Z5817,Z2253,Z2253⟩,⟨Z3328,(R Z6856 u99 99),Z3328,Z3328⟩,⟨Z4691,Z7792,Z4691,Z4691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4874 u76 76) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u56 Z1191 56),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2613,(R Z6176 u75 75),Z2613,Z2613⟩,⟨Z3671,Z7105,Z3671,Z3671⟩⟩,⟨⟨(R Z436 u75 75),Z5031,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1659,(R Z5609 u106 106),Z1659,Z1659⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6484 u111 111),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3876,(R (R Z7450 u28 28) u111 111),Z3876,Z3876⟩⟩,⟨⟨(R Z699 u94 94),(R Z5283 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5732,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z3121,(R Z6753 u75 75),Z3121,Z3121⟩,⟨(R (R Z4351 u27 27) u91 91),(R (R Z7645 u28 28) u99 99),(R (R Z4351 u27 27) u91 91),(R (R Z4351 u27 27) u91 91)⟩⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R Z5383 u90 90) u107 107),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z2295,Z5846,Z2295,Z2295⟩,⟨Z3386,Z6888,Z3386,Z3386⟩,⟨(R (R Z4768 u76 76) u90 90),(R (R Z7852 u111 111) u119 119),(R (R Z4768 u76 76) u90 90),(R (R Z4768 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4900 u76 76) u117 117),Z141,Z141⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5486 u27 27) u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6252,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3738,(R Z7170 u111 111),Z3738,Z3738⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5200 u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1741,Z5637,Z1741,Z1741⟩,⟨(R u57 Z2946 57),(R (R Z6542 u28 28) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4011 u76 76) u106 106),Z7508,(R (R Z4011 u76 76) u106 106),(R (R Z4011 u76 76) u106 106)⟩⟩,⟨⟨Z768,Z5312,Z768,Z768⟩,⟨(R u57 Z2086 57),(R Z5762 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3202 126),Z6795,(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨Z4447,(R Z7716 u99 99),Z4447,Z4447⟩⟩,⟨⟨Z1032,(R Z5406 u90 90),Z1032,Z1032⟩,⟨(R u126 Z2394 126),(R Z5950 u119 119),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3447,(R Z6926 u101 101),Z3447,Z3447⟩,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨Z262,(R (R (R Z4956 u27 27) u91 91) u106 106),Z262,Z262⟩,⟨(R Z1496 u94 94),(R (R Z5508 u27 27) u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6336,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3783,(R Z7223 u75 75),Z3783,Z3783⟩⟩,⟨⟨Z606,(R (R (R Z5218 u27 27) u91 91) u117 117),Z606,Z606⟩,⟨Z1820,(R Z5672 u107 107),Z1820,Z1820⟩,⟨(R u121 Z2964 121),(R Z6648 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4115,(R Z7550 u99 99),Z4115,Z4115⟩⟩,⟨⟨(R u1 Z817 1),(R Z5340 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2200,(R Z5788 u106 106),Z2200,Z2200⟩,⟨(R Z3260 u111 111),(R Z6829 u28 28),(R Z3260 u111 111),(R Z3260 u111 111)⟩,⟨(R (R Z4575 u106 106) u117 117),(R (R Z7747 u28 28) u119 119),(R (R Z4575 u106 106) u117 117),(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨Z1082,(R (R Z5432 u27 27) u91 91),Z1082,Z1082⟩,⟨Z2493,(R Z6004 u99 99),Z2493,Z2493⟩,⟨Z3531,(R (R Z6994 u28 28) u99 99),Z3531,Z3531⟩,(R Z4818 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2586,Z6112,Z2586,Z2586⟩,⟨Z3632,Z7080,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z339 7),(R Z5014 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1638,(R Z5573 u117 117),Z1638,Z1638⟩,⟨(R u62 Z2790 62),Z6416,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3858,(R Z7322 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z5268 u106 106) u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u104 Z1863 104),(R Z5709 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6734,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R Z4307 u90 90),(R Z7614 u99 99),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩,⟨⟨Z882,(R (R Z5369 u90 90) u117 117),Z882,Z882⟩,⟨Z2257,Z5822,Z2257,Z2257⟩,⟨Z3351,(R Z6867 u99 99),Z3351,Z3351⟩,⟨(R Z4734 u76 76),(R Z7812 u111 111),(R Z4734 u76 76),(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4879 u76 76) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 Z1197 56),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2632,(R Z6192 u75 75),Z2632,Z2632⟩,⟨Z3707,(R Z7129 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z452,Z5037,Z452,Z452⟩,⟨(R u65 Z1694 65),(R Z5615 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6495 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3880,Z7466,Z3880,Z3880⟩⟩,⟨⟨(R Z704 u94 94),Z5292,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u104 Z1961 104),Z5737,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6760 u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨Z4371,(R Z7671 u99 99),Z4371,Z4371⟩⟩,⟨⟨(R u20 Z974 20),(R (R Z5389 u90 90) u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2318 u46 46),(R Z5853 u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3413,Z6892,Z3413,Z3413⟩,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨Z163,(R Z4933 u117 117),Z163,Z163⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5490 u27 27) u91 91) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u56 Z2678 56),(R Z6269 u101 101),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3754,(R Z7194 u75 75),Z3754,Z3754⟩⟩,⟨⟨Z547,(R Z5206 u90 90),Z547,Z547⟩,⟨Z1757,(R Z5648 u117 117),Z1757,Z1757⟩,⟨(R u121 Z2950 121),(R Z6562 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4035 u76 76) u117 117),Z7520,(R (R Z4035 u76 76) u117 117),(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨Z777,(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),Z777,Z777⟩,⟨(R u57 Z2102 57),(R Z5768 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6804,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩,⟨(R Z4499 u117 117),(R Z7732 u119 119),(R Z4499 u117 117),(R Z4499 u117 117)⟩⟩,⟨⟨Z1046,(R (R Z5413 u90 90) u117 117),Z1046,Z1046⟩,⟨Z2407,Z5968,Z2407,Z2407⟩,⟨Z3456,Z6946,Z3456,Z3456⟩,(R (R (R Z4800 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨Z269,(R (R (R Z4962 u27 27) u91 91) u117 117),Z269,Z269⟩,⟨Z1555,(R Z5517 u117 117),Z1555,Z1555⟩,⟨Z2731,Z6352,Z2731,Z2731⟩,⟨Z3803,(R Z7244 u75 75),Z3803,Z3803⟩⟩,⟨⟨Z623,Z5229,Z623,Z623⟩,⟨Z1827,(R Z5678 u107 107),Z1827,Z1827⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6672 u101 101) u119 119),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z4197,(R Z7564 u111 111),Z4197,Z4197⟩⟩,⟨⟨(R u65 Z840 65),(R Z5347 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2212,(R (R Z5792 u107 107) u117 117),Z2212,Z2212⟩,⟨(R u126 Z3293 126),(R Z6838 u119 119),(R u126 Z3293 126),(R u126 Z3293 126)⟩,⟨(R (R Z4607 u107 107) u117 117),(R (R Z7752 u28 28) u99 99),(R (R Z4607 u107 107) u117 117),(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨(R Z1100 u30 30),(R (R Z5436 u27 27) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2499,Z6024,Z2499,Z2499⟩,⟨Z3566,(R (R Z7024 u101 101) u111 111),Z3566,Z3566⟩,(R Z4833 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4863 u76 76) u106 106),Z35,Z35⟩,⟨(R u7 Z1143 7),(R (R Z5458 u27 27) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2599,(R Z6130 u28 28),Z2599,Z2599⟩,⟨Z3644,(R Z7088 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z389 1),(R Z5019 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1649,(R Z5582 u117 117),Z1649,Z1649⟩,⟨(R u126 Z2818 126),(R Z6440 u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3862,(R Z7360 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z679,(R Z5272 u106 106),Z679,Z679⟩,⟨Z1879,(R Z5715 u106 106),Z1879,Z1879⟩,⟨Z3106,Z6740,Z3106,Z3106⟩,⟨(R (R Z4321 u27 27) u91 91),(R Z7627 u111 111),(R (R Z4321 u27 27) u91 91),(R (R Z4321 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5374 u90 90) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2261,Z5831,Z2261,Z2261⟩,⟨Z3372,Z6879,Z3372,Z3372⟩,⟨(R (R Z4742 u76 76) u107 107),(R Z7828 u99 99),(R (R Z4742 u76 76) u107 107),(R (R Z4742 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4884 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z5476 u27 27) u91 91) u107 107),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R Z2661 u119 119),(R (R Z6212 u75 75) u101 101),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3713,(R Z7135 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z460,(R Z5047 u117 117),Z460,Z460⟩,⟨Z1717,Z5627,Z1717,Z1717⟩,⟨(R u57 Z2938 57),(R Z6512 u101 101),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3884,Z7484,Z3884,Z3884⟩⟩,⟨⟨(R u7 Z714 7),Z5297,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1968,(R Z5748 u117 117),Z1968,Z1968⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6779,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4391,(R (R Z7690 u28 28) u99 99),Z4391,Z4391⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z5393 u90 90) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z2345 u101 101) u111 111),(R Z5859 u117 117),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨Z3425,(R Z6898 u111 111),Z3425,Z3425⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4940 u90 90),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1459,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1459,Z1459⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6284 u111 111),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3762,(R Z7203 u75 75),Z3762,Z3762⟩⟩,⟨⟨Z553,(R (R Z5210 u27 27) u91 91),Z553,Z553⟩,⟨(R Z1763 u106 106),Z5661,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2956 121),(R Z6576 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4063 u27 27) u91 91),(R Z7527 u28 28),(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨Z782,(R (R (R Z5321 u27 27) u90 90) u91 91),Z782,Z782⟩,⟨Z2151,(R Z5774 u106 106),Z2151,Z2151⟩,⟨Z3231,(R Z6811 u99 99),Z3231,Z3231⟩,⟨Z4523,(R (R Z7738 u28 28) u111 111),Z4523,Z4523⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5421 u27 27) u91 91) u106 106),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2427 u39 39),Z5978,(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3471,(R Z6961 u28 28),Z3471,Z3471⟩,(R (R (R (R Z4804 u27 27) u76 76) u91 91) u107 107)⟩⟩,⟨⟨⟨Z291,(R Z4975 u117 117),Z291,Z291⟩,⟨Z1583,(R Z5543 u106 106),Z1583,Z1583⟩,⟨Z2741,(R Z6362 u28 28),Z2741,Z2741⟩,⟨Z3809,(R (R (R Z7250 u28 28) u75 75) u99 99),Z3809,Z3809⟩⟩,⟨⟨Z644,Z5239,Z644,Z644⟩,⟨Z1834,Z5685,Z1834,Z1834⟩,⟨(R u57 Z3019 57),Z6713,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4231,(R Z7581 u99 99),Z4231,Z4231⟩⟩,⟨⟨(R u65 Z849 65),(R Z5352 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2245,(R Z5800 u107 107),Z2245,Z2245⟩,⟨(R u126 Z3306 126),(R (R Z6842 u28 28) u101 101),(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨(R Z4635 u117 117),(R Z7764 u28 28),(R Z4635 u117 117),(R Z4635 u117 117)⟩⟩,⟨⟨Z1105,(R (R Z5441 u27 27) u91 91),Z1105,Z1105⟩,⟨(R u57 Z2512 57),Z6040,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,(R Z7038 u75 75),Z3589,Z3589⟩,(R Z4842 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4849 u76 76) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,(R (R Z5446 u27 27) u91 91),Z1118,Z1118⟩,⟨(R u121 Z2548 121),Z6060,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R (R Z7050 u75 75) u111 111),Z3596,Z3596⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4989,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5558 u107 107),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u62 Z2777 62),Z6404,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3829,(R Z7270 u75 75),Z3829,Z3829⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5254 u117 117),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u104 Z1855 104),(R Z5694 u117 117),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z3032 57),Z6719,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4263 u90 90),(R (R Z7590 u28 28) u99 99),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z5359 u90 90) u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z2250,(R (R Z5812 u107 107) u117 117),Z2250,Z2250⟩,⟨Z3323,Z6848,Z3323,Z3323⟩,⟨Z4667,(R Z7769 u99 99),Z4667,Z4667⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4869 u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),Z1182,Z1182⟩,⟨Z2610,(R Z6160 u111 111),Z2610,Z2610⟩,⟨Z3656,(R Z7097 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z418 65),(R Z5027 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1655 u94 94),Z5601,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2836,Z6464,Z2836,Z2836⟩,⟨Z3873,(R Z7444 u28 28),Z3873,Z3873⟩⟩,⟨⟨Z689,(R Z5279 u107 107),Z689,Z689⟩,⟨Z1924,(R Z5724 u107 107),Z1924,Z1924⟩,⟨Z3118,(R Z6749 u75 75),Z3118,Z3118⟩,⟨(R (R (R Z4335 u27 27) u91 91) u107 107),(R Z7632 u119 119),(R (R (R Z4335 u27 27) u91 91) u107 107),(R (R (R Z4335 u27 27) u91 91) u107 107)⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R Z5380 u90 90) u106 106),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z5842,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3382,Z6885,Z3382,Z3382⟩,⟨(R (R Z4747 u76 76) u117 117),(R Z7849 u111 111),(R (R Z4747 u76 76) u117 117),(R (R Z4747 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4890 u76 76) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5482 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2668,Z6240,Z2668,Z2668⟩,⟨Z3733,(R Z7156 u99 99),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z5197 u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1730,Z5633,Z1730,Z1730⟩,⟨(R u57 Z2943 57),(R Z6533 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z3983 u76 76),Z7497,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩,⟨⟨(R u7 Z723 7),Z5306,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z2067 104),(R (R Z5759 u106 106) u107 107),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3198 126),Z6791,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4427,(R Z7705 u99 99),Z4427,Z4427⟩⟩,⟨⟨Z1023,(R Z5401 u90 90),Z1023,Z1023⟩,⟨(R u126 Z2384 126),Z5906,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,(R Z6906 u75 75),Z3443,Z3443⟩,(R (R Z4791 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4950 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1472 u30 30),(R (R Z5502 u27 27) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2706,(R Z6310 u28 28),Z2706,Z2706⟩,⟨Z3778,(R Z7216 u75 75),Z3778,Z3778⟩⟩,⟨⟨Z564,(R (R Z5215 u27 27) u91 91),Z564,Z564⟩,⟨(R Z1788 u39 39),(R (R Z5668 u106 106) u117 117),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 Z2961 121),(R Z6600 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4095,Z7542,Z4095,Z4095⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5333 u90 90),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z2194,(R Z5782 u106 106),Z2194,Z2194⟩,⟨Z3244,(R Z6819 u28 28),Z3244,Z3244⟩,⟨Z4551,(R Z7744 u28 28),Z4551,Z4551⟩⟩,⟨⟨Z1076,(R (R (R Z5427 u27 27) u91 91) u117 117),Z1076,Z1076⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5990 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3519,Z6988,Z3519,Z3519⟩,(R (R (R (R Z4809 u27 27) u76 76) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4854 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5450 u27 27) u91 91) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2582,(R Z6100 u119 119),Z2582,Z2582⟩,⟨Z3618,(R Z7072 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z335 7),Z5010,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5568 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6410 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3833,Z7299,Z3833,Z3833⟩⟩,⟨⟨Z657,Z5262,Z657,Z657⟩,⟨Z1860,(R Z5703 u117 117),Z1860,Z1860⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6731 u75 75),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,⟨(R Z4283 u90 90),(R Z7595 u28 28),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩,⟨⟨(R u20 Z878 20),(R Z5365 u90 90),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z2254,Z5818,Z2254,Z2254⟩,⟨Z3335,Z6859,Z3335,Z3335⟩,⟨(R Z4715 u117 117),(R Z7799 u99 99),(R Z4715 u117 117),(R Z4715 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4875 u76 76) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1193 20),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2619,(R Z6180 u75 75),Z2619,Z2619⟩,⟨Z3674,Z7124,Z3674,Z3674⟩⟩,⟨⟨Z440,Z5034,Z440,Z440⟩,⟨(R u1 Z1663 1),(R Z5610 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6492 u119 119),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3877,(R Z7451 u28 28),Z3877,Z3877⟩⟩,⟨⟨(R Z701 u94 94),(R Z5284 u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5733,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z3123,(R (R Z6754 u28 28) u75 75),Z3123,Z3123⟩,⟨(R (R (R Z4353 u27 27) u91 91) u117 117),(R (R Z7649 u28 28) u111 111),(R (R (R Z4353 u27 27) u91 91) u117 117),(R (R (R Z4353 u27 27) u91 91) u117 117)⟩⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R Z5384 u90 90) u107 107),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z2310,(R Z5848 u117 117),Z2310,Z2310⟩,⟨Z3388,Z6889,Z3388,Z3388⟩,(R (R (R Z4769 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4921 u90 90),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1312 u28 28),(R (R Z5487 u27 27) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2674,(R Z6256 u28 28),Z2674,Z2674⟩,⟨Z3739,(R Z7172 u119 119),Z3739,Z3739⟩⟩,⟨⟨(R Z514 u27 27),(R Z5201 u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1744,Z5642,Z1744,Z1744⟩,⟨(R u57 Z2947 57),(R (R Z6548 u28 28) u101 101),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4015 u76 76) u107 107),(R Z7512 u28 28),(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩,⟨⟨Z770,(R (R (R Z5314 u27 27) u90 90) u91 91),Z770,Z770⟩,⟨(R u57 Z2089 57),(R (R Z5764 u106 106) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),(R Z6796 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4455 u117 117),(R Z7719 u101 101),(R Z4455 u117 117),(R Z4455 u117 117)⟩⟩,⟨⟨Z1038,(R Z5407 u90 90),Z1038,Z1038⟩,⟨Z2402,Z5956,Z2402,Z2402⟩,⟨Z3451,Z6928,Z3451,Z3451⟩,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨Z265,(R (R (R Z4957 u27 27) u91 91) u107 107),Z265,Z265⟩,⟨(R Z1497 u94 94),(R Z5512 u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6340 u111 111),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3787,(R Z7225 u75 75),Z3787,Z3787⟩⟩,⟨⟨Z609,(R (R Z5220 u27 27) u91 91),Z609,Z609⟩,⟨Z1821,(R Z5673 u107 107),Z1821,Z1821⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6652 u99 99) u119 119),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4119,(R Z7561 u111 111),Z4119,Z4119⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5342 u90 90) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2206,(R Z5789 u107 107),Z2206,Z2206⟩,⟨(R (R Z3261 u111 111) u119 119),(R Z6832 u99 99),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩,⟨(R Z4581 u106 106),(R (R (R Z7748 u28 28) u99 99) u101 101),(R Z4581 u106 106),(R Z4581 u106 106)⟩⟩,⟨⟨Z1088,(R (R (R Z5433 u27 27) u91 91) u106 106),Z1088,Z1088⟩,⟨(R u104 Z2495 104),(R Z6008 u101 101),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3534,(R (R Z6998 u28 28) u111 111),Z3534,Z3534⟩,(R Z4819 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4860 u76 76) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5455 u27 27) u91 91) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2587,Z6116,Z2587,Z2587⟩,⟨Z3633,Z7082,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z340 7),(R Z5015 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1639,Z5575,Z1639,Z1639⟩,⟨(R u62 Z2792 62),(R Z6424 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3859,(R Z7337 u101 101),Z3859,Z3859⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5269 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1864,(R Z5710 u106 106),Z1864,Z1864⟩,⟨(R (R Z3094 u28 28) u64 64),Z6735,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R Z4311 u90 90),(R (R Z7615 u99 99) u111 111),(R Z4311 u90 90),(R Z4311 u90 90)⟩⟩,⟨⟨Z897,(R Z5371 u90 90),Z897,Z897⟩,⟨Z2258,(R Z5824 u117 117),Z2258,Z2258⟩,⟨Z3352,(R Z6870 u101 101),Z3352,Z3352⟩,⟨(R (R (R Z4736 u27 27) u76 76) u91 91),Z7813,(R (R (R Z4736 u27 27) u76 76) u91 91),(R (R (R Z4736 u27 27) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4881 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z5473 u27 27) u91 91) u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2634,(R (R Z6194 u28 28) u75 75),Z2634,Z2634⟩,⟨Z3708,(R (R Z7130 u28 28) u99 99),Z3708,Z3708⟩⟩,⟨⟨Z453,Z5040,Z453,Z453⟩,⟨(R u65 Z1695 65),(R Z5616 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2933 57),Z6500,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3881,(R Z7470 u99 99),Z3881,Z3881⟩⟩,⟨⟨(R u7 Z707 7),Z5293,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z1962 104),(R Z5739 u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6762 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨Z4379,(R Z7674 u101 101),Z4379,Z4379⟩⟩,⟨⟨(R u20 Z976 20),(R Z5390 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2319 u46 46),Z5855,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3415,(R Z6894 u99 99),Z3415,Z3415⟩,(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z4935,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5492 u27 27) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6271 u101 101),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3756,(R Z7198 u75 75),Z3756,Z3756⟩⟩,⟨⟨Z548,(R Z5207 u90 90),Z548,Z548⟩,⟨(R Z1759 u106 106),(R Z5649 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2951 121),(R Z6563 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4043 u76 76),(R Z7521 u119 119),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨Z778,(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),Z778,Z778⟩,⟨(R u121 Z2126 121),(R (R Z5770 u106 106) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3211,(R Z6805 u119 119),Z3211,Z3211⟩,⟨Z4511,(R Z7733 u28 28),Z4511,Z4511⟩⟩,⟨⟨Z1047,(R (R Z5414 u90 90) u117 117),Z1047,Z1047⟩,⟨Z2408,Z5972,Z2408,Z2408⟩,⟨Z3458,Z6955,Z3458,Z3458⟩,(R (R (R Z4801 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨Z270,(R (R Z4964 u27 27) u91 91),Z270,Z270⟩,⟨Z1557,Z5519,Z1557,Z1557⟩,⟨Z2735,Z6356,Z2735,Z2735⟩,⟨Z3805,(R Z7246 u75 75),Z3805,Z3805⟩⟩,⟨⟨Z625,Z5233,Z625,Z625⟩,⟨Z1828,(R Z5679 u107 107),Z1828,Z1828⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6704 u111 111),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4211,(R Z7566 u119 119),Z4211,Z4211⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5348 u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2242,(R Z5796 u107 107),Z2242,Z2242⟩,⟨(R u126 Z3294 126),(R Z6839 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩,⟨(R Z4619 u107 107),(R (R (R Z7753 u28 28) u99 99) u119 119),(R Z4619 u107 107),(R Z4619 u107 107)⟩⟩,⟨⟨(R Z1101 u30 30),(R (R Z5437 u27 27) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 Z2500 104),(R Z6028 u119 119),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3568,(R (R Z7026 u101 101) u119 119),Z3568,Z3568⟩,(R Z4838 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R (R Z5459 u27 27) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2602,(R Z6131 u28 28),Z2602,Z2602⟩,⟨Z3645,Z7091,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z392 1),(R Z5020 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1650,(R Z5583 u117 117),Z1650,Z1650⟩,⟨(R (R Z2821 u117 117) u120 120),Z6444,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3863,(R Z7401 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z680,(R (R Z5273 u106 106) u117 117),Z680,Z680⟩,⟨Z1888,(R Z5716 u106 106),Z1888,Z1888⟩,⟨Z3107,(R Z6741 u99 99),Z3107,Z3107⟩,⟨(R (R Z4323 u27 27) u91 91),Z7628,(R (R Z4323 u27 27) u91 91),(R (R Z4323 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5375 u90 90) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2262,(R Z5833 u117 117),Z2262,Z2262⟩,⟨Z3373,(R Z6880 u119 119),Z3373,Z3373⟩,⟨(R Z4743 u76 76),(R (R Z7830 u99 99) u111 111),(R Z4743 u76 76),(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4885 u76 76) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),Z1235,Z1235⟩,⟨(R Z2663 u99 99),(R Z6220 u75 75),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3715,(R (R Z7136 u28 28) u119 119),Z3715,Z3715⟩⟩,⟨⟨Z461,Z5056,Z461,Z461⟩,⟨Z1723,(R Z5628 u117 117),Z1723,Z1723⟩,⟨(R u57 Z2939 57),Z6520,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3885,(R Z7488 u119 119),Z3885,Z3885⟩⟩,⟨⟨(R u7 Z716 7),Z5298,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1975 u101 101),Z5752,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6783 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨Z4399,(R Z7693 u28 28),Z4399,Z4399⟩⟩,⟨⟨(R u20 Z983 20),(R Z5395 u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2346 u101 101),(R Z5864 u117 117),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3427,Z6899,Z3427,Z3427⟩,(R Z4783 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z4943 u90 90) u107 107),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1461,(R (R Z5497 u27 27) u91 91),Z1461,Z1461⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6288,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3763,(R Z7204 u75 75),Z3763,Z3763⟩⟩,⟨⟨Z555,(R (R Z5211 u27 27) u91 91),Z555,Z555⟩,⟨(R Z1764 u106 106),(R (R Z5663 u106 106) u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 Z2957 121),(R Z6580 u101 101),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4071,(R (R Z7528 u28 28) u111 111),Z4071,Z4071⟩⟩,⟨⟨Z800,(R (R (R Z5322 u27 27) u90 90) u91 91),Z800,Z800⟩,⟨(R Z2157 u46 46),(R (R Z5775 u106 106) u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3232 u64 64),Z6814,(R Z3232 u64 64),(R Z3232 u64 64)⟩,⟨Z4527,(R Z7739 u28 28),Z4527,Z4527⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z5422 u27 27) u91 91) u107 107),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2454,Z5980,Z2454,Z2454⟩,⟨Z3472,Z6969,Z3472,Z3472⟩,(R (R (R Z4805 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨Z292,Z4977,Z292,Z292⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R Z5547 u106 106) u117 117),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨Z2743,Z6368,Z2743,Z2743⟩,⟨Z3823,(R (R Z7253 u28 28) u75 75),Z3823,Z3823⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5241,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1838,Z5686,Z1838,Z1838⟩,⟨(R u57 Z3020 57),Z6715,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4239 u117 117),Z7584,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5353 u90 90) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2246,(R (R Z5803 u107 107) u117 117),Z2246,Z2246⟩,⟨(R Z3315 u120 120),(R Z6844 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩,⟨Z4643,(R (R Z7765 u28 28) u119 119),Z4643,Z4643⟩⟩,⟨⟨Z1106,(R (R Z5442 u27 27) u91 91),Z1106,Z1106⟩,⟨(R u57 Z2518 57),Z6044,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,(R Z7039 u75 75),Z3591,Z3591⟩,(R Z4843 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4850 u76 76) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1121,(R (R Z5447 u27 27) u91 91),Z1121,Z1121⟩,⟨Z2560,Z6068,Z2560,Z2560⟩,⟨Z3613,(R Z7051 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4990,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1606,Z5561,Z1606,Z1606⟩,⟨(R u62 Z2780 62),Z6406,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,(R (R Z7287 u75 75) u111 111),Z3830,Z3830⟩⟩,⟨⟨Z652,Z5257,Z652,Z652⟩,⟨(R u104 Z1856 104),Z5696,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u121 Z3045 121),Z6720,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4271 u90 90),(R (R Z7591 u28 28) u101 101),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩,⟨⟨Z869,(R Z5361 u90 90),Z869,Z869⟩,⟨Z2251,(R (R Z5813 u107 107) u117 117),Z2251,Z2251⟩,⟨Z3325,(R Z6849 u99 99),Z3325,Z3325⟩,⟨Z4671,Z7774,Z4671,Z4671⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4870 u76 76) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1184,(R (R (R Z5465 u27 27) u91 91) u106 106),Z1184,Z1184⟩,⟨Z2611,(R Z6168 u119 119),Z2611,Z2611⟩,⟨Z3661,Z7103,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z421 65),Z5029,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1656 u94 94),Z5606,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2838,(R Z6468 u99 99),Z2838,Z2838⟩,⟨Z3874,(R Z7445 u28 28),Z3874,Z3874⟩⟩,⟨⟨Z691,(R Z5280 u107 107),Z691,Z691⟩,⟨Z1931,Z5727,Z1931,Z1931⟩,⟨Z3119,(R Z6750 u75 75),Z3119,Z3119⟩,⟨(R (R Z4339 u27 27) u91 91),Z7639,(R (R Z4339 u27 27) u91 91),(R (R Z4339 u27 27) u91 91)⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5381 u90 90) u106 106),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5843 u117 117),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3384,Z6886,Z3384,Z3384⟩,⟨(R Z4749 u76 76),(R (R Z7850 u111 111) u119 119),(R Z4749 u76 76),(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4894 u76 76) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5483 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u20 Z2670 20),Z6244,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3735,(R Z7167 u111 111),Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5198 u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1735,(R Z5634 u117 117),Z1735,Z1735⟩,⟨(R u57 Z2944 57),(R Z6536 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z3995 u76 76),Z7499,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5308 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R Z5760 u106 106) u107 107),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R u126 Z3200 126),Z6793,(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨(R Z4435 u107 107),Z7708,(R Z4435 u107 107),(R Z4435 u107 107)⟩⟩,⟨⟨Z1024,(R Z5402 u90 90),Z1024,Z1024⟩,⟨(R u126 Z2388 126),Z5918,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,Z6923,Z3445,Z3445⟩,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4951 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1487,(R (R (R Z5504 u27 27) u91 91) u117 117),Z1487,Z1487⟩,⟨(R (R Z2714 u84 84) u120 120),Z6316,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3780,(R (R Z7217 u28 28) u75 75),Z3780,Z3780⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z5216 u27 27) u91 91),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1791 u39 39),(R Z5670 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u121 Z2962 121),(R (R Z6632 u99 99) u101 101),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4107 u117 117),Z7544,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨Z811,(R (R Z5336 u90 90) u117 117),Z811,Z811⟩,⟨Z2196,(R (R Z5784 u106 106) u117 117),Z2196,Z2196⟩,⟨(R (R Z3258 u111 111) u119 119),Z6827,(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩,⟨(R (R Z4555 u106 106) u107 107),(R (R Z7745 u28 28) u111 111),(R (R Z4555 u106 106) u107 107),(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨Z1077,(R (R Z5429 u27 27) u91 91),Z1077,Z1077⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5992 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3524,Z6990,Z3524,Z3524⟩,(R (R (R Z4811 u27 27) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4857 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1127 u94 94),(R (R Z5452 u27 27) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2584,Z6108,Z2584,Z2584⟩,⟨Z3619,Z7074,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5012 u106 106) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5570,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6411 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3837,Z7303,Z3837,Z3837⟩⟩,⟨⟨Z663,(R Z5264 u117 117),Z663,Z663⟩,⟨(R u104 Z1861 104),(R Z5704 u117 117),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z3071,Z6732,Z3071,Z3071⟩,⟨(R Z4291 u90 90),(R (R Z7596 u28 28) u119 119),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩,⟨⟨(R u20 Z879 20),(R Z5366 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2255,(R Z5819 u117 117),Z2255,Z2255⟩,⟨Z3337,Z6861,Z3337,Z3337⟩,⟨(R Z4719 u117 117),(R Z7801 u99 99),(R Z4719 u117 117),(R Z4719 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4876 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2620,(R Z6184 u75 75),Z2620,Z2620⟩,⟨Z3675,Z7126,Z3675,Z3675⟩⟩,⟨⟨Z446,Z5035,Z446,Z446⟩,⟨(R u1 Z1666 1),(R Z5612 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z6493 u28 28),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3878,(R (R Z7452 u28 28) u119 119),Z3878,Z3878⟩⟩,⟨⟨(R Z702 u94 94),(R Z5288 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1949 u46 46),(R Z5734 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3124,(R Z6756 u75 75),Z3124,Z3124⟩,⟨(R (R (R Z4355 u27 27) u91 91) u117 117),(R Z7650 u28 28),(R (R (R Z4355 u27 27) u91 91) u117 117),(R (R (R Z4355 u27 27) u91 91) u117 117)⟩⟩,⟨⟨(R u20 Z971 20),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2313,(R Z5849 u117 117),Z2313,Z2313⟩,⟨Z3390,Z6890,Z3390,Z3390⟩,(R Z4773 u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4926,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5488 u27 27) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u20 Z2676 20),Z6260,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3741,(R Z7188 u75 75),Z3741,Z3741⟩⟩,⟨⟨Z515,(R Z5203 u90 90),Z515,Z515⟩,⟨Z1750,(R Z5643 u117 117),Z1750,Z1750⟩,⟨(R u57 Z2948 57),(R Z6554 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4019 u76 76),(R Z7515 u99 99),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩,⟨⟨Z771,(R (R (R Z5315 u27 27) u90 90) u91 91),Z771,Z771⟩,⟨(R u57 Z2095 57),(R Z5766 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),(R Z6799 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4463,(R Z7727 u111 111),Z4463,Z4463⟩⟩,⟨⟨Z1041,(R (R Z5408 u90 90) u117 117),Z1041,Z1041⟩,⟨Z2404,Z5960,Z2404,Z2404⟩,⟨Z3454,Z6938,Z3454,Z3454⟩,(R (R Z4798 u76 76) u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z4958 u27 27) u91 91),Z267,Z267⟩,⟨(R Z1498 u94 94),Z5513,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2722,(R Z6348 u119 119),Z2722,Z2722⟩,⟨Z3789,(R Z7227 u75 75),Z3789,Z3789⟩⟩,⟨⟨Z620,(R (R Z5221 u27 27) u91 91),Z620,Z620⟩,⟨Z1822,(R Z5674 u107 107),Z1822,Z1822⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6660 u101 101),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4191 u90 90),Z7562,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨(R u1 Z828 1),(R Z5344 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2207,(R Z5790 u107 107),Z2207,Z2207⟩,⟨(R (R Z3263 u111 111) u119 119),Z6835,(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩,⟨(R Z4583 u106 106),(R (R Z7750 u28 28) u99 99),(R Z4583 u106 106),(R Z4583 u106 106)⟩⟩,⟨⟨(R Z1097 u30 30),(R (R (R Z5434 u27 27) u91 91) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 Z2497 104),Z6016,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3563,(R Z6999 u28 28),Z3563,Z3563⟩,(R Z4830 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4861 u76 76) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R (R Z5456 u27 27) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2589,Z6124,Z2589,Z2589⟩,⟨Z3641,Z7084,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z342 7),(R Z5016 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1640,Z5576,Z1640,Z1640⟩,⟨(R u126 Z2815 126),(R Z6428 u101 101),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3860,(R Z7354 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5270 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1868 u99 99),(R Z5712 u106 106),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6737,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,⟨(R (R Z4315 u27 27) u91 91),(R Z7616 u99 99),(R (R Z4315 u27 27) u91 91),(R (R Z4315 u27 27) u91 91)⟩⟩,⟨⟨Z909,(R Z5372 u90 90),Z909,Z909⟩,⟨Z2259,Z5827,Z2259,Z2259⟩,⟨Z3353,(R Z6872 u101 101),Z3353,Z3353⟩,⟨(R Z4739 u76 76),(R Z7817 u119 119),(R Z4739 u76 76),(R Z4739 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4882 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R Z5474 u27 27) u91 91) u107 107),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2635,(R (R Z6196 u28 28) u75 75),Z2635,Z2635⟩,⟨Z3710,(R Z7133 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z456,(R Z5043 u117 117),Z456,Z456⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z5617 u107 107),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨(R u57 Z2935 57),Z6504,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3882,(R Z7472 u99 99),Z3882,Z3882⟩⟩,⟨⟨(R u7 Z710 7),(R Z5294 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1963 104),Z5741,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6764,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R Z4383 u106 106),(R Z7688 u28 28),(R Z4383 u106 106),(R Z4383 u106 106)⟩⟩,⟨⟨(R u20 Z977 20),(R Z5391 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z2320 u46 46),Z5856,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3422,(R Z6895 u101 101),Z3422,Z3422⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z4936,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5493 u27 27) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u20 Z2681 20),(R Z6272 u101 101),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3759,(R Z7200 u75 75),Z3759,Z3759⟩⟩,⟨⟨Z550,(R (R Z5208 u27 27) u91 91),Z550,Z550⟩,⟨(R Z1760 u106 106),(R Z5653 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2954 121),(R (R Z6568 u28 28) u119 119),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4055,(R Z7523 u28 28),Z4055,Z4055⟩⟩,⟨⟨Z779,(R (R (R Z5319 u27 27) u90 90) u91 91),Z779,Z779⟩,⟨(R u121 Z2128 121),(R Z5772 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3229,Z6807,Z3229,Z3229⟩,⟨(R Z4515 u106 106),(R (R Z7734 u28 28) u99 99),(R Z4515 u106 106),(R Z4515 u106 106)⟩⟩,⟨⟨Z1049,(R Z5417 u90 90),Z1049,Z1049⟩,⟨Z2411,Z5974,Z2411,Z2411⟩,⟨Z3469,Z6957,Z3469,Z3469⟩,(R (R (R Z4802 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨Z272,Z4968,Z272,Z272⟩,⟨Z1562,Z5520,Z1562,Z1562⟩,⟨Z2738,Z6358,Z2738,Z2738⟩,⟨Z3806,(R (R Z7248 u28 28) u75 75),Z3806,Z3806⟩⟩,⟨⟨Z631,(R Z5237 u106 106),Z631,Z631⟩,⟨Z1832,Z5680,Z1832,Z1832⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6708 u111 111) u119 119),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4219 u107 107),(R Z7568 u28 28),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5350 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2243,(R Z5797 u107 107),Z2243,Z2243⟩,⟨(R u126 Z3302 126),(R Z6840 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨Z4627,(R (R (R Z7756 u28 28) u101 101) u111 111),Z4627,Z4627⟩⟩,⟨⟨(R Z1102 u30 30),(R (R Z5438 u27 27) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2503 u111 111),Z6030,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3569,(R Z7031 u111 111),Z3569,Z3569⟩,(R (R Z4839 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4866 u76 76) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5460 u27 27) u91 91) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2605,(R Z6132 u28 28),Z2605,Z2605⟩,⟨Z3647,(R Z7092 u111 111),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z398 1),(R Z5021 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1651,Z5586,Z1651,Z1651⟩,⟨(R u56 Z2826 56),(R Z6448 u119 119),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3864,Z7407,Z3864,Z3864⟩⟩,⟨⟨Z682,(R Z5275 u106 106),Z682,Z682⟩,⟨(R Z1893 u39 39),(R Z5717 u107 107),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z3114,Z6744,Z3114,Z3114⟩,⟨(R (R Z4325 u27 27) u91 91),(R Z7629 u119 119),(R (R Z4325 u27 27) u91 91),(R (R Z4325 u27 27) u91 91)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5376 u90 90) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2264,(R Z5834 u117 117),Z2264,Z2264⟩,⟨Z3375,(R Z6881 u111 111),Z3375,Z3375⟩,⟨(R Z4744 u76 76),(R (R (R Z7831 u99 99) u111 111) u119 119),(R Z4744 u76 76),(R Z4744 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4887 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5479 u27 27) u91 91) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2665 u99 99) u119 119),(R (R Z6224 u75 75) u111 111),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3719,Z7148,Z3719,Z3719⟩⟩,⟨⟨Z462,(R (R (R Z5193 u27 27) u90 90) u91 91),Z462,Z462⟩,⟨Z1724,Z5630,Z1724,Z1724⟩,⟨(R u57 Z2940 57),(R Z6524 u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3886,Z7490,Z3886,Z3886⟩⟩,⟨⟨(R u7 Z719 7),(R Z5299 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5754 u106 106) u107 107),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6785,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨(R Z4407 u117 117),(R (R Z7694 u28 28) u111 111),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩,⟨⟨(R u20 Z986 20),(R Z5396 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z5865 u117 117),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3430,(R Z6900 u119 119),Z3430,Z3430⟩,(R (R (R (R Z4784 u27 27) u76 76) u90 90) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4944 u90 90),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1469 u30 30),(R (R Z5498 u27 27) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2694,(R Z6292 u119 119),Z2694,Z2694⟩,⟨Z3764,(R (R Z7205 u28 28) u75 75),Z3764,Z3764⟩⟩,⟨⟨Z557,(R (R (R Z5212 u27 27) u91 91) u106 106),Z557,Z557⟩,⟨Z1773,(R Z5664 u106 106),Z1773,Z1773⟩,⟨(R u121 Z2958 121),Z6588,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4079,(R Z7529 u28 28),Z4079,Z4079⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R Z2159 u46 46),(R Z5777 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3233 u64 64),Z6816,(R Z3233 u64 64),(R Z3233 u64 64)⟩,⟨Z4531,(R (R Z7740 u28 28) u119 119),Z4531,Z4531⟩⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5423 u27 27) u91 91),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2461,Z5984,Z2461,Z2461⟩,⟨Z3501,(R Z6976 u101 101),Z3501,Z3501⟩,(R (R (R Z4806 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨Z293,Z4983,Z293,Z293⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z5549 u106 106),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨Z2744,(R Z6376 u99 99),Z2744,Z2744⟩,⟨Z3826,(R (R (R Z7254 u28 28) u75 75) u111 111),Z3826,Z3826⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5242,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1839 u40 40),(R Z5689 u117 117),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z3021 57),Z6716,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4245,Z7586,Z4245,Z4245⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5354 u90 90) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2247,(R Z5806 u107 107),Z2247,Z2247⟩,⟨Z3317,(R (R Z6845 u28 28) u111 111),Z3317,Z3317⟩,⟨Z4647,(R (R Z7766 u28 28) u111 111),Z4647,Z4647⟩⟩,⟨⟨Z1108,(R (R Z5443 u27 27) u91 91),Z1108,Z1108⟩,⟨(R u121 Z2535 121),Z6048,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,(R Z7040 u75 75),Z3593,Z3593⟩,(R (R Z4845 u76 76) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24361 ok24361)
