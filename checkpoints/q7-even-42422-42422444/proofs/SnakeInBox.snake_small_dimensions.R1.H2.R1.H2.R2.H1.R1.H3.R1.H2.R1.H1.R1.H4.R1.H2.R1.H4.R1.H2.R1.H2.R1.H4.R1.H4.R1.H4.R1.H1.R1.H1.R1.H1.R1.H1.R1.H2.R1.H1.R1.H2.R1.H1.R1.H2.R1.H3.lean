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
private def s25738 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9060384792) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 900805693018800156) (lf 2617548835) (lf 2617548835)) (node (lf 128106595131529) (lf 9371981940512506298464) (lf 128106595131529) (lf 128106595131529)) (node (lf 958547) (lf 1044936278686892054) (lf 958547) (lf 958547))) (node (node (lf 221195) (lf 15033171979) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 8486511174787770613804) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586579) (lf 8560009900915381501960) (lf 6107586579) (lf 6107586579)) (node (lf 1148553160883421374) (lf 855785095410728998) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12013707411) (lf 1117015862219309152) (lf 12013707411) (lf 12013707411)) (node (lf 16644571321) (lf 119859653066816) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424395685918) (lf 8191020978444014092300) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3375405)) (node (node (lf 18143888236565) (lf 1008916274136809496) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 8486529196882861523002) (lf 15235342531) (lf 15235342531)) (node (lf 7047274597) (lf 6493992585651732906004) (lf 7047274597) (lf 7047274597)) (lf 3408225))) (node (node (node (lf 1204363) (lf 85771235786780) (lf 1204363) (lf 1204363)) (node (lf 3557138469) (lf 8412697168098940895260) (lf 3557138469) (lf 3557138469)) (node (lf 927853687049044106) (lf 5903588682303826657288) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 6493992592248802672672) (lf 1728691) (lf 1728691))) (node (node (lf 7526974222789667537028) (lf 102263641784378) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 15301640244) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 7969741112153366380552) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 8560289140584953397286) (lf 3244301) (lf 3244301))) (node (node (lf 83417800140907063963435012) (lf 85767544340504) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1581229) (lf 126457528238156) (lf 1581229) (lf 1581229)) (node (lf 193520556769312) (lf 8191048000041778364428) (lf 193520556769312) (lf 193520556769312)) (lf 3162431)) (node (node (lf 10805813397) (lf 123151745466392) (lf 10805813397) (lf 10805813397)) (node (lf 125907571875973) (lf 9150593972437638709312) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608659657) (lf 7969786154746709934100) (lf 128108608659657) (lf 128108608659657)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 1144008871808237612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 7231790284410349322248) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 972878685319921696) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 1116998268757737483) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 125351037141044) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769417) (lf 972878683709308936) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 7969903263730184568880) (lf 3277079) (lf 3277079))) (node (node (lf 86871553228934) (lf 109955995041816) (lf 86871553228934) (lf 86871553228934)) (node (lf 864796144299262110) (lf 16643981398) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 107598678058756990325784612) (lf 7969786150348663422988) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3260743)) (node (node (lf 10805829783) (lf 8412490002516081475612) (lf 10805829783) (lf 10805829783)) (node (lf 8486430125394151096454) (lf 1035940071327055948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742765) (lf 8560181044298291658772) (lf 7315742765) (lf 7315742765)) (lf 3539321))) (node (node (node (lf 1122439) (lf 139646432870411) (lf 1122439) (lf 1122439)) (node (lf 25841543503907) (lf 8412580083304722071596) (lf 25841543503907) (lf 25841543503907)) (node (lf 15101190349) (lf 7969669054559328321544) (lf 15101190349) (lf 15101190349)) (node (lf 1007707) (lf 7231916400593078714404) (lf 1007707) (lf 1007707))) (node (node (lf 9731940489) (lf 136348770959444) (lf 9731940489) (lf 9731940489)) (node (lf 105564995961004) (lf 1144039658134208564) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765696389844703002650) (lf 8560262102494514708488) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178785) (lf 1044946176573243466) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 15435874328) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 15435907174) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777123) (lf 828747003763834900) (lf 131407277777123) (lf 131407277777123)) (lf 3539285)) (node (node (lf 87045020344130017658339344) (lf 119857237147676) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12101532535098123534344) (lf 1144050653250650196) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 139654017630414) (lf 6272631657866327261206) (lf 139654017630414) (lf 139654017630414)) (lf 9059893259)))) (node (node (node (node (lf 548883) (lf 125353386082328) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 85767679016988) (lf 3422871587) (lf 3422871587)) (node (lf 128107668906121) (lf 1144039658134257764) (lf 128107668906121) (lf 128107668906121)) (node (lf 1007715) (lf 7969885235038023893014) (lf 1007715) (lf 1007715))) (node (node (lf 1269899) (lf 15436177510) (lf 1269899) (lf 1269899)) (node (lf 11068262641749675245580) (lf 1026915280154820652) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48933972254741) (lf 828752500516749320) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 972878685722574886) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 1117018061242564708) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 136352327729216) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862815) (lf 6124994649384040972300) (lf 140202833862815) (lf 140202833862815)) (lf 3375413)) (node (node (lf 10477894764999764770828) (lf 112155823800344) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 42336097181763) (lf 8412616123096857378880) (lf 42336097181763) (lf 42336097181763)) (node (lf 7047274569) (lf 8191093040436098662420) (lf 7047274569) (lf 7047274569)) (lf 3539297))) (node (node (node (lf 1597587) (lf 1116978477548142599) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 8486511165991677591580) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 6493884492663606050824) (lf 1679437) (lf 1679437)) (node (lf 958549) (lf 7231871362397781671968) (lf 958549) (lf 958549))) (node (node (lf 253969) (lf 102261695397899) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 17046683700) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 6494019600652427411464) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 7969903260431649685546) (lf 3162383) (lf 3162383))) (node (node (lf 85771907383428) (lf 1035913683047514136) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564735) (lf 14630469716) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 7231844329804901122060) (lf 15101272225) (lf 15101272225)) (lf 3408193)) (node (node (lf 1302559) (lf 139646433148952) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1026930672914825288) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542600) (lf 891813891221798932) (lf 128108541542600) (lf 128108541542600)) (lf 3408241))) (node (node (node (lf 13221568645) (lf 1138740) (lf 13221568645) (lf 13221568645)) (node (lf 3288653861) (lf 11543412780) (lf 3288653861) (lf 3288653861)) (node (lf 7449731143) (lf 8191020976244990836744) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988130267224) (lf 7305793446681575456800) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695879) (lf 109960491614280) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 119852807929908) (lf 16040583343) (lf 16040583343)) (node (lf 103971162662587912732344344) (lf 7305766411889671651336) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3424537) (lf 882809992917844030) (lf 3424537) (lf 3424537))) (node (node (lf 18143619768341) (lf 125351036878872) (lf 18143619768341) (lf 18143619768341)) (node (lf 1144019871287591070) (lf 126458467762266) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 128108474179749) (lf 8560199054298754662412) (lf 128108474179749) (lf 128108474179749)) (lf 3457353)) (node (node (lf 12819095707) (lf 900805692213329948) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 123151745466452) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 8560289130689348747284) (lf 7315693645) (lf 7315693645)) (lf 3391869))) (node (node (node (lf 1122313) (lf 12886007872) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 900814489246040108) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101141137) (lf 6125012661583527231496) (lf 15101141137) (lf 15101141137)) (node (lf 2089087) (lf 8560081973902582349860) (lf 2089087) (lf 2089087))) (node (node (lf 10805715081) (lf 123154362794070) (lf 10805715081) (lf 10805715081)) (node (lf 105564995944592) (lf 109963645616186) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610245001371) (lf 5682263784414951669772) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 1071978769453793374) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 864793387331960856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288670369) (lf 17046683754) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805324288199) (lf 8559982885914686996500) (lf 135805324288199) (lf 135805324288199)) (lf 3277145)) (node (node (lf 123705863954589) (lf 10469851164) (lf 123705863954589) (lf 123705863954589)) (node (lf 128106595147973) (lf 1117015860944044118) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712428351662) (lf 828753600967917590) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 85771235328024)))) (node (node (node (node (lf 1138821) (lf 85770967089180) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 1035913683047972892) (lf 11476983971) (lf 11476983971)) (node (lf 58829174317131) (lf 101166210834470) (lf 58829174317131) (lf 58829174317131)) (node (lf 811059) (lf 7231844337501482516506) (lf 811059) (lf 811059))) (node (node (lf 42333143965709) (lf 1138794) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390292645) (lf 9372062976718496792620) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308436063486509076) (lf 8560027915313891016712) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3383707) (lf 7305793449980110340134) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 1144050653854679160) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 119860189937736) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9371954918371161129118) (lf 6272586616372495335436) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3506485)) (node (node (lf 1279039888305586188) (lf 5772050456) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042086981) (lf 1116998268757901376) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258185) (lf 7305658332095684329492) (lf 7047258185) (lf 7047258185)) (lf 3457381))) (node (node (node (lf 1409359877) (lf 11543085067) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 9372062967922403770396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495254455082893324) (lf 8559919828922833928200) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8121147495) (lf 7305676353091263610912) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 105562176651328) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 981890277923356724) (lf 4228243495) (lf 4228243495)) (node (lf 48934106505241) (lf 828759097586614280) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293455) (lf 972878686393663536) (lf 3293455) (lf 3293455))) (node (node (lf 10470203524) (lf 11543085080) (lf 10470203524) (lf 10470203524)) (node (lf 11732417495893935505438) (lf 868436) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181492323) (lf 6494001588452941152268) (lf 7181492323) (lf 7181492323)) (lf 3522881)) (node (node (lf 6375612447) (lf 1035951066443415576) (lf 6375612447) (lf 6375612447)) (node (lf 47834058006599) (lf 1008916274136924232) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076604459) (lf 7305766418486741418004) (lf 61030076604459) (lf 61030076604459)) (lf 3539313))) (node (node (node (lf 11074183301) (lf 5637570571) (lf 11074183301) (lf 11074183301)) (node (lf 7046832167) (lf 126455380754476) (lf 7046832167) (lf 7046832167)) (node (lf 1827023) (lf 5903633718300100444168) (lf 1827023) (lf 1827023)) (node (lf 136904835801273) (lf 8191327234213792120864) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7600842271574581133446) (lf 9060401236) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477615) (lf 139646433148980) (lf 4362477615) (lf 4362477615)) (node (lf 15034163400) (lf 8191237149027105013768) (lf 15034163400) (lf 15034163400)) (node (lf 3244315) (lf 1044939579503476798) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233367) (lf 12885426200) (lf 48930482233367) (lf 48930482233367)) (node (lf 175926223028272) (lf 125359358771296) (lf 175926223028272) (lf 175926223028272)) (node (lf 125909249589412) (lf 6493929535256949604372) (lf 125909249589412) (lf 125909249589412)) (lf 3260747)) (node (node (lf 14966841503) (lf 1026906483658752028) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745223) (lf 1026940568519524436) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449960551) (lf 6493974572352735019030) (lf 7449960551) (lf 7449960551)) (lf 3506557))) (node (node (node (lf 79174032212100) (lf 688139) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884532267570048622602) (lf 1026915279752036396) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123159128408208) (lf 7305604282303086018568) (lf 123159128408208) (lf 123159128408208)) (node (lf 14093884496544902398014) (lf 1044936279626416164) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1319057) (lf 136348770959446) (lf 1319057) (lf 1319057)) (node (lf 3557187603) (lf 123157785346106) (lf 3557187603) (lf 3557187603)) (node (lf 120410617757850) (lf 6272559594774731063308) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408169) (lf 8191327255104513048646) (lf 3408169) (lf 3408169))) (node (node (lf 120409073901723) (lf 900825483422728216) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 8412616119798322495546) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 828750302298767380) (lf 135805726941383) (lf 135805726941383)) (lf 3473755)) (node (node (lf 123708011454609) (lf 8486340029205837201436) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490512009) (lf 1144050653250650198) (lf 13490512009) (lf 13490512009)) (node (lf 7315726385) (lf 828759098526138390) (lf 7315726385) (lf 7315726385)) (lf 9328558104)))) (node (node (node (node (lf 1138823) (lf 10469212171) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 981870486714236956) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 118759604838488) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 828753601236353050) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 17046757502) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 688180) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 7010510420318724866056) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 8191246172719034187814) (lf 3260681) (lf 3260681))) (node (node (lf 46731190542357) (lf 837755296490422296) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 13422641224) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018337) (lf 7231817308207136849932) (lf 53332690018337) (lf 53332690018337)) (lf 3440955)) (node (node (lf 86322065875085) (lf 126450682986520) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115943859833552900) (lf 981890278997311552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8121032777) (lf 6494019607249497178132) (lf 8121032777) (lf 8121032777)) (lf 3441003))) (node (node (node (lf 2483134469) (lf 94567060389932) (lf 2483134469) (lf 2483134469)) (node (lf 3154436131) (lf 94563771777068) (lf 3154436131) (lf 3154436131)) (node (lf 112713566560397) (lf 6051198663690790535176) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 7969786161343779700768) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 1008911878707740736) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 112155958018100) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332377) (lf 8560081958509419560968) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227925) (lf 7969876242132420296752) (lf 3227925) (lf 3227925))) (node (node (lf 84023517438318590189256710) (lf 981879282806915096) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200686117039) (lf 15033172054) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876069) (lf 7453250294686092181516) (lf 1876069) (lf 1876069)) (lf 3227973)) (node (node (lf 4228112407) (lf 774704901304713244) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 9150566955237920948296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288167125515646877738) (lf 8191237155624174780436) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408249))) (node (node (node (lf 73735) (lf 126452897726516) (lf 73735) (lf 73735)) (node (lf 7046733833) (lf 8412553061706957799468) (lf 7046733833) (lf 7046733833)) (node (lf 16040714443) (lf 828744803935240200) (lf 16040714443) (lf 16040714443)) (node (lf 1121531562716496056) (lf 7969741127546529169444) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3288473613) (lf 126452897726548) (lf 3288473613) (lf 3288473613)) (node (lf 4362477613) (lf 1026943867054456884) (lf 4362477613) (lf 4362477613)) (node (lf 1794139) (lf 8560181037701221892104) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 972886383511928902) (lf 3375389) (lf 3375389))) (node (node (lf 48929945329673) (lf 704536) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575609) (lf 126459138850916) (lf 12953575609) (lf 12953575609)) (node (lf 61029942616103) (lf 7969669061156398088212) (lf 61029942616103) (lf 61029942616103)) (lf 3391829)) (node (node (lf 53328528777241) (lf 102265050841116) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166948361) (lf 1035953265466703956) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833839) (lf 7969714098252183502870) (lf 61030076833839) (lf 61030076833839)) (lf 3408255))) (node (node (node (lf 109960827576454) (lf 1138774) (lf 109960827576454) (lf 109960827576454)) (node (lf 837765199679471754) (lf 1026915279752052780) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5839167571) (lf 828750301493461000) (lf 5839167571) (lf 5839167571)) (node (lf 140204243271902) (lf 828759099599880230) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1812111379) (lf 1117012563684425818) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 136351925076026) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701915) (lf 7231790286609372577804) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 8560289168072744091736) (lf 3195179) (lf 3195179))) (node (node (lf 8043618172539944263818) (lf 1035933474257109016) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161584323) (lf 1116994970223018042) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 8560009907512451268628) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244383)) (node (node (lf 8265006124671624773776) (lf 8043645193033766928412) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14564270277) (lf 1117012562409242714) (lf 14564270277) (lf 14564270277)) (node (lf 202317522337840) (lf 882806692101259286) (lf 202317522337840) (lf 202317522337840)) (lf 102258473893899))))) (node (node (node (node (node (lf 155659) (lf 9328820248) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 900805693153017884) (lf 2885984291) (lf 2885984291)) (node (lf 15638143177) (lf 1117015860944126048) (lf 15638143177) (lf 15638143177)) (node (lf 974947) (lf 1071957876451164182) (lf 974947) (lf 974947))) (node (node (lf 352267) (lf 15301927012) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 1008900881645305900) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 6125057697579801018376) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 882806693175001126) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 1144037459715145824) (lf 14161191059) (lf 14161191059)) (node (lf 2031801) (lf 125357211287616) (lf 2031801) (lf 2031801)) (node (lf 105785658223678075989245982) (lf 8559955859918876213260) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3440941)) (node (node (lf 18143888236557) (lf 109958276907032) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 9371972912422530613306) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 828752501322055700) (lf 57731273498697) (lf 57731273498697)) (lf 3440993))) (node (node (node (lf 1335435) (lf 85770967367708) (lf 1335435) (lf 1335435)) (node (lf 6778363941) (lf 8486484144393913319452) (lf 6778363941) (lf 6778363941)) (node (lf 981897982156300426) (lf 6051162634893771505672) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 135255098540210) (lf 7305649331493499338784) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7527046280383705464964) (lf 102260353220619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 15435874356) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603593) (lf 8191102041038283653128) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 8781650069469870669862) (lf 3260685) (lf 3260685))) (node (node (lf 83418980732527781374738436) (lf 85767678558232) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581213) (lf 13691076684) (lf 1581213) (lf 1581213)) (node (lf 15101321433) (lf 8559982881516640485388) (lf 15101321433) (lf 15101321433)) (lf 3277119)) (node (node (lf 10805813389) (lf 126450683002904) (lf 10805813389) (lf 10805813389)) (node (lf 125907840311429) (lf 9371981922920320254016) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835915977) (lf 8560081965106489327636) (lf 136904835915977) (lf 136904835915977)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 1144008871808172043) (lf 9463472261) (lf 9463472261)) (node (lf 126455045701766) (lf 102266124582956) (lf 126455045701766) (lf 126455045701766)) (node (lf 6375989323) (lf 7305577260705321746440) (lf 6375989323) (lf 6375989323)) (node (lf 13872496543863466164312) (lf 999900283084193824) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695883) (lf 1144019866924613643) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 126450682986548) (lf 16040452267) (lf 16040452267)) (node (lf 53332287234073) (lf 999900281473581064) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293463) (lf 8560199074089963962416) (lf 3293463) (lf 3293463))) (node (node (lf 10134634630) (lf 5637570584) (lf 10134634630) (lf 10134634630)) (node (lf 1144019871287689390) (lf 17046683734) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 107598678076773038304034852) (lf 8560081960708442816524) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3293511)) (node (node (lf 12819112095) (lf 774704904928591900) (lf 12819112095) (lf 12819112095)) (node (lf 1035937878814244998) (lf 8412724216084984234060) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893029) (lf 8560199058696801173524) (lf 893029) (lf 893029)) (lf 3187075))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 8486367059599694495788) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101190345) (lf 8191029983444245594120) (lf 15101190345) (lf 15101190345)) (node (lf 1007675) (lf 7305703376888051138596) (lf 1007675) (lf 1007675))) (node (node (lf 10805715085) (lf 139647037456468) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 1144040757645852724) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765696389844702937114) (lf 8781623031379431981064) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211553) (lf 999917876880851032) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 868376) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526449) (lf 136354877866086) (lf 12953526449) (lf 12953526449)) (node (lf 128108608643239) (lf 7231817312605183361044) (lf 128108608643239) (lf 128108608643239)) (lf 3424599)) (node (node (lf 87046200935750735069642768) (lf 123155772080156) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12101532535098123517960) (lf 1035947767908483158) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 139654017630382) (lf 6493992586751244533782) (lf 139654017630382) (lf 139654017630382)) (lf 85771235328007)))) (node (node (node (node (lf 548899) (lf 126452897726488) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 981870486714220572) (lf 6644097059) (lf 6644097059)) (node (lf 8560262138234951729288) (lf 101165002874900) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1007699) (lf 8191327228716233981974) (lf 1007699) (lf 1007699))) (node (node (lf 1400971) (lf 868359) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786292772) (lf 9150611975841031946284) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308436063486623812) (lf 7305649318299359805448) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3318163) (lf 999900283486847014) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 126453166194790) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 139650862661696) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202699612367) (lf 6272568601973985820684) (lf 140202699612367) (lf 140202699612367)) (lf 3391797)) (node (node (lf 1279039888305635348) (lf 112155958018072) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412161093) (lf 9150503900445091135552) (lf 46734412161093) (lf 46734412161093)) (node (lf 860263) (lf 8560027921910960783380) (lf 860263) (lf 860263)) (lf 3375461))) (node (node (node (lf 1597603) (lf 1116978477548142603) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 1008892085552283676) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 828739306377019400) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 7305658338692754096160) (lf 958517) (lf 958517))) (node (node (lf 385041) (lf 1116994970222804999) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 900822184887795764) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 828755799051681800) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211535) (lf 855785096081817648) (lf 3211535) (lf 3211535))) (node (node (lf 10470203538) (lf 85769020735512) (lf 10470203538) (lf 10470203538)) (node (lf 35738356244527) (lf 15033172052) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709958062240) (lf 7305631306099873546252) (lf 123709958062240) (lf 123709958062240)) (lf 3440961)) (node (node (lf 2214846491) (lf 1026940568519524376) (lf 2214846491) (lf 2214846491)) (node (lf 1026930679425286276) (lf 109958277005384) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136355080093896) (lf 972878684514615316) (lf 136355080093896) (lf 136355080093896)) (lf 3441009))) (node (node (node (lf 10000375941) (lf 102258474123275) (lf 10000375941) (lf 10000375941)) (node (lf 2617548809) (lf 11543429164) (lf 2617548809) (lf 2617548809)) (node (lf 7449862223) (lf 8559955857719852957704) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456473) (lf 8560172043696106668064) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1433759) (lf 1008916276754251848) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 123151745466420) (lf 1450033) (lf 1450033)) (node (lf 103972048106303450790821912) (lf 7969849198544423469064) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3522841) (lf 891817192172601406) (lf 3522841) (lf 3522841))) (node (node (lf 13745439023113) (lf 126450682724376) (lf 13745439023113) (lf 13745439023113)) (node (lf 1144019321196232862) (lf 14630600794) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 127558718603460) (lf 5903633724897170210836) (lf 127558718603460) (lf 127558718603460)) (lf 3162443)) (node (node (lf 14966579355) (lf 85767544537116) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964805) (lf 7114244180) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693613) (lf 5903651740395191353366) (lf 7315693613) (lf 7315693613)) (lf 3416479))) (node (node (node (lf 4899086345) (lf 12885426187) (lf 4899086345) (lf 4899086345)) (node (lf 58827831861283) (lf 9150503889449974857772) (lf 58827831861283) (lf 58827831861283)) (node (lf 123159128408264) (lf 6493947543058389352456) (lf 123159128408264) (lf 123159128408264)) (node (lf 69826438225983) (lf 855785095276511268) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456905) (lf 125353386082390) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 12482936890) (lf 1466419) (lf 1466419)) (node (lf 122060489244874) (lf 5903624713299868942348) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227943) (lf 1071984267011932264) (lf 3227943) (lf 3227943))) (node (node (lf 120407194837147) (lf 102260219002904) (lf 120407194837147) (lf 120407194837147)) (node (lf 869299194036617376) (lf 139654620758136) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 135805324288167) (lf 8781343814799604269076) (lf 135805324288167) (lf 135805324288167)) (lf 3359067)) (node (node (lf 123708011454623) (lf 136349911810076) (lf 123708011454623) (lf 123708011454623)) (node (lf 110514274869385) (lf 1035953265466703958) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144045712428351662) (lf 7231871356900223533078) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 94567060045848)))) (node (node (node (node (lf 1204357) (lf 85765396856843) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 85769021194268) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 101166881873968) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 7305631313796454940698) (lf 679987) (lf 679987))) (node (node (lf 42333143932933) (lf 16644104312) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390292621) (lf 12885426228) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 6272640657369000624136) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 7969876236634862157862) (lf 3178761) (lf 3178761))) (node (node (lf 29139004465171) (lf 1144050653250650123) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819325099) (lf 123158724870216) (lf 12819325099) (lf 12819325099)) (node (lf 1144037465621381278) (lf 6493947545257412608012) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3522869)) (node (node (lf 88521223397525) (lf 119852807913496) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926090784102505085681668) (lf 981890277923536960) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 860261) (lf 7969741118750436147220) (lf 860261) (lf 860261)) (lf 3506533))) (node (node (node (lf 2483101701) (lf 837764092583575563) (lf 2483101701) (lf 2483101701)) (node (lf 125355399856260) (lf 11543150636) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495254455082844172) (lf 5534689829625983565832) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 8121147479) (lf 828759099197227040) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 105558753935371) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 1116998268757737524) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 7305703361494888349704) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326223) (lf 1044936280431722544) (lf 3326223) (lf 3326223))) (node (node (lf 1237015) (lf 864785690750451736) (lf 1237015) (lf 1237015)) (node (lf 96114251527134608856825886) (lf 16643981396) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 828753600296828940) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 2080595991) (lf 1117015860944044056) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 109958277021768) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609034) (lf 8560145015501272629268) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359091))) (node (node (node (lf 13221666949) (lf 9328820276) (lf 13221666949) (lf 13221666949)) (node (lf 7046750217) (lf 11543593004) (lf 7046750217) (lf 7046750217)) (node (lf 1958095) (lf 6051207670890045292552) (lf 1958095) (lf 1958095)) (node (lf 136905708339416) (lf 6494001601647080685604) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1187857) (lf 5772050443) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 1008926169741606964) (lf 4362477613) (lf 4362477613)) (node (lf 16644833497) (lf 7453376393276635529224) (lf 16644833497) (lf 16644833497)) (node (lf 3277083) (lf 1071961177267748926) (lf 3277083) (lf 3277083))) (node (node (lf 48929945346057) (lf 13422362648) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028256) (lf 126458870415456) (lf 175926223028256) (lf 175926223028256)) (node (lf 127558718357668) (lf 828744804740546580) (lf 127558718357668) (lf 127558718357668)) (lf 3342667)) (node (node (lf 1318945) (lf 1035913683047710748) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 1117012562409111636) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523735147) (lf 828750302432985110) (lf 8523735147) (lf 8523735147)) (lf 3539325))) (node (node (node (lf 900799099506311300) (lf 1138772) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 1035922479140995116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159128375440) (lf 6051252706886319079432) (lf 123159128375440) (lf 123159128375440)) (node (lf 14093884496544365527102) (lf 1071957877390688292) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1450129) (lf 139647037456470) (lf 1450129) (lf 1450129)) (node (lf 102266595197074) (lf 125356808634426) (lf 102266595197074) (lf 102266595197074)) (node (lf 999919527894007962) (lf 6493920523659648335884) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457321) (lf 8560262136579375169606) (lf 3457321) (lf 3457321))) (node (node (lf 120409073868947) (lf 105558753935384) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 8412634134196832010298) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 7231844334202947633172) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)) (node (node (lf 864779649745649808) (lf 9150422815860589019164) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 128107668906183) (lf 8412724223781565628506) (lf 128107668906183) (lf 128107668906183)) (node (lf 202317522370664) (lf 7231916392896497319958) (lf 202317522370664) (lf 202317522370664)) (lf 1105944)))) (node (node (node (node (lf 1204359) (lf 864776894657298443) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1008892084881113116) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 5460866824533992112136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023603) (lf 7453250302382673575962) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 864793387331960843) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686285) (lf 704564) (lf 11879686285) (lf 11879686285)) (node (lf 52232641372183) (lf 7231871349203642138632) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 8560181054193896308774) (lf 3326217) (lf 3326217))) (node (node (lf 46732801155093) (lf 864776894657298456) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581243) (lf 136352864600136) (lf 1581243) (lf 1581243)) (node (lf 193520556818520) (lf 7305604284502109274124) (lf 193520556818520) (lf 193520556818520)) (lf 3473723)) (node (node (lf 10537361557) (lf 7114227736) (lf 10537361557) (lf 10537361557)) (node (lf 125907571876035) (lf 9150566950839874437184) (lf 125907571876035) (lf 125907571876035)) (node (lf 991337) (lf 828759098391920660) (lf 991337) (lf 991337)) (lf 3457387))) (node (node (node (lf 4630618117) (lf 94563771711499) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 981879282806980652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758931085) (lf 6124985639985762959368) (lf 13758931085) (lf 13758931085)) (node (lf 17114800375) (lf 8560081971703559094304) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433745) (lf 1008911876090232843) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 1117004865827602484) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865737) (lf 855785093397463048) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 8191237171017337569328) (lf 3162391) (lf 3162391))) (node (node (lf 10256777031044749778950) (lf 1026915279751708696) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 140200686117023) (lf 15301640278) (lf 140200686117023) (lf 140200686117023)) (node (lf 57731139018789) (lf 7969759128750899150860) (lf 57731139018789) (lf 57731139018789)) (lf 3162439)) (node (node (lf 6375596055) (lf 6862963500321660567580) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 1008916274808094792) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893035) (lf 7453376399873705295892) (lf 893035) (lf 893035)) (lf 3424633))) (node (node (node (lf 188423) (lf 136348502523956) (lf 188423) (lf 188423)) (node (lf 7046832137) (lf 837764095804915756) (lf 7046832137) (lf 7046832137)) (node (lf 14966972615) (lf 7231799291609604079624) (lf 14966972615) (lf 14966972615)) (node (lf 136904768684216) (lf 8560036937906308562980) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 2214731785) (lf 7114227723) (lf 2214731785) (lf 2214731785)) (node (lf 4362477585) (lf 1117015860944044084) (lf 4362477585) (lf 4362477585)) (node (lf 52232909840411) (lf 8781541966586139164680) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 999907981276201030) (lf 3440925) (lf 3440925))) (node (node (lf 48930482233353) (lf 14630469656) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575585) (lf 15301689444) (lf 12953575585) (lf 12953575585)) (node (lf 57731273252903) (lf 8191029990041315360788) (lf 57731273252903) (lf 57731273252903)) (lf 3424597)) (node (node (lf 53330676293661) (lf 109961632350236) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259970569) (lf 126450951569492) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361574202983892762670) (lf 8191075027137100775446) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3441023))) (node (node (node (lf 109960827576452) (lf 14630838362) (lf 109960827576452) (lf 109960827576452)) (node (lf 1417261) (lf 1035922479141011500) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 7231844327605877866504) (lf 6107603027) (lf 6107603027)) (node (lf 140204243271870) (lf 7305703377987562766374) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1812127763) (lf 1144034161180262490) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461588500) (lf 109964048269376) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701911) (lf 7305577262904345001996) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244331) (lf 8781695136252470034526) (lf 3244331) (lf 3244331))) (node (node (lf 8043618171440365453450) (lf 1116998268757737496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235326147) (lf 1008908577555529786) (lf 15235326147) (lf 15235326147)) (node (lf 9076843046387410583718) (lf 8781370836397368541204) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277151)) (node (node (lf 1008911880453079184) (lf 8412580074508629049372) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15638012101) (lf 8486529217773582450784) (lf 15638012101) (lf 15638012101)) (node (lf 202317388120112) (lf 891813891356016662) (lf 202317388120112) (lf 202317388120112)) (lf 105562176487448))))) (node (node (node (node (node (lf 286731) (lf 9060401176) (lf 286731) (lf 286731)) (node (lf 3422855203) (lf 8043699236229295472668) (lf 3422855203) (lf 3422855203)) (node (lf 14564270217) (lf 1035953265735155812) (lf 14564270217) (lf 14564270217)) (node (lf 974931) (lf 8191210135125922136086) (lf 974931) (lf 974931))) (node (node (lf 614411) (lf 15436144742) (lf 614411) (lf 614411)) (node (lf 59926672416781) (lf 9150593961442522431532) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569875) (lf 6272631650169745866760) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 891813892429758502) (lf 3227907) (lf 3227907))) (node (node (lf 10403111059) (lf 1144037459110920203) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 126456722931776) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862875) (lf 8781316788803793485836) (lf 140202833862875) (lf 140202833862875)) (lf 3457325)) (node (node (lf 15944730714125) (lf 1117002666804314136) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 9372062984415078187066) (lf 15235375299) (lf 15235375299)) (node (lf 7047274597) (lf 7305649324896429572116) (lf 7047274597) (lf 7047274597)) (lf 3490145))) (node (node (node (lf 1597579) (lf 1008892084880637963) (lf 1597579) (lf 1597579)) (node (lf 6778429477) (lf 9150566931048665137180) (lf 6778429477) (lf 6778429477)) (node (lf 981896882577490058) (lf 6124949611188743929864) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 991349) (lf 6494001599448057430048) (lf 991349) (lf 991349))) (node (node (lf 7527046286980976582794) (lf 981886982408585274) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 868404) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882133) (lf 8560036922513145774088) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 7969786166841337839658) (lf 3293453) (lf 3293453))) (node (node (lf 83418980840614172431630340) (lf 981870486713761816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1417373) (lf 136353133035596) (lf 1417373) (lf 1417373)) (node (lf 123710025179297) (lf 8781343810401557757964) (lf 123710025179297) (lf 123710025179297)) (lf 3309887)) (node (node (lf 10537312397) (lf 7114244120) (lf 10537312397) (lf 10537312397)) (node (lf 1026932878649893058) (lf 109956934828104) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136904835899593) (lf 855785094202769428) (lf 136904835899593) (lf 136904835899593)) (lf 3342703))) (node (node (node (lf 10000343173) (lf 1105972) (lf 10000343173) (lf 10000343173)) (node (lf 126455515504774) (lf 105564659515436) (lf 126455515504774) (lf 126455515504774)) (node (lf 7449731147) (lf 7453151213295266594824) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583272) (lf 1044936279357980704) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302663) (lf 109956800512007) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 136347495596084) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769369) (lf 1044936277747367944) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326231) (lf 8191327243009885143088) (lf 3326231) (lf 3326231))) (node (node (lf 10604437638) (lf 5771788312) (lf 10604437638) (lf 10604437638)) (node (lf 1144019871287689374) (lf 123159932829786) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 128108474425541) (lf 891813890684928012) (lf 128108474425541) (lf 128108474425541)) (lf 3342663)) (node (node (lf 14966595743) (lf 9150359765465805717532) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177416278150) (lf 8486511192379956658252) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 893005) (lf 8191327227616722354196) (lf 893005) (lf 893005)) (lf 3219847))) (node (node (node (lf 1368199) (lf 12482723851) (lf 1368199) (lf 1368199)) (node (lf 58826892337187) (lf 9150449846254446313516) (lf 58826892337187) (lf 58826892337187)) (node (lf 15101173961) (lf 8559964864919107715080) (lf 15101173961) (lf 15101173961)) (node (lf 1007725) (lf 7453277329477995986980) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 139646433132555) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 136347495776308) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696388194831515674) (lf 8560289124092278980616) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244321) (lf 1044953873154637912) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 16643981336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526433) (lf 139653412798566) (lf 12953526433) (lf 12953526433)) (node (lf 131407277777095) (lf 7305604288900155785236) (lf 131407277777095) (lf 131407277777095)) (lf 3178841)) (node (node (lf 87046201075363972919787536) (lf 125354795368476) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490512069) (lf 1035951066443415638) (lf 13490512069) (lf 13490512069)) (node (lf 131407076245678) (lf 7969732112650693017622) (lf 131407076245678) (lf 131407076245678)) (lf 85770966892568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1008892084881096732) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 101166076616740) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 8560262110191096102934) (lf 1007667) (lf 1007667))) (node (node (lf 1663115) (lf 1106026) (lf 1663115) (lf 1663115)) (node (lf 11068532859376786292748) (lf 9371972904725949218860) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12544308436063486623764) (lf 7453223270889304653832) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3350935) (lf 1044936279760633894) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 136347495776267) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 13422461000) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612319) (lf 6493929530858903093260) (lf 140202699612319) (lf 140202699612319)) (lf 3424565)) (node (node (lf 1279039888305635340) (lf 1008918473160097816) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530505183301) (lf 105558888316992) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274569) (lf 6494001592850987663380) (lf 7047274569) (lf 7047274569)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 1144000075715018763) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 9150593952646429409308) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928551710733) (lf 7305541231908302716936) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023543) (lf 7969741125347505913888) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 1144016568389681163) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 1008908577555300404) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348761) (lf 7969759126551875895304) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244303) (lf 882806693846089776) (lf 3244303) (lf 3244303))) (node (node (lf 10000416900) (lf 1144000075715018776) (lf 10000416900) (lf 10000416900)) (node (lf 69823350956091) (lf 15301640276) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 7969714092754625363980) (lf 6913040483) (lf 6913040483)) (lf 3473729)) (node (node (lf 2214846487) (lf 1117012562409111576) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878448541828) (lf 1117002666804412488) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355080077512) (lf 999900282278887444) (lf 136355080077512) (lf 136355080077512)) (lf 3457393))) (node (node (node (lf 11074117765) (lf 105557411659787) (lf 11074117765) (lf 11074117765)) (node (lf 7046750245) (lf 119858310889516) (lf 7046750245) (lf 7046750245)) (node (lf 1695947) (lf 8781316786604770230280) (lf 1695947) (lf 1695947)) (node (lf 136905775456441) (lf 7969885240535582031904) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695903) (lf 1035937874518523976) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 125351037157428) (lf 35737416622125) (lf 35737416622125)) (node (lf 103972048137830297449857048) (lf 7453367386077380771848) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3162395) (lf 972881985465417790) (lf 3162395) (lf 3162395))) (node (node (lf 48929945346069) (lf 139646432870424) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 136354072559706) (lf 1581121) (lf 1581121)) (node (lf 127558718603428) (lf 6051207677487115059220) (lf 127558718603428) (lf 127558718603428)) (lf 3195211)) (node (node (lf 12819095703) (lf 85767678754844) (lf 12819095703) (lf 12819095703)) (node (lf 57729259987013) (lf 136347495612500) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315497005) (lf 8191048005539336503318) (lf 7315497005) (lf 7315497005)) (lf 3441021))) (node (node (node (lf 4899151881) (lf 13422878792) (lf 4899151881) (lf 4899151881)) (node (lf 90067113590792198824411146) (lf 94563772039212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008919579920498832) (lf 828747002958528520) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 14093884496544902529118) (lf 891813892295540772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187977) (lf 125353654517846) (lf 1187977) (lf 1187977)) (node (lf 3959857203) (lf 12482953274) (lf 3959857203) (lf 3959857203)) (node (lf 122060489244826) (lf 6051198665889813790732) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260711) (lf 8191237178713918963774) (lf 3260711) (lf 3260711))) (node (node (lf 120407060603027) (lf 1008908577555300376) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 8043645209526441345082) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 6051252713483388846100) (lf 128108608413863) (lf 128108608413863)) (lf 3391835)) (node (node (lf 123705863938193) (lf 837755298235498524) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564270279) (lf 1144040757645852758) (lf 14564270279) (lf 14564270279)) (node (lf 7449976881) (lf 7969741119849947774998) (lf 7449976881) (lf 7449976881)) (lf 94560952975371)))) (node (node (node (node (lf 1335429) (lf 85771235524636) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1116978477548601372) (lf 15235080355) (lf 15235080355)) (node (lf 58829174300739) (lf 101166881923120) (lf 58829174300739) (lf 58829174300739)) (node (lf 111830139851395718072385586) (lf 7969714100451206758426) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 42334217805837) (lf 16643981323) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234469) (lf 13422362676) (lf 11611234469) (lf 11611234469)) (node (lf 52232775720983) (lf 6494001586253917896712) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 8191237165519779430438) (lf 3211529) (lf 3211529))) (node (node (lf 46732801122323) (lf 774704900767711256) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819325083) (lf 125357748158536) (lf 12819325083) (lf 12819325083)) (node (lf 1144036915530023070) (lf 828747003226963980) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3359035)) (node (node (lf 88521223397517) (lf 123151745450008) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681079912863791333380) (lf 8412697187890150195264) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032805) (lf 8191102047635353419796) (lf 8121032805) (lf 8121032805)) (lf 3539301))) (node (node (node (lf 4630585349) (lf 900814492534374444) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 837764092583641132) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980293) (lf 5682263782215928414216) (lf 13758980293) (lf 13758980293)) (node (lf 8523800679) (lf 7231916398394055458848) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 105562176667712) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 109956800512052) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332425) (lf 7453277314084833198088) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178773) (lf 1071957878195994672) (lf 3178773) (lf 3178773))) (node (node (lf 47830836387863) (lf 94563637493784) (lf 47830836387863) (lf 47830836387863)) (node (lf 11732696719620923834398) (lf 17046683732) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15369789635) (lf 7453232280287582666764) (lf 15369789635) (lf 15369789635)) (lf 3178821)) (node (node (lf 4228112411) (lf 1035953265466703896) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 1117002666804428872) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261609002) (lf 7305793440084505690132) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 9060401204) (lf 13221798021) (lf 13221798021)) (node (lf 3288637449) (lf 136350985551916) (lf 3288637449) (lf 3288637449)) (node (lf 13893198023) (lf 6124994647185017716744) (lf 13893198023) (lf 13893198023)) (node (lf 136905708339384) (lf 828753601907441700) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1140957193) (lf 123154362794068) (lf 1140957193) (lf 1140957193)) (node (lf 401453) (lf 1117012562409111604) (lf 401453) (lf 401453)) (node (lf 16644776136) (lf 7969885227341442498568) (lf 16644776136) (lf 16644776136)) (node (lf 3293467) (lf 891820490707484740) (lf 3293467) (lf 3293467))) (node (node (lf 18143619751945) (lf 13690830872) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187619047604256) (lf 15033253984) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 7231799298206673846292) (lf 1892455) (lf 1892455)) (lf 3457357)) (node (node (lf 53330676293663) (lf 1116978477548339228) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729259986953) (lf 123152416637012) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735143) (lf 7010483406417541988374) (lf 8523735143) (lf 8523735143)) (lf 3359103))) (node (node (node (lf 900799099506311300) (lf 1106006) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 783720904639398026) (lf 1116987273641623596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123158994157712) (lf 6125039683181291503624) (lf 123158994157712) (lf 123158994157712)) (node (lf 140204310257855) (lf 8191327236412815376420) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1204243) (lf 139646433148939) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703204) (lf 126456320278586) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1826911) (lf 828743704692031500) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 8560289158177139441734) (lf 3522857) (lf 3522857))) (node (node (lf 6862900449933387776138) (lf 981890277923356696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 9150503897146556252218) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 7305631310497920057364) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539291)) (node (node (lf 1008894837821505680) (lf 7379562406379015110684) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119310502125705) (lf 8486511200076538052698) (lf 119310502125705) (lf 119310502125705)) (node (lf 1657385143260479536) (lf 7969786155846221561878) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 1138712)))) (node (node (node (node (lf 1335431) (lf 85770967351324) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 1035913683047989276) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291233317385788735498) (lf 5534653800828964536328) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 891813891624452122) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136196747268) (lf 900822184887795723) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611185293) (lf 14630469684) (lf 11611185293) (lf 11611185293)) (node (lf 103367511432038939215151174) (lf 7305658325498614562824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 7969903258232626429990) (lf 3178765) (lf 3178765))) (node (node (lf 46732801187861) (lf 900805692213133336) (lf 46732801187861) (lf 46732801187861)) (node (lf 1532077) (lf 139651399532616) (lf 1532077) (lf 1532077)) (node (lf 1585320401457315872) (lf 7453178237092054122508) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506491)) (node (node (lf 10537361549) (lf 136347495596056) (lf 10537361549) (lf 10537361549)) (node (lf 125907840311491) (lf 8412724209487914467392) (lf 125907840311491) (lf 125907840311491)) (node (lf 860233) (lf 7010555462912068419604) (lf 860233) (lf 860233)) (lf 3539307))) (node (node (node (lf 2483200005) (lf 1008900880973791243) (lf 2483200005) (lf 2483200005)) (node (lf 127005338427555) (lf 1008900880973856812) (lf 127005338427555) (lf 127005338427555)) (node (lf 112713499443340) (lf 6493920521460625080328) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130791) (lf 855785095008075808) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 105560230330379) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 5772050484) (lf 16040468655) (lf 16040468655)) (node (lf 48933972287513) (lf 882806691161735176) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211543) (lf 7969885249331675054128) (lf 3211543) (lf 3211543))) (node (node (lf 10256777031044682629126) (lf 1116987273641295896) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200551866543) (lf 15435874390) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280644) (lf 828759097855049740) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211591)) (node (node (lf 6375858207) (lf 774704903452196892) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 9150593976835685220424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742821) (lf 7969885233938512265236) (lf 7315742821) (lf 7315742821)) (lf 3449251))) (node (node (node (lf 319495) (lf 136347495333899) (lf 319495) (lf 319495)) (node (lf 1333122667527831560) (lf 864785692227010604) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 16040714439) (lf 7305586267904576503816) (lf 16040714439) (lf 16040714439)) (node (lf 1040507) (lf 7969759141945038684196) (lf 1040507) (lf 1040507))) (node (node (lf 3288473609) (lf 136348502523988) (lf 3288473609) (lf 3288473609)) (node (lf 532529) (lf 1144037459110920244) (lf 532529) (lf 532529)) (node (lf 50033349713947) (lf 7969903241739952013320) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 1044943977549987910) (lf 3490077) (lf 3490077))) (node (node (lf 10330573011789929414664) (lf 15033171992) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691389105) (lf 136354743648356) (lf 106115691389105) (lf 106115691389105)) (node (lf 65428391780423) (lf 8559964871516177481748) (lf 65428391780423) (lf 65428391780423)) (lf 3473749)) (node (node (lf 53330676293657) (lf 10469670940) (lf 53330676293657) (lf 53330676293657)) (node (lf 57730333745161) (lf 1144040757645852756) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773452495) (lf 8560009908611962896406) (lf 140203773452495) (lf 140203773452495)) (lf 3473791))) (node (node (node (lf 1138699) (lf 14630469643) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 94565114232876) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 7305631303900850290696) (lf 6107619411) (lf 6107619411)) (node (lf 140204243140798) (lf 7969786164642314584102) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10134659219) (lf 1117015861950873696) (lf 10134659219) (lf 10134659219)) (node (lf 1573049) (lf 12885590080) (lf 1573049) (lf 1573049)) (node (lf 69825364451415) (lf 7453151215494289850380) (lf 69825364451415) (lf 69825364451415)) (lf 3309867)) (node (node (lf 8043618172539877081226) (lf 109956800512024) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624729795) (lf 1116994970223034426) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266164902) (lf 6125057704176870785044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163)) (node (node (lf 1008911880453062800) (lf 8486367050803601473564) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490495625) (lf 1026943867457142880) (lf 13490495625) (lf 13490495625)) (node (lf 974965) (lf 972878684648833046) (lf 974965) (lf 974965)) (lf 105557411430411))))) (node (node (node (node (node (lf 286739) (lf 123154362794008) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 9150503880653881835548) (lf 2886000675) (lf 2886000675)) (node (lf 15638012041) (lf 9371981942711529554020) (lf 15638012041) (lf 15638012041)) (node (lf 974899) (lf 8560172038198548529174) (lf 974899) (lf 974899))) (node (node (lf 1155211) (lf 15435874315) (lf 1155211) (lf 1155211)) (node (lf 59926403915789) (lf 8486529189186280128556) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860928987282) (lf 6493992579054663139336) (lf 119860928987282) (lf 119860928987282)) (node (lf 3260675) (lf 909828290939273254) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 1035953267949748324) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 12885770304) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 6051207673089068548108) (lf 140202833862863) (lf 140202833862863)) (lf 3522861)) (node (node (lf 18143888187405) (lf 1144024264971190296) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 900825484362317888) (lf 1613893) (lf 1613893)) (node (lf 8121032807) (lf 7969732111551181389844) (lf 8121032807) (lf 8121032807)) (lf 3514795))) (node (node (node (lf 1335443) (lf 85769020735499) (lf 1335443) (lf 1335443)) (node (lf 29140078338053) (lf 8412724189696705167388) (lf 29140078338053) (lf 29140078338053)) (node (lf 981897982089117834) (lf 6272523563778688778248) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958565) (lf 828753601639006240) (lf 958565) (lf 958565))) (node (node (lf 7527046286980775231620) (lf 981886979388424203) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 16643981364) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603545) (lf 8781397851398063046664) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326221) (lf 1044936280029069354) (lf 3326221) (lf 3326221))) (node (node (lf 85771907383428) (lf 1026906483658555416) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565599924380) (lf 704596) (lf 105565599924380) (lf 105565599924380)) (node (lf 15101321377) (lf 828750301761896460) (lf 15101321377) (lf 15101321377)) (lf 3350935)) (node (node (lf 720662262378037388) (lf 136347495612440) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 918844288368394372) (lf 1008916274136907848) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136355080093924) (lf 882806691967041556) (lf 136355080093924) (lf 136355080093924)) (lf 3375473))) (node (node (node (lf 11074084997) (lf 425995) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 109962706092076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 7969660047360073564168) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583256) (lf 7305766425083811184672) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433735) (lf 109960223178824) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 139646433132596) (lf 16040452263) (lf 16040452263)) (node (lf 66526426767385) (lf 1071957875511640072) (lf 66526426767385) (lf 66526426767385)) (node (lf 3408153) (lf 8560289146082511536176) (lf 3408153) (lf 3408153))) (node (node (lf 86871553228934) (lf 119852807651352) (lf 86871553228934) (lf 86871553228934)) (node (lf 9371810785588751483038) (lf 125358956118106) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108474425509) (lf 7453376395475658784780) (lf 128108474425509) (lf 128108474425509)) (lf 3408201)) (node (node (lf 10671579287) (lf 10469408796) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 1117004865827848268) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 892973) (lf 8560262109091584475156) (lf 892973) (lf 892973)) (lf 3375485))) (node (node (node (lf 1630343) (lf 12483387450) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 9371810775139363586092) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101173905) (lf 5903651732698609958920) (lf 15101173905) (lf 15101173905)) (node (lf 208915397509228) (lf 7969786163542802956324) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1187981) (lf 119855827861590) (lf 1187981) (lf 1187981)) (node (lf 105564995960976) (lf 1144050653250650164) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610245066907) (lf 5534689831825006821388) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 1071975470918910040) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 17046683672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953460897) (lf 16643981418) (lf 12953460897) (lf 12953460897)) (node (lf 131407277777063) (lf 7969687075554907602964) (lf 131407277777063) (lf 131407277777063)) (lf 3227993)) (node (node (lf 106113677910173) (lf 126454307012636) (lf 106113677910173) (lf 106113677910173)) (node (lf 119310502125765) (lf 123152416637014) (lf 119310502125765) (lf 119310502125765)) (node (lf 139654017433774) (lf 6494001593950499291158) (lf 139654017433774) (lf 139654017433774)) (lf 85763786211339)))) (node (node (node (node (lf 1106053) (lf 139647037456408) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 1026906483659014172) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 101166210785318) (lf 50033081294923) (lf 50033081294923)) (node (lf 811091) (lf 828750302701420570) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 868363) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786243596) (lf 1116987273641803820) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308434414017740820) (lf 7969732104954111623176) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3482023) (lf 1071957877524906022) (lf 3482023) (lf 3482023))) (node (node (lf 7748434236364146507923) (lf 136348770959466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 13422477384) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1008928926708908190) (lf 6125012663782550487052) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473717)) (node (node (lf 1279038238836817932) (lf 1026932871938015256) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 981890277923520576) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121032805) (lf 828753600833699860) (lf 8121032805) (lf 8121032805)) (lf 3424613))) (node (node (node (lf 872488965) (lf 94561490010123) (lf 872488965) (lf 872488965)) (node (lf 125355869642914) (lf 1116978477548781596) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495254455082893380) (lf 7969624018563054534664) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 8523817079) (lf 8560036935707285307424) (lf 8523817079) (lf 8523817079))) (node (node (lf 385031) (lf 900825487650652224) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 1116994970222805044) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 8560054936911655288840) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 891813893100847152) (lf 3260687) (lf 3260687))) (node (node (lf 85771907383428) (lf 94561490010136) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956079) (lf 15435874388) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181475939) (lf 7969732107153134878732) (lf 7181475939) (lf 7181475939)) (lf 3506497)) (node (node (lf 4228128799) (lf 1026943867054456856) (lf 4228128799) (lf 4228128799)) (node (lf 1026932878649892996) (lf 1144024264971288648) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 61030211084363) (lf 1044936278552674324) (lf 61030211084363) (lf 61030211084363)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 9060384820) (lf 13221601413) (lf 13221601413)) (node (lf 3288653833) (lf 125355869110316) (lf 3288653833) (lf 3288653833)) (node (lf 1695943) (lf 5682272789415183171592) (lf 1695943) (lf 1695943)) (node (lf 136905775325369) (lf 8560181050895361425440) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695919) (lf 1117004865827602439) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 136347495612468) (lf 4362477615) (lf 4362477615)) (node (lf 136904298930377) (lf 7969876220142187741192) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195163) (lf 999903583229689918) (lf 3195163) (lf 3195163))) (node (node (lf 18143619768329) (lf 12482723864) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356162593) (lf 139652607492186) (lf 35738356162593) (lf 35738356162593)) (node (lf 1044961022799544484) (lf 6124994653782087483412) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3244363)) (node (node (lf 14966579351) (lf 981870486713958428) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 139646433149012) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 6125039690877872898070) (lf 1957999) (lf 1957999)) (lf 3473789))) (node (node (node (lf 79791760533807327459983364) (lf 1106004) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 981879282807242796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113263389507728) (lf 7231817306008113594376) (lf 113263389507728) (lf 113263389507728)) (node (lf 14093884496544902529086) (lf 972878685588357156) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11879587985) (lf 136348502523990) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 119859250413626) (lf 3557187619) (lf 3557187619)) (node (lf 122060489179290) (lf 6124985642184786214924) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309863) (lf 7969885257028256448574) (lf 3309863) (lf 3309863))) (node (node (lf 120409073885339) (lf 1116994970222805016) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 9150449853951027707962) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 6493974571253223391252) (lf 131407143526599) (lf 131407143526599)) (lf 3440987)) (node (node (lf 123708011454621) (lf 8412553052910864777244) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638012103) (lf 139646433312854) (lf 15638012103) (lf 15638012103)) (node (lf 7449944113) (lf 6494019608349008805910) (lf 7449944113) (lf 7449944113)) (lf 9060122648)))) (node (node (node (node (lf 1597573) (lf 10470088732) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1144000075715477532) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 108864000188486) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 6493992588950267789338) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 16644137080) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686309) (lf 13690830900) (lf 11879686309) (lf 11879686309)) (node (lf 48934106488855) (lf 828753600028393480) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 7969885243834116915238) (lf 3227913) (lf 3227913))) (node (node (lf 29139004497941) (lf 10469212184) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911276715) (lf 126457259802696) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 7010456379322219577356) (lf 1843297) (lf 1843297)) (lf 3391803)) (node (node (lf 10805813403) (lf 125351037141016) (lf 10805813403) (lf 10805813403)) (node (lf 97926681115941660810297348) (lf 8486484164185122619456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258185) (lf 8560036929110215540756) (lf 7047258185) (lf 7047258185)) (lf 3359083))) (node (node (node (lf 1409392645) (lf 94563637493771) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 94563637559340) (lf 125355869642884) (lf 125355869642884)) (node (lf 13758980237) (lf 5903624711100845686792) (lf 13758980237) (lf 13758980237)) (node (lf 8523800663) (lf 7305703374689027883040) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187975) (lf 105558888153099) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 109956934729780) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769429) (lf 7969786148149640167432) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 7305793455477668479024) (lf 3195157) (lf 3195157))) (node (node (lf 10256524826167014998022) (lf 94563771711512) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200686117051) (lf 14630469718) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369789603) (lf 8560036924712169029644) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 6375596059) (lf 136347495776280) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1144024264971305032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261412394) (lf 7969876226739257507860) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375481))) (node (node (node (lf 1105927) (lf 5771788299) (lf 1105927) (lf 1105927)) (node (lf 7046832165) (lf 139649520484396) (lf 7046832165) (lf 7046832165)) (node (lf 14966972619) (lf 6493929528659879837704) (lf 14966972619) (lf 14966972619)) (node (lf 136905708208312) (lf 7305658340891777351716) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2214731789) (lf 125353386082388) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605713) (lf 1144034160575987764) (lf 35737416605713) (lf 35737416605713)) (node (lf 136354476007624) (lf 8191246156226359771144) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326235) (lf 972885284000301124) (lf 3326235) (lf 3326235))) (node (node (lf 48930482233365) (lf 688152) (lf 48930482233365) (lf 48930482233365)) (node (lf 175926222913568) (lf 139653010145376) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616135) (lf 7305586274501646270484) (lf 61029942616135) (lf 61029942616135)) (lf 3490125)) (node (node (lf 35736342732825) (lf 1144000075715215388) (lf 35736342732825) (lf 35736342732825)) (node (lf 57730333745221) (lf 1117015860944044116) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324327) (lf 7305631311597431685142) (lf 69826438324327) (lf 69826438324327)) (lf 3383707))) (node (node (node (lf 109960357789828) (lf 704523) (lf 109960357789828) (lf 109960357789828)) (node (lf 837765199746654346) (lf 1008900880974135340) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1728595) (lf 6493974564656153624584) (lf 1728595) (lf 1728595)) (node (lf 140203773386943) (lf 828755801064947750) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1543675923) (lf 1117012562409111563) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703188) (lf 12483117114) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690034775) (lf 7010429357724455305228) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 8781650087062056714310) (lf 3162411) (lf 3162411))) (node (node (lf 8043492070650799079562) (lf 1026926274868150296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 981886979388637242) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 7969714097152671875092) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211615)) (node (node (lf 1008911880453079196) (lf 864776895999770652) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128106595147913) (lf 9371981937213971415130) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317522370608) (lf 855785094336987158) (lf 202317522370608) (lf 202317522370608)) (lf 102263641554968)))) (node (node (node (node (lf 1597575) (lf 85767544340491) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 1116978477548617756) (lf 55528894275619) (lf 55528894275619)) (node (lf 8043708269824413548682) (lf 5682227753418909384712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 6125057710773940551712) (lf 1859763) (lf 1859763))) (node (node (lf 6346382602072256233604) (lf 102260219002891) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 15033172020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777753) (lf 7453232278088559411208) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 8191327237512327004198) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122309) (lf 918820090991050776) (lf 46732801122309) (lf 46732801122309)) (node (lf 1532061) (lf 13690896460) (lf 1532061) (lf 1532061)) (node (lf 193520556818464) (lf 7969687071156861091852) (lf 193520556818464) (lf 193520556818464)) (lf 3522875)) (node (node (lf 88521223348365) (lf 139646433132568) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840344261) (lf 8486511185782886891584) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835916005) (lf 7305703368091958116372) (lf 136904835916005) (lf 136904835916005)) (lf 3244399))) (node (node (node (lf 4630683653) (lf 1116987273641295879) (lf 4630683653) (lf 4630683653)) (node (lf 95668720124038) (lf 1116987273641361452) (lf 95668720124038) (lf 95668720124038)) (node (lf 1695823) (lf 828743704423596040) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 891813892027105312) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302667) (lf 1116998269764829248) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 119852807913524) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 891813890416492552) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 8560181059691454447664) (lf 3227927) (lf 3227927))) (node (node (lf 86871553228934) (lf 426008) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200551866527) (lf 868438) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280612) (lf 7231916387398939181068) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227975)) (node (node (lf 10805829787) (lf 8264916049926136627228) (lf 10805829787) (lf 10805829787)) (node (lf 927851487757353094) (lf 1117004865827668044) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742797) (lf 8191246162823429537812) (lf 7315742797) (lf 7315742797)) (lf 3473785))) (node (node (node (lf 581639) (lf 139647037456436) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 8043645201829859950636) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 7453160220494521352200) (lf 16040845519) (lf 16040845519)) (node (lf 1007723) (lf 828759099465662500) (lf 1007723) (lf 1007723))) (node (node (lf 3288604689) (lf 136347495596043) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 1117018059967332404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844703002698) (lf 8191327221019652587528) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522845) (lf 1071965575314260038) (lf 3522845) (lf 3522845))) (node (node (lf 10330573015638421438472) (lf 15301640216) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691389089) (lf 139653278580836) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 6493947549655459119124) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 53330676293649) (lf 10469687324) (lf 53330676293649) (lf 53330676293649)) (node (lf 12101532535098123534404) (lf 139646433312852) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 140203773452463) (lf 6125057705276382412822) (lf 140203773452463) (lf 140203773452463)) (lf 3539327))) (node (node (node (lf 106507) (lf 15033491552) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 8412724198492798189612) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 7969714090555602108424) (lf 6107586627) (lf 6107586627)) (node (lf 140203706269886) (lf 8560081975002093977638) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10403094675) (lf 1117015860944044043) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 12885606464) (lf 16644571321) (lf 16644571321)) (node (lf 105784551419033653416149022) (lf 7969660049559096819724) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326251)) (node (node (lf 1286173) (lf 109956934729752) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 9150593969139103825978) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 6272631656766815633428) (lf 1908841) (lf 1908841)) (lf 3342687)) (node (node (lf 1335331) (lf 9150449837458353291292) (lf 1335331) (lf 1335331)) (node (lf 119310502109321) (lf 9150621011627589025888) (lf 119310502109321) (lf 119310502109321)) (node (lf 958563) (lf 999900282413105174) (lf 958563) (lf 958563)) (lf 109960223064088))))))
set_option maxRecDepth 524288 in
private def p25738 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c09f5065810203e40c08164a0c710ec23750618e1e1c163d78704a0bf07040a2500380c6400a7a2c5271e8941762a483a8a0b714a40fb50598096049a82bc19f009604c282ac1c50a4a07d2829c52503ed0f1e03383c6a0a31494827c1c50a2541367ae85128e4b1df439247538e4e1d4a825c0471ec91b363e186cca09301fc06c82830072025a11fc065004e08fa823c0f7029204da822c089039640fa7c8c0651f213c6610682c71f493c5e0458f168d5f0184023807489bb137478c40b38d5e02ca376c04300c21bb2821c0471e794106079844f01a140fe079903d88a203427ddcfbb013501ee024807aa0770af41735039869e078281bc0831f8540d639d8692a06701941f7856d078940c6214846ea05f03cc068501586e64052816c0f3205140ae39e874d8f8a1d32814c08b056e0342211c08d08453eae0598fab0271409e0729024884f0234213502580ca0ae40685023817a033c171424580ca0912810c02f0135407e05e82e6a03b0b0c2f3501b8a5211ca359c6b30165406602c814f0271405e05c80cb05c540562d8841c8d531aa4059501387da11ca808c375074d403e02c803507b601ba806c0cb018a3e42391c7a10e45402e13d82dea0131afc3684fa1801a02cc7d086828dfb1df437e500781fa051e0318146a00b018c07e90028e731ed439c414380c6050a801c1c102811d163938744a00303f40964fff833e07f27ddcfbb01651aae35580b29ffb016406a809700de3fee34b86a084db0c241364ff988fa13dc2704fd980ca3f627fbc0cb1fd93fd6041826c9faf18947eb4ff385a60d5a7f8c7d90e2f1f2c38b4fef8d7e1b927f6c0b905cd3fae32883049fd303bc17343bf80ce113c1ba83be9fcf01440964fe585720b9a7dfc08701ca0a647df4a139fca045c08d8a129fcb266c08e892a9fbf3f7c4f44fe38c8a3f8633387b90f961f22379c7af0de53f7e5528fdd823a2cc27edc06301fa050a7ecc2b91f213f5e31786448edb1f2c3b64fd587de11ba7e9c2dd06a11eee3de87ba8d631ac405947598f961d627e8c62b05da0bda338c63709f619c27c1c2ed05e91f563eb87d51f051ade35b87c50d293f3e22980d09f9b07241a54fb981c23ee27e0c62b05da3f0237bc7c30ded3d8e0238f629f970334067834a9f93081c2af823a8dd71ed43754fc7839a05127e2c6e50d2f1ed434b414580c605127e1c05b01663eac09e4fc185ea3dd418647158fae1c5234fc7c50d3d3c6630a86671e321eca7dfc04d013d1be63e286f89f7b06ac0c180b301323eee35487c30d393ee60438043013d1a363a280b30d1a1aca356c6ad01653ede05983b70d5a1cfe3da873e9f6b0dcc24d83bc9f67011c79b4071808a01c27d8c08d1f5f11340684fad9f5602ca7d4cfa901651afe3da86be9f571afc3da86ac9f531abc7ab81368d771f0c35d4f9781663e5c3494fa7858a3e96032823e8da71e843694fa3836604da367c7c50d9d1cee3e1873a9f431f1435547518da61e843a84f9f8dc2078a0bcc08902f11bb60708070827f03f409f46c18d821e843764f9d8d761f0c3494f9b8dc61bbe3e286b6846f022c11b468b8d161bba7ccc6ef01661a2c3584237858209da117c22f002a08da0bec089020a05f27cbc7c30d513e5605d834a9f2701941628f91841a08fa03bc06100ed1eb62fa868f8d1e1eb27c7cf070c853e36033837507853e2e00b802b04593c8e0248f229f1319bc348c7d50d221f1e3e38666868b02240be4343868a032c1a14f759eea1c527c3c213042a188a7c2c16303153e0e3178f768e171f2c3854f818c5211e4246449d8c720ecc24e4f79819e144a28fc6670a3e3de43e44f7f83ba0d4a7bec2dd1e353dee28d87591ef31f2c3c04f778cba19c27bac7d70e113d4617b870d8cce3d4438646478c4a191a3adc7bd0eb53dce31d867a9ee301b42588c608ed71f5c3b54f6f8db63db63de870c9ed70b0413947838cba19b42f987d50fae1e9a23ac51b0f761ef43c1446b88d602f423a4f698c52128c23c848a9ecf004c01483a69ecb018407580709ec7018420480769e530df47944f61811a11541be84269ebf02e405e850e8e431f0c3904f5d817a03340fa4f5b80ce0efa039c06101d201ca7acc7411eaf1e843604147839e051a7aac0c3019200b27a9c6670f1e3d463de87cc9e9f019c22a83be9e9b019c329863d078d3d2e03080f1080a01ca7a4c45f01a13d1e08184869e8b11447a14d5b9b8a356c24b8dbe9e8707142874f418c7a196279fc029025d3cf60748f3b80c201c279cc0e900c20ffc03941fd81fa04a20fbc1fd017207da79bc061080e01d279ac4cf0cb53cce31d86569e63149c22884729e5f18f432b4f2d80c203ac03a440180c2100403a4f2b857a17a2794c08d08aa107a790c08d06ee3c82793c44f00ce0f941ba83c09e3b113c78e4f2580c2113c1f883c09e47018407683fd00e53c8621a844d083d3c7e22783f1077d3c761f884729e37199c1a887c90f961ca278cc7d70f8d3c5e16182769e2b08441394f138cc216fc20985b69e231894322853f0f721e363e5878c9e1f0a2c786c6670e0a1ebc3e74f0b8cc2104c2724f0988c611a40684f078f6e3c163eb87d49e07189431984b30c8d3c062e382d90bf5091e10882bf048d3bfe33084f708fa137a77ec2d90b8e0a2a321c6250c85) (q (ReplayFast.packedGroup 6 0x3eaa804c1b302ca402409c513780aa1524119513584060a047fa51338546080c13e826ea26311242ab83b6a25f071c7d6c105028104ee0d68fad027544b60e4831905820d027b5c3191ed50ba607280a285c30ba405d82e0a2573db439551298a5a14fa098c47909421232095c131002604aa893c6290f651e6622f85e8875f1e1c3cc43a5874a005c1d751258f661a3c2fd512381ce028a890c377074d447e32986170a9944763af87cca22b16ec88a511b865a0c3a88cc5c10f8e1e5c2db51178f661e6c2da47198e323db47e851158ba616da889c7810a3544460b784ec8a6f14dc016510f8102021487b847b0ede44363ad848ca21718bc32344318b8a10c2884c61909d507a60f681e901a10a3616c828ca20f04740c750f9894a43e2882c79b0f65440e1948352a2031c5436c50ff8f8e0bb438a8310a1fb0bb418850fb841e09d287ccfe10c8d0636040807f03b6063287bc47b09c93f3616083191f9943d604284450d5143ce009822ca1e30dd41f38f5aa1df013c05050ed80a208ca852c0f1214943ae34f873ca1d30714078903ca1cf016c24d87bd1eb204f2872c187012d438e153834f0d621c9419850e181b210ac01d809a8f970364215803b0f95437e01a83cf076e40d40374eb79d723af41ec8eb69d730f3c1e98eb8a1bb010c05050db857a114c2f250d9820a400a86bc1c7020a05d284ac097212a078a200c0eb0092100286ac1b9026d434e0ba8179021a13aa868c0cf08dd433e025812ca19b101403c50cb81e60b8a864c4d90a1d15c622885128adf15bc2b88622a18f19a428a50c587020dfc31150c38a5211aa860c2bb06ba42f285fcfbf05320c8c17450bd81e60b9a85dc063039a034285cc52703f542de0288fc10b7142d603790b39ff60262858c05103f9416607e90589f3f1aec7cf50af857a0b7a856c2bd05c542ae079846ea1530d8415d8fe8a14f0abc35650a58a4e07e2851c1d10681428618481b502c9427e15d82e6a07f0aec0e8903ea13b07447a4509b86de0ed2834c1cd00c641a284cc14100523d6a84bc1e30132425634f86e2a1270de41d5508b88be422a7a4c2c91e91424622d83c4a11f1ae4350508d86ea116c7ad508b8cee41da844c02702593eee34b86b90d7e3eec037508785da0c2a842c3ff00ed3cde05d80b9068135260768f369a8f351c2ad8d48a107113c7ad50818d82017283fc1391eae1a1a83ec78f024141ee24d813ca0f31aa47cf5077859217a283ac52308e541ce2448122a0e304e48048166a08341041a0506f803a08b2823c0471e750d1e33b8346a0830b2433c5021889e0f1a80cc5c30ecd40560d1809e9ffb15241d54fc98ed6137a7e0c027025d3ef6073843b01453eee09184a302710dee333873106a50de61bd83790c453ed6348866c9e7f03a43ebc0451e751f4e3e687850a351f46078846c8eaf10bc3ab87cc8f9f005c79f47cb80fe3eea3e4c0d71f7909b6041826c8f8b021480a47c380be3f223dec4431f691ed603f8ffc8f5f06b482347a580ce41023d1c1ad20311e8603f90208f1f198c7e045b980a208b2037c05900dd16de32f85b68b6b197c2dc45b38cbe16d22a0c65f0b65138e33084e289bf198426f441b8c4e15020b2c08102c9026e03f809a813b01fc04e426f810609ba0b3c08102cd05a604081688773017c1dc43b780be0eda04bc07f012d0ef6042841a876b017c1da43bb80be0ef211dc05f0775017602e823a827b016c09e413980b604e209dc05b027504de02d81368833021420c409980fe026217cc62b05f10bde31582f685f718ac17d44918c521242247c629091d1236314848c85eb18ac17a441d810a1072322c6250c8919b632e866c8617198c18544e58cc21392270c66109c10c463318310861f198c187430d8cc60c32324c6250c91122e314848a8cdf197433746738cba19ca138c08304e1150e31385428a7b189c29e453f8c4e14fa038c06300e11d8e3de87628d931ef436447878f7a1e3a3b3c7cb0f911a163da86848e971ed43b346b98f6a1ae2354c7c30d511cce3e1874a8e631ccc398471f8e661c7a389c7330e251c1e39987068deb1ccc37a46df8e661b7a365c7330d951e163c387848ee71e1c3b9475f8f0e1d7a3abc7870ead1b763c386dc8f371ebc3cd47558f5e1d523a4c7af0e911e463d787908c2b1f5c30a47978fae1e5a393c7270f491dfe393877e8efb1df43d1477b8f421dea3b4c7a10ed11b9e3d086e68d071f1434147378f8a1cda333c7d30ccd1f363e886668f931f2433347b38f9e199a344c7cd0ccd18563d98614801b1a2400646878d0e0032342c68500191a0e341800ca0db0c240da82ad06613e8e07d805b1f4541ae0288126a0cb06ac8325033889e40ca7c1c62b1f053fe63308ff88ce319743384f6b81163daa78fc0671e3d3c760768f1c9e6303c4798441f811a107a053c087014d028e04380a2884302342104425811a1092121c06504850906032824084f3022c13c4273811609ca13ac08b04e909de04582769e2b022c78a43c180ce0f0203cc06100f1028604380a0813f021c04f40a5810e02920a0c063028101d6030807482ef02240bb4175811205d20bdc08902f50f0e03383c2878b019c1e24f4f86fa3d3a796c0471e593ece0768fb29e73012479c424780ca091a834c2c91f9d419e0ad81e2827f) (ReplayFast.packedGroup 6 0x19c03182e7245e092c1278e632436378a91cc5a510d948be05b80c705ce0184007801d046648bc643923785ba21a2917c845044a220a915cef9242e3a843298809018e02dc030800f003a478c2d282e7046648bc91592358492092c65b5233a2a648c643382f4a45f003c00e8233244b02dc06382e700ca018472ccca1244a3962915c061191e093c063800f003a42f491482331ccd486661c814d18a5478612781591b01231e62b814d1879202677c921724323a84032806300c2003c00e8653118e47846508ded245208cc4048e59029e38b41b4922584aa39f2404c7ef00ca003c00e82331012089472c522380ca018c030922318aa05646a7522380ca01840a9814d1875232e032806300c2232a8f0c06700ca018c007801d0ffe169411991e124461fbc40482251bbe125c72b51e1801e0074119806500c60184402885511d60894465cc8302a6377a463d22523c11ffe3ff88cb11d2130c46348cb895a12c446547ff900e1ffc2548804a42f03240629216a3c33be475080c9018a02dc030800f003a48ac289863b23c2194c65b8249191e08cc2d28472a4573be4750922aa45b093c6fa522ba3c60324062922b242e194a915c00f003a169411991e1049e092c7334ef99d420194007801d10ea48849128e9f04a6092c77c8e75046648a62d291e2a44f42f4762522590ea1fcc911c4ad10fd4886033806300c2337c631849719ad487616e88b4a4333a8490c921ca43f125c463521d80c6019c7718edb1bfe486e24b8874a43303240628657242f18ec28952159982054462c5211a41e484461f806300c2484e0a48c58a423018c907806118f1483e907814f02aa354a907cd710296374a906c05d0d8204f28fbc01b001e04b2750cea123c5390e0a78e429def07ec19181f49deb330c6ff814b1b593a8606291f70192144c2018ea1241a2212751c8d102362152750c0c9018e019c03285550bd23a6677a8ea11d32155c7514ef5a41e3bd42ac8ef6a41f156c2af8efa9dd33b6c2af8ee8a41b0324063806700ca18f4905c5e70af948262ea866c8fbf0d4439887dea40f092465c520583ba21a28fed1ed075547de8f191f70ca2127c1fc91fca40731d41288c76a403031c05b82e6a3ff094c12d8e24a3fb0bf48f0887f063647f428d87810e1621147c18862a3fb006c007812d043647fc90091fd0fdd4806422811b240147fe10d806500c247fc125824d18952076408881ca403086c112855311ad47fe6cb8d7d04ae36328fec2250aa620228fdcda3187a094c6c651f9a31a3f428fbc63b0caa100c26851f580ce018c0308dfb197e053c71f51f390161ffc1d98804a3e301940308c971cf2095472a51ef849e092c72f51ed80ce01948f5c5330af547a60338061197e092c73651e7849e3aba8f2c00f003a08ca8f1c0c9016e11ca8f0c0c7016e477e19082e2a3bb046c09851db881201e28eccf3b23af00547d251d586de0f2c1da51d380864702842c049210938ee22e83c09c5f38ec1278e2ea3a3033405e81faa39f0aa406c86aca39b139c1a251cb89b605a28e4c1b301f604f28e3c3850c4547162748f28a3870aac02e51c181c201d28dfc459070a10828dec7b30f3615023b8c79b0ee146160b19184941f46f48df89270236283a8dfc117023a265a8dec94913a20464560481d8fca200408e87ee902346f4408811b103946f608c8117109d36166c28d87092e35328ddc63f0cf118c63188642a043408420551b9808a01da8dbc61105f146d61c791b38a5e14f2302c6050c0e46428d8c1c3227946be2e1822505f21c3c38887910ebe14fc307848ca33b14cc8ce51ad8f661d5421951ab8ba214c42a043a187360e8401651a9809e029a386c62b0e19469e64b8e83079e3a128d2ce771d0e16c474751a38f0e1eaa8d0c63d0ca9467e08c9192a33b16842a5519b8446150a8ccc0c1232f008c7d24d619ae235840c18cf490f30bdc439c7130f82191a433c7910e1d1c363868f8290a714bc29f4849811a022428284ee904318947f0859b0c891fc619187f0902b104c2a048038b2614fa3fac47b09191fc63f488670fea212443982ed05ee1c443af919310f11fa63f488150fe2047440148158232045c42947e98fd2205408d8820a32b07646bb519388f2129c2465191891a463e17b918d8e261d828c5c2210f1d462600880230459461e3d9868f0be546162e08267062216cc3cd871aa3071eb43d95181818202d41735105a20a16ca8bfc7b322fb1a3c2fb517b8cc61d9a10cc663043145e62e287cca2730dcc89c517785da3d427fdc02f00de3fec3d05175818202d417151738d1e1eca886d10d0d1145c688e848a9a5b0614696430b809e028a143c62b0e161d9c14382fa8433170413387c70e2a0c2a10bc2170432188a8b7c08305461ac28b6c20d048145ae8918325014145a628980b908e1459e0798470a2cb021422186a8a2c7096c746516181ca0a4c051515f83920c640ba515d8c6a19ba8adc0ef038603428acc0ef22af0714068515588ba0f128a9c5c322511f563ea87b6a2a30b6478d514f8d1e1efa8a6ccff02a6339a8a5c2fd0cad452626d8418a28f15cc12051458b620ef28a1c1b301f605928a0c2bb068144fe3c287cca0e700fc839513d81160b04068513b8912132235bc3d9091201bc35b8122a2731a0c34a4fab80b6))) (q (q (ReplayFast.packedGroup 6 0x4ee097806100ce018c62e8d89027631f40a481a110023352105c03701ae423a0d0c57f00c2019c65f849f07c21d243df86490ca2224a09dc06100ce018c62e85270a52335c24a8cd4825f0f2406480b708e60f8c0d0812f00c214a48fb8c36825f355428b83e30276082c1e4806700c206c40978c3f197e32f4223836f0b721dfc61581a51b911dfe35380c9016e018402b801b00fe035c01d86b305620aac2378cbb195610a404c817f0306457c63645b980c2019c65f806318b2126c22380c9018e1d143bf83bb0a0215542af86690bd2331a097c3e300ce018409791f7188504be10581a102760f8c0974229a29e17ca097c06300c208a40978c3318ca3724328924a845301841e691f7188104be24d80c700c20074114883911d6312c6188dc90b7204bc18f8cb904e632ba475c00f003a1944116832105fd20e6007801d053a08b2114c49b079235140308c4b1922154c097883910aa08a44754d5587c6019403091f718750f8e033806507c635548fb8d909aab0f8c0338d551b523724007801d064a08b48f44d55818e019c8fb8d5706c635526abd0bd1aab093c6cf4d458ca24932626c2830135311629491e28fff14cc2a543e380da082c0d0813b079e0f541f187bd893620121f1c49f00c6006c0078df91aaa381c328880d0c921ee438581270fde3f4418f87f682770f2400f800f074e006c007812d02750b960318061036206ec628413b8852082c6ab84471a8a068427a80c7018a02dc03280571b1249a40dd849b07c61ef41ea8d97086a10ec2948dc31a0635e404280d5029e1ffc127813b1ad2368c6d9831506c60b9419290d28f7b126c0dd8517088e0324063806500c2015c61d9263189610d421d85290ab6311460d8c370f7a035c3a0873f0ef61ab428082b30cd2179c62643e38416355c0d08d4524d2126c1c3849f0afe194493383e30e921efc32488eea4cf06846a2865124ce0f242d6854924da0194937c24f04aa35f2936c0651b1a49ae1258d80a4d3031c03192691dda3542934c06300c230cc032824f1a9d499e1b19200a4c701fc0428c1b08723112921c6511c3b0f2426a4dbb86ba48026abc1a104160f246c491f700ce14a400f800f1aea355c1d34db1818a006c1a2831f02ed355e03080671886018c6ab814f01b606ec28b84f5018a10a421a843b1b7633ec0428443005e1ffc6b28db121a605fc84b4db180c2019c62180db018e02dc02b830706360c7418a82e51b62438c6cf47ff829e036c3ff4d458792068410580c9016e019c031801f001e0e9c214843b24c636a46fd8d450376387423951f58e260bea70ec06100ce32fc06a80631bf614a48fa8e3f24861ffc70e5263a3ee0f240d0820b019202dc0318d53093611cc29492111009487631986468fff03ec3ff41a18416499c92f921d1b120f4c0d09263049e36820d0c4f500ca06846c952678416362427a806700ca499c0d08d90a4cf082c92f8d8909ea019c93381a11b3d499e127921ca4cb093c758521d9b124874105926389ea06860d0852aa43b497c10584f50792019c0318061187a310c61f8c330936487406480b708e649861b2852aa4bf031c05b91dfa3be42f292ec495100904be00d800f025d496e0638eed1dad3ae61278eb8a4b337d41278deca4af0bec92ac8670a8531261e48c488b730a5c2dc4e91849e3a42929c2cb049e22c2920c24b1cc5068600d800f0342049a7fecc711df30c740ba4caf995e09fc41c4eed86c642f275dc2491965372600d800f024d04be192812e9b7f18ec3294db9818e02dc171420ba3ee082a439c8731fa1365677690c11d75082e03080670416310c6df80631aae36242918dbd02a62014400c4a3100136261e491e284170f2406480b704160f541e98d891b8e41d46e44d898792478c1e4820b079e0f4c6c485231b6e01947fe8ef89b1301946ca8db91ffa092c6c44c49819202dc23747ff83064902105c06118920f2410588090ffe135c623420b80c2018c6198527186e49442918c468413082c1048614a4a30544927c4971009481e299854c994b481c652524d8b5a16ac29985508f9302043e4524b86460c12924c74d0dd115f638582fa8af315f430b8578a48f031405b81faa48b49141ee83d31db9491676c83d51dc93ff600f800f1ff947c68f791f0a487006c007819b025d47962a491e4a48300bc04c86a10d7e04da847c187211d384e9208e13030a34aa920c1870302346a91fc06700c6375c0a58d74a47b0a6c16f413b856204ea91dc3730831319e38582f4986b08947c14c21983e30dc60d81831869307e60f8c21030a319a60fc1870302307a91cc2290b96150a917c0c5016e07ec908508f8132423c091522b8c761952914c03500de0e5439b8694a337172c8cd521b88f2127290bc3b31b51484603180612421437e2ce8cd89df3364c1258d869d430b7465b4e5788f2122a6efc72911af0b741ab48b9892e377a45ac36f21bd22c6033806500c23274427ce5704aa39ea404cea11df2485c40486532456486c45a92170ca648a4007801d0466031c05b806505ce22c442788d705ba089472948b5a42e194c90d9229018e02dc173922f05ba22e425088b4a45f003c00e823300ce01940318e7b1bce394c24b8855044a23aa457c2dd115d486e90d887f095221d290dd239001e007411980c7016e) (ReplayFast.packedGroup 6 0x31403181a109ae06ac0d781b11b9a0c5470244d780c6031c0628ddb036e06f46e58dd5062b0c541ac8340834314a403180650342373c92f824f1ba106861e783c900ca018c0d084d71bd6497c1278df289af018c03286a51a12497c1278d0c8343055406d80310a2e06842148c4885cb148c294806300c20d7409d812f0792314463182e50c9e135c60e464f888e018c03080b7001e1a948b58c2b18b610a421b8c4f06de317c07c818109b610643a8816689af018c030835d0a52148c63182e518a2145c097803701ae061c26b827b064a204484a44d780c20d74031806518aa08e406380b711d6314c124877f18ad121e1248c5486bb0d741e48c45025e23640a5813b06ba0f2426b812f11b2052c09d83cf0c9e0d7407b82390792031c03285170a461ebc06d87bd1d2a093c37d84868f7b04bc46c814b0f7a04ea3d7c0651c52497c3d748d98c9e0d740978239027623640a48c2d1c3930be0ca80a0985b0f240308651188a32ac1e68c7a91b30d7409d83c911b2135e63684d691b3193c1ae82390276018446c880d0ca22014291849b19a20f3467248d986ba0f2432084d48c9f0d7411c92430c9d216623d848a8c9f0f241ae8239027604bc6178c2d0296007c00783ab10b247b432784d490b301940308cab10b2156c6228c7490b3236408d8858995701846228c8098db1ef44044c2f825e0524616c35d047204ec1e4801f001e30b432791fd23e530b61e484d506b91fee3368f070c8d1fde01b81a08fdf170c2a14521a27e14823f5c52321911f9627481768fc306b406f8faa8f5f093c71a4487835a03dc24386bf0dca078c0f28187069a42f469f46fb8a2e06b406d80c7016e003c35284870d7e1b940f181e5049605fc1a6809f05ce0a747304487871243546ca43b1890e188a1aec35d02760f3c1e980650df604ec6c4812f06ba052c3d787bd07620f241e980c700ca1a943f087fb0fca38b485e824f1c711f960a587e51b62141440787eb0fee0c7c40e47eb82c2031400d830702ea0c943f787eb065a462a3f2c111034e1f9441cc1870302347a3f0c32310390ec611c926107611ebe6c4813b06ba04bc0a582390a4e4984402849b07611bee749925b1d710ec609d83d3018e019474f824f244d0d76097835d02760534927435d82760d7437d83b110091bee1ae8061025e1bec63f823902761f840d6806100ca328407b83c9018e02dc02b87af0d7a30b47d480d701be30bc65b86a5199e0dbc01f8839195a0a4c1714c2d80ca018465082a5056232dc6dd8cca8df70d7409d83c9019202dc37d847291631e1439746fb80c2149c3de8cde86bb018409d812f0792031405b814918fe0d740fd852719be126c751435d8df6478a11cc12f00c208e41ae88b10296053466048b186ba04ec031806118b20f4c6fe435d847204bc088835d242108e61e480c9016e11cc45882390276018429485271982330c249880491630184031823918b204ec63c9251100a330424d852319851a9606480b720c508e6035813b079e031c05b806504723a0c12791df1d5908e611c925f23ca47c211cc3c902760f5406480b704723b841f1c43508dd08e609d83d5025e0194746824f1d66092c73880631c0203dc033924500620f2402b808508820dcc11c86bd188a1ebc722423980c638040328e8d018e02dc02b8683107208e47538fa9052206b40dc82df1c8a0d8476843898376126c09c413b985a04ea1aec3c9188904ee09d812f00c6019c1c48dfb02960d741e48ed923c6149c92e8eda87130d7409d806707120f8c61686a51d7a0f7475f806700ca39ec12591e51cc51a9661683e306ba04ec033806511621a941ee8c43849e3a6a620c435074d22c61c488b0985b0f24622835c9163479445847a18506025a1f1c13b07c60d7237dc1ef10390f8e6c485270792311493083e28d4b019c03286fa87c70e24033806507c63adc35286fb849e3a5a352c06700ca0f6474843e38a52491a1c4c36924010d7609d812f00ce01941f18e3f1c5630b471b835d1b720a64352435d80ce019471580311a5603541ae83890d42025c13d88eb0d4b092c711438980ce018c6eb80f7022248fc35f90d52182391a1aec0671a56018c6eb80f700ca38ac088923f0062031c06280b7003605fc7098175060e0d7472381b905624354361824b0e4a388c198834d05be09ec14883891c610d7600d80c502ea0c1c06380b700ce0d748af8e3120160e2603280671c56081c15580d500fe0f2402b801f001e3fd437d86fd0d0a1a9412587a104a6388c21483891c9e41747244c2d82760f8c0328067049e38aa615c0c5016e006c007819d1df2027a458d25300ce22c21f1c13b025e05541f187e5018e02dc033800f003a0c94171822d24a622c692088b091d7003c837477f86c60b7a1f1c17f103904ee0338061025e031c05b8cbf02761dfc63e8d8907c6035c06f8c2d19660d8c91e43e38a2e0184033806318ba05241f14801830e200241cc083040e1a0a400c0d701311dfe1e491e300ce01843bf852919a91dfe033806100c631740a688048b731ae436843e380c2019c0318c5d035a03dc06380c507c6078c37286e30d7e1b3c86a8cc906b20d04183831520ca31c21f1c06700c2061c61680c5016e019c030801b001e05fc0c08ffd013d06860c39096827704ec033806121bd)) (q (ReplayFast.packedGroup 6 0x17d28fac14b1be947ce05d80cf08e547c605c80cd08e52a262dd8a8890a748c4429472d85b23c043968350a2270b648a8876706521ea48898f7286ab1cb41aa51ed85863dca8f4c95b185a2cda8f2cf7308be370a8f1c4570a1d10be209842ea3b718ec8a54f158c4e3c528c7ce610a85375616a85f89763046c8c749a182363752261c4c3174a12b44be498193422ec42538980a3b316946df472d8d1e1cb2622c5331889473e2e784f5202923662cd82dd11b147360848142a39718fc33d51c78b9e0ca47b9472b8e56199a8e1c2d50be91e0e377873c8c6b18d43c151c185b2460a8bfc2d922fd268625184bd1341130e25484c31321422600a9088a37b13ec7184fd386523f4a8dbc2fd245546d61c5906ea0bb046c82e42d78b4a11aa166c2d7059a02ca8d5c2d30be9464622b8420a317129459c517787163da28b8c4f50a3545ae3198b36a2d312fc84b515d8a66153a8adc4f50cf9423e0ee835689bf13d426f4ec5802a00ac1d34dbb85aa0a2a5ebc0b5018611ca5decec504923a7a260cbbd1b7613044ce85c917992ef65eb908f17792f5e5e48bd7095e2e9a5decbbd09462fa28a9ce8924ca33022d9c5310ba216ca56bc63315352b468a98ad709ee2b428a9c4fb09f22b22324c6250c91130626284ab098225fa7a8c62b1ea12fe6330865f17f1453e330865f169509d615b82749f37048c7cd81e2a28f0cdc33e4eff86ee10823b6c4f70eda3bfa87fc5bb21fd44fe3ef866ea257088417a45778af615dc22e8f5aa253174c2a086030cdd429633090a4a2331d9c88bc72906ad444e2e785f4a1ff171c5474f1185060bea544c5c70b862a22633cf110f72184463350f18c0e48c2873cf6d236d4396036815e94db11f453650df88fa2f3286ec11b091943067d2857aa17f01541d550a588f641ba84bc11b0c0934fe071809e929b04644a6453781d634fa0b8c171067e13b430c867c8747154c2a683a30a6d425643382fa8e571cc47f946c98e561b240af508f894a12ec5d8506f8c5245c2831c62920c61f32833c11b1239418e3af8c2ca0bb463c61650158c7619e2053c04d014d0e0e1c191c6a01747d4333500988b203427fec61909d93fd608e86049fc304bc4364e3f809a02826bdc4ab141118163028e3e9ad735ac6bd81831a093e3e11291289eeb1c44389875f0cce182c2474d9f823a367c2474f53a23a12427a4c37d08aa108250dc4a514353c5632f852f0b7a3c1e7a9853e9df3197c29785bd23793b860ed81d7135d375e6eb89fa9d7303341a44ea78c4a189c56f48b191620d5a3b6c76d22253a8e014801702593a6e01383449d2b16742f9401f803e3a523d3c7970f4d3a5606484269d233dd48434e658cc618ac8bb4e618ebe1e4a6f5c45905863982655ccab0bfe18042da877109c932ae3e38deb0ed632aa730c2790056109a318c5870c61391e2cc86429c8b071c08281769c7f191c3dc870b0eb236c271dc49f232138de07884729c5f167c2998e2e8fff167c3ff4e35a23a123a718c635241138be31e857497b717545ed4e2d9eda0bea496c11d023624b26dcc4b91b712f9627e8be49c53047408d891a9c4744ac1ab4e1d802e08ca703d0fd1eea3e0a5eec5d117b91f563ea86469c0b047409844b5896a12845d9422b874608ac2a84e018c4a18a45624df98baa45726f9c1bf01a119b62ad866c9bd7197c88b48218c5e20826edc2dd2249375e0ec89769bab12446e6d18d05f534ae2c88d2a9b9712a45e54dc984220afc13c4dc38c7619f26ddc4b5096e12845da4db9896a12844bf4db3895626420fcc1bf03f136c62468d9f8c260bda6cac66321fd19267f086489b2316049194d8981ae4252072c0e5217d068606f81a08fef035c3fb4d69a3fe38ba6abc07f239d355606d90669a8b11448b44c4d8376439a401c5c310051ef604387bc807300e46264d3f85724762696c1b7239534ae2de91b49a3f0aec8ad4d0981f64022672c03721c909b6156826c8f8b11043e247c3855e1f0a3dac02f0f69084e10982428fcb072c3f24801806e2002667c5bb2355332e2c0915299930b1c8a34cb581ce45aa657c1c52149201e0e58806995b0afc78a4cab8c1e1392646c081010643f2636c45f05860342631cc63191a093c7324c638492092c65a4c5f88b643c246dc18f023a236a62dc65d0f65313e2268420989318ac33187b2988b167c32985770aea0b1422d90f11f22153a616c11b2325200e11288029857197c88c45cb8b0a088c2e59128983b0ae412249d1804e004c11949c181c64052474c20d048523662fd914f0c91235622c82c30bc9144622f81d10cee1442427c207238520e641c8d2d1c2920468d185f4900f04348e647bd80c203847a447af8086101c8e047a1880a474a3bfc0e121b91d4610782308cdb18bc7c7866c8df70d2c18d83488d4b159471d42958a92015414a82308c9f213c12792408bc7178c4dc82251381178e110822313a117862f080cf0bc5172625384ad09662f5a26bc0eb23b50d7603c8077017a005c7ad43158b9214f2172c2e511aa12ac46842e5896e1294474413b900e1284402412f80c604bc032835d02760b941e98ded24be48b2172c06300c201946308c5507960f4462d8c6524be315c8f282398492314a097c12f1b1106860c387a0825f0d7411c813b025e0b942918529018e) (ReplayFast.packedGroup 6 0x18f4622449d807a0f441b7853b09120e5a1abc1ad24f10a161428356850f388c7e842858cca0a14143911686af1d9c34487291eda3c441ab44618c523d4a1f0cc2d05da2ec209ac963026a2c8c2328b19167e12c42c38599160e11843d587b10ec61cc41f084e109ea14145a5847d093a2d842ef8fd31ee5138631d86790592370a1f0c1351646119458c8587111a224491885090b3a16645838dc3065211843d8873112c60d4c39681d707c2294a230c599160e161c31d81351646119458c84610a4619e42e7859d179d11862fc8599160e161c31d8963026a2c8c2328b19167e12c4233846109c2224444686530a5615fc28285091e022d2c0688a53067a0c9457b817913d2075c0b18e148bf3166458385870c76258c09a8b2308ca2c6459f84b108ce11842708891111a19ec6e185cf0a12148c06886530bbe15fc5b083c50bf20ecc726834f1ddd16662c3863b12c604d4591846516322cfc258846708c2224444692870cf6370c284852301a2177c5b083c500f20ecc0368cd48b0f258c09a8b2308ca2c6459f84b116ce18cc3a48b671632166459f86430f7e1a3c3dc870b160e2a947808a530b0e3f4418e8af68b0f045c1f0c32513d108a67b38102826b04d42e28b3f12c6173c3dd83e116ce12cc3938b610b0e08a431847278c7e177c39347bb8b9e171459f8b19166245dc3ae868f1d291c9e2e28891111a0f847848b670a1218cc33e833f15ee198c5da8b308c8718cc259864287c317141f0863b247a133c32991d90afe2d6c09a862721b6179406582c90cfa14145a5914f1bb62c1c190831b06462a94529822f15ee27a40bc822505aa058c70b413587c217143dd8f73202a1414291914f1116258c80a8509028a148c59f83e10852138458c84b10e4e04d2445c3291122223423491d9250e2d6c58386271ef91c9e2aa8b3f163211bc1e283b301da393466a814f1c1104d631d90150a46258c284814508520f842828423169622444468f73207e2cfc334888f11162d8491e8b1908de034c076806d1ee2338c65b8cdd026a0aa420786b30e4e176a3ddc5c516ce2cfc319896309661d2446c8b068e930c8c94589e887c3258c283845308c619e480a91bb16322cfc3168b6716c212c42cc83b31c8e1efc3a4806d07c11dd631f85df0cf51dce08e8fd089c322444468fdd09c219e433e876f83860b240788fce89c32cfc7c28b670c66138458381ef12c627a4259928a89c33e145b38b3f0c661dcc7c28b67167e18cc2828b4b08fa453c27a81d30f721f04270873113d23fcc1928a5289c318943b784e102c62bdc3b385c7063a294a3b9c9a50c8d1dbe312876f0eea1dcc3dd87310f9a19142f883569f0b14947ee865722960d945834f6f9f0a3dbc7e8514b869a14947ee914aa51b07c49434fdd8c762d9c9468b070c7e2d8431681d30b0e19143dc87c10e161cc47f98a53064a0c744f48af7154a3f747e8528d967e18ec5b38963096607bc4f4862d2517258c18d8af7154a0bb443cc11710f14a2615e9158a50f0cec19c80d0a50b076c28e4bc78b7617145e34dab9b5633040a58dfca507012403b5281810e023421e40e18c32186c08740a381c2028a93fc1550292315a93dc6cf0d29484e196894ea41f06fc1a24ea58386069a74dce81049632ea145c267051539769078c79242630fa6a0c2ed24f534ee74d82729a5f34bc7528d410502399a697cd2f04fa0a0c69d4d2f9a5e09fc72e527d865a290a93dc32d06192f2e0b68bcaa1e707241a24ec1804e43ca74ece9d19ba093c7604d59a4ee35dc623814f1ab149e607b8138a4ef31fc63081551bb131fe0a4814b18fd49d6160827895cb2b9451f52738b6209ba700c62b1c013d567668ee30cd63b9a278c48502da3d548c884f09eab13ac276842102da3d52938c6190aed49b6018806ea3df17341474e078442381a481c903191247bc72a526985da0862929c2211f053ef65c8832d16f10426084862295cb2abc1338ae4809f013c7de49039206494a933c45108d9499616382408ff718bc3fd4ff19d1239bc1258cc09eef0cb47bb8ff1061d498e58385d71609240e12a8249192d23ee48188fb09ee23ca92fccc524bb3acc1278e8c9b2b18ac6ca525b865a2bb292acecd1d620d3c72044c39b72130a929ce7923de32c2081c0530259040608081030c45460e17e86548af7167c31e857a976f2edc73c8253196143e61768af0979f0b742fc48af825e22ba5e5c48509d915f62be87a8976f094412d8c96976b189487c4baf85ba460a4c3cbaf130e12f425189a8975f2f3c4cf84b1175d261e5db84a7130d2eb62418420934b2f2c25284bf134926165d68985097a129c5da44bb8976131c4c84bcb979612cc4cd5251894612f44a2524f9662493c4d284a31305493e25e84a717652eb65e6899d09622eb24c2c9850946269a925d25505e920d60978834869302ec05c8348a48f14bc2a0524585760d22921c47b08f22e4a920c223146d48fe31e923d899e466e2d186528b2f0e3c2cb919aa467133c8ed4a6d88f629b286fc47b21bd48c6233846101a11dc63b88f0aa1e343c429f47d58c5e1f52916c2d504b9489e399869c8d03173c3404fc99f921e2a8e3c0b30ef613fa2fac7950f1a1cc43d48351238e17d2904c57f236d47fe2e98aa4a35f164c8d74a41844a29028fec2dd0b26)))) (q (q (ReplayFast.packedGroup 6 0x10c0514a59809a448a51aca59044a28d26fac47b0a5e0e4418a84131f91250e314862b1285345670b8df51a2918d62c085d50c69385e0c38d149c2b061c0c08d0e9c23125c1ab47dd8bc2179422f867c8d230b0c13c466f8cbe16ec337879b0a8244a42ff86908cdf1f743d985fd0cdd383e22783c49c1338247388eb304923a32704ce0904ae093473c4e099cbe094472a4e05a50e19f2694c0f10a55346668c8185030234a268ccd19030e3842693cd2719f537fe8418d77802e01d26b3ccff1ace060c6bb4d659ac6060c6b94d279aea060c6b24d159a4e060468a4df9805205026fac1851c1d3796110822315bd37666ec8aa10442293a6ecc225044628ca6e7c5c72249356e8cb80d09a6f093c69b4d55a42a056c0a78dfc9aa335440ad814f1be935466aa8c568c6735440ad86329aab054465b4d51991e05446294ce5805e025a671c0fb0271337607d816691cf06b40a788e69987432c1b54c678a9208d2622c44d08dd2f3e1f283be976b0dcc22083b6976300bc0374b61817203342374b5b889a3bfa591c1cb02e92c1e0e781448ce319c493f8c3c95ef020c0408d10945303b486649fd808e152c11949e9945224a40ee89fc934b03b4203847323a611ac488c44d087923f6299859f0a99084610882bf1f4923ee7c8804701763cea479c24501960512471c01300e9237622a837d078d1f7e6fc82dd0fbd236615e901f1e5523461bb9190917f14142764645858e0912301c6450c0643c2322cc670c892296163916c846b015411a48a18d961d82448c457083d13fe27f81670d9e1dda113c2271f05223e0348bb724b9223626d8e189117157c2ac8edc910706fc04480f11f5d21fe0df817490f70dc4020868690f306640bb48739f0e090a431c03101f2060406d816724f601ba42fc3c70056090a42ac1bb092a49e2411c44723a9203e076806103a240f2406c44106e60ed2404c3e52119201607c81ab02cd1fee1ec842b21691f9628c81b11aa91f5608287e48f83028400b84208d6f00c435b47bb837641ea3dbc36f079612241c947b1880a03b429192668e8f039c22684370142005c20f467182aa053c6a8466d8eb21d1a104c20910e918ce0a78de48c5f3f4424cd18d026111d6194915a8413082427a880910fe21143f988931e061ee43ac91dd10dd082609d84750fe608248a3884510c60f8443742098fe621fc9028209016e03140fd87f300ce018400d800f0c66082405b80c503f618bc09d87f30932018c0308dd318a2094c18286511bb918ce24d8c7d029604b46ba462f80ce01940318dcf093638aa24cc62f09322112317c4750c5e451c431462f90fe12b406280b700c6018400d800f03f604b46ac449990fe12b44118475018a02dc033806300c2126431781fb24ee18cc45f81dd1bb2126c72646338c6621ca317c06300c219f4449835f0c6649dc439449985da04bc6df886d23b2168c441888506a308946c8420984121fca172c32b06a1082609d847510fe031405b8063095a08243d892211c16053c72881fb06be19f2104c80909a504ee09d82090c82134a104c87510fe082442d885f09f62022104c7c1111904ee8fb80c9018a144c43f806700ca018c407865d0276189431782e522161edc78287bb09f619c49108ef11d3e382c6ad82b1093219b407b81b9029604dc10490808f7704ec40782e522161ee43ac862f23ee03240628513016e018c03088550faa224446888051ab2046c0fa8873091a05fc23b87ba8fab04bc033806500c601847788e9f1c16337c6e287fb0faa19b4224823b01ee06e40a587411eae04e2172c2e5027721fc407880d027613ec250880911b904ee406887f11a212e409d480d901e47dc06480c50a2621d443f806700c613ec40492211c16356c0a5880c901f217c479887f101e12b43e088e312211f0643f888b10111d5e2e287568f63019c0318dff1dc6125c76d447591b211d417284750f6223ba23ac4750f82202444947c188ea21fc3e0888f11dd1f063e084751125208e03380631db2126c6fe47c190fe13ec31d88988f77208c88888a08c8f191c3e0873111ad12ae6ff8e43198511d623a80b7018a07ec25587f28c5b3b4c2af8eca895718b432086470f721c2c180801b001e48440888127108a3f4418f886288eb12ac47d887f05ca18b423a86468e2f058c7fc44ab908a21fc47d89a50e2e12ac26288048e2f13d431686470f721d6438b87bb10ea1fcc40b88fd10f11eee316831b114a0bb443d880510f2208a38bc62d0c8e1ee438b84f50f7621d443dc4f710f5229645084f711491eee31f8619222213b40b087bb0cfe0ca4431830d85da0c324d2c88b10fd21e6262887891c748743dc875923ba238a47ec61905da218c88888171c0a21ba336c55f0cd923ee46c889291cf036c0f08fc500dd223643f888d0192031428988ef0f62237400d800f101a04b4269811b1b89236643f888f1011224643f88fb09f613e4473488f8c76222a446c91109f623ba445c87509f622623dfc14b0292320230ac66305da18523decc970abe32fa2bdc53300ce01942bd47bb8192031c2f247b185ca237425088fc834300dc0d0435782920d5a3d5c5bd248d1d262de91b28e5b07443de403981b200e2393c0d719c919963158ea68c8705347dd463180b63ea22fcc1af21c5166612591e08b0f) (q (ReplayFast.packedGroup 6 0x1e269bc24d04a233b47968cf29a631a2c4274c8982a233fa582cc8919de34c460d8d371a062c1469b8d031912352e1288cee9a8702e406591de9a6f34c460d8407017201e2698cc8919de032c1278cf31dda33d2693c21704f134561f68e0e9a1b037c06e8ceb0a6e306a644c0cb1f4a005405c8f3b19111dee7d28cee8a03124c41185010ef61d02683c3ed1e9d336e24d823a9993100c80d4c899836032c7c88cf519da09547768cf285230a441714c8380ce004406882bb190530a679d8c1a8a6f30a46448d03208633b412b853719e532461f88d771e49320e2f78cf2985333bc6448d03185234146418b05960a33ca641cc8918f130a66778c29192233ca614c2bd01d2320c17346eb8aaa0afc6788083057233cc1638d0500b60a8406780bb22de0aac354877d0e7e1b8437585db0bde16c46818cfd0ada33ec11d83bb07920dbc614846e8dd7033c06586690cd6340428985170a4e148c6758cff069e05440f240058372016c00186ad1f861bac003805c8007000c002920c998b0a8415c8cef040e329e02e86c1239104260838108993f06bc15386a88557020c15686ac854b0a941558cf3205a33c264dc4530cee148c2894c9986fa3c7a649cced04ae33ca407c447101e3402648d043049233b2644c0e9080e01e2641c36919e931e62f78d0298630944124824f1a0633b47d98c1a96b710d45ad480f888233f4046880e985310d467c4c2789d23d82611c25519d92c16126904b19d91a9638c830c87d30fa43524af59a2a3582579cb03065a2bca52bcb05065a2bd2522ca4524fa295a483c90712cd2f5e7208c7902a6374a5c8c15302b2056c6a5427d97220a0413e8d0c9723341c13f8de2937b2e444ff811d156526e6476899e922b24545eb89bd023626e25ebc117023228da48ac935122a0474497457386de44c222ec45d199215cc01583c6875b01541d64a1181aa3fea4e9c4371e91253600483b4925b24a47388e8d04963312494c92904a6093464449299caa096464b490f9252284408d89d29217242c4878c2904a23092487c25304b634c2485cd431a6e30c2484cbb724bd241e9098950920335a49018c8091db24b44a689d691c328a43bc40c3a3f6030c625824f1b2d030e061825118751de664888ed0ef2238464888ed0ef2321a47cc9210946248a478c53b175123b6648825704b2093464a48e184a2320a458c1dd11621472464c323025501ee075807a912f03ac03c4235875600ac11a488f80a64002444c32d1c8d20e61f2854a8f3f04747a840bf9072359a008c59b002202340448889017e13bc47c40bf80222384008890f0cbe1e7c480862911e202fc25084f70fa52226008890f11c21e7c27a865f120218a405f88f109421f4a061c25304b63632008c0c3004a00447ad8011018600942bf83ed1e992106140827f1b011e7e00880c3004a225c7ad923f078d180e3138ef88183186c30f8574817f16ec48740198b8e4542008c0110032321417e4019803202fc06180b50182356c642857f018202d4301477984a6096c12c8e528c070b9c44745eb97ae0e7c9404011802245d42f5831d0fe117ae8c080118c0600422c1ce131a4d00462c18723063a1de419b8011004615fc11685eb236e21023bcc583018202fc37d45eb810e022c2f3cc270bce308c13e8c288bcf09fc1408c868b07225c2c180c1004615fc2f3863b0bd614cc86045eb9ee6030c06085e48bcf160c30185e71112030406185eb004609043bc8cda8bcf030c06085e71c5d1de62ad87788b07180c2c14723818202fc3f883408c0702d40088f3a8b07242430185830e461de606080c30bd203040118241011a327c0458f03194e155c48545838182008c120808d011619a42c187231926327c7818ca708820dcc2ab82af0bb6241c3cf873f0b220eda391c55b1111160e2c1855b0b26241a2c1c889004202fc06080230482160c0a08c548b0703040118241011a327c2208087184a0224634808b192619a402f80c3017e01f407d81b30ef2328c33b8c99055a0c242c184971942148c28784d902d21b4c05980d921b632522c1c08b192602246348c9906120ab40d980fb011a327c2208087184a19a402f80bf016a01f42c183c9101a1cf43a0873f0d9e1c8c35681650666035c0bf834d03e631d22c1c8c90b0623b23bcc08918d206cc0468c9f06e6110401280110936136c28187790eee1cfc3a683b508320f241e684290752326a781cc930b62329a654c18303c5242665489090afe18f406180c12332482a780c0c3017e144a654c9092412321618d87f09213164c4844c27984e32141418ca88c0703040118fa5193a00443014cdb99b6156464e4603849a08cc6454595805600a417942f18b2a180a089c2f102260bda77fc2931f713bc649f8957023a245a56fc4e91e852b6656f8223147d28f656c822314793bbe112822114fd3b7630882f49d4f1cec3b24e95a06a2032622c43701ce311273fc69f100139a628b84709cb7102c726c0e7087643ba4c8c1b924f125164a28923023a26423dbc03f0f6d0c4617682670621391e3318f1a8c0708943014e4381d207d22c3cf730b0e4052652c45f251132467218ca51921390e721824f049639a2721ce5b04aa39fa715c0591c550bbe17782f69c57016c02f8c5c9c47405481f8f729c2f03dc0d68f9a8147) (ReplayFast.packedGroup 6 0x12479d416581a20b1c6a5402d821a340c01685550aae33ec075c0ed192100b60168cfb089204346818f2319f20f341b783b70e861a2c0758cef01da0434681884f04a209346788cf319da04de15b829081d703ac0868d03183a23a464940eb805a33ec224810d1a063c8c67c83cd06de0edc39f805f0b9e14dc6758003160a15e4075814119ce3f641088f93035a33cc6788cf71a1a0aaa075c5cf021a00b42bc821101d5043e15486ac81d704346818f2319da00b467d844919f20f341b783b70e7a1be40768011160a33c46498203204a0ae42268cfd05c609ec6b0402d889e0434681801100c2000c0758cf304a2095c6778ced008e08340168375070227f2075c10d1a06004458280eb204a33bc1f88d36821b101c6ad410b81e2114c66440f586ea0fa202ec1b122c9002e0798d76800b3e4461140038052042c67d800b19d2000c21f844708820594680400380063404002800b19d2006c0b4810f004330c467740058042043c677810b19f6384c67382a501ea0174682855f000a33dc15d8d6881eb00840878cef021633ec7098ce701ea02a46868cf3057a0adc09e8d0519e21b0c2af8d3080bb00847098ce7054a03d416482c319ee33c40dc90368043043c67780031a02042c67d8e1319ce2c1424b8cff0042343402e8cf3019e148c15e82b70a1e3414678855f109e49240864021821633ec7098ce7092e33fc0878cef000634040058ce90036008409b81ad037233ac67b85370a4a306c0b6824f19e645641b091d082db149405d80cf20a23d0c19c816d03f104de09b810f19de000c680800b19d2006c6188169a08a33ca0b2ccfd09d2109a09bc13719e602ec0878cef002630a209bc10f19de042c67d8e1319ce016c15282bd056e3414678855f01063e64427410f800634040858cfb1c26339c02d82a5160a08fc06782bf058a0ae41638cf119ee33cc6828083037234343598753021a043c6758137092e143c2928cfe826f04dc7098ce7047e0ae46798d0d058a33dc0dc86ea821f08fc0018d01057e33c41638d0501060a9415c8cf31a1a384c673805b058a33dc0dc86b30ea604343588725019e2c141a781b90a2a19a419a410d801633a40858cfb09b213a43e28cfc8183115c56f405d8036008458280d32079000e013800319de3e9c67b800319de3bb46798d0d1c26339c0dd810b19f6126c01382430dd63e92001cc3119e6042c67d805d1a0a157c0608e1319ce06ec24d82a501ea05940018fc28183042c67d8e1319ce03d415b8cf10d821eea02ecc3119e6384c67381bb021633ec24d82a501ea0af47208fc3001633a40148027010602146788cfd08b209e40b984268017042c67d8e1319ce016c152808103660304677816919e6043c68685550016340424d84470d661d1466d83bb07920dbc67c824f2506306a005c10d19ee05a4679805d160a002c68286770df504360b4810d19e505a60058d050036008458282bd205e002c2298d04821f33cc02e80c119de042c67d810d19ee043c4078e46821f33cc0868cf71a1a002c6828e1319ce06cc040810b19f60a9407a8fc30936422c680410d80ba34340608cef004e05a4086810f1ba633c20b4c01b00422c1421f80d101da391a02ecd0d001634140608cef1c26339c0d9810b19f603d401480cf05920b0c67b8cf1061209b40868169088239c2005c05d19e63434005405d80ba033c0858cfb018233bc2af8e1319ce06cc07a8b05056e0aec6788cf7040e33141848ca7092e1f0c6808cff0dd21b3c3f5816880bb042c67d80c119de157c0b2800b821633ec2248e1319ce06cc152808100b61acc3a286b10d160304677855f01ea18c402e8c310016080467983b719da0f240368f2d183505960858cfb1c26339c07a801b00422c1406980d108a211346808c4d19f903060608137804e090a070c4510a46143a060c0271f4e155467b80c11a06159c070410f821633ec7098ce7010206cc07a82a51f86125c67f849b1a02016c35887250d561b3c2fc833102ca33ac1a6817f20a504360858cfb1c26339c04081b301ea0a947e1849719fe126c680805b0d621c9435586cf21420c24836817f0bf20d348298cea81c3042c67d8d050892384c67381b30102016c15280f50052009c5828eed19e634347d282110d561ac40678cf10d9e1df4184816909b2109c67e85b11a5a176c8638d008183384c08581610afe0304163823e8183038406085750c3a043a085c44f00523d6c709810b1eae1a641f88c1b1df233cc68683ed07de0f948a68d03201e33e2085ce1319ce00a45828c8919ee04dc0d681b319d633a4085810d078e15bc0788d0507de320c68141379c26339c07a81369913384c67380f5037204de09b8c8918360fb48a64c898a6e0fd46448cea9df3384c67380f500523be415e82b905760adc6828cef19ee33c47ad83ed07de340c2ac884f0d160fc43618c1b229a4352360c6c1109d3be60108b050f493bb615c823e84db1b5439286fd040e09b4169906c9853093c6144e7189b2109c67e4e5389da109a723c24f1835390600d8021160a034c7e74e13960a05126e9c30704f10a9615080271f4a0a92159c13d1eb22032152ccef00360acc6828b0508a60a926cbc3ef2105329e159849b0abe329a6bbc2bd1f9d35a66188cf29acf036c0ad806e9ac30abc9394d5b81da))) (q (q (ReplayFast.packedGroup 6 0x216c477811b1aa636a424d8dac910b018c030800f003604b4155849f212e2112064cfe101923ccc09dc4cf0411032644c813b0b46031c06485e9016e0b9c44285d5246e3ad209dcfe11e6a48ac09d4cfb9c1a126c779461b8582186a67cce5f0ca2399a67bcb071f8e370a5f1c39f0a952b4e5f182f70c1a184c71a47ab8b4a194c3a4c6170a9d0ebe3a483af0f550c4e1898dc8947b3bbc51e4ad1811237ca565cad115962b4a67ac679069519be03f80851a390cd62e9866e8477112411d42a5866a0a92679c05f08923eda678c4890d6533be23e8b8e872f122401f839699db124c6fd4ceb8cf61452674c083010a3aa2673ceaf092e37c2672d0bd019e3312671c67d0ede14aa66dc62b023a402a636c08b18d9332e24a8bc895bb03cc856832120752b2e56e84fd159529061118a4091173bac4458e8c896712cc6658965094a2562665c4a7097e2d02259c957164e12cc59948419082000a664c08305461ab2662c0f308e519b6618902b10190f7e2518f690cda0f7a655c5c3194d1dee11285930ef532a62e287c6994f164c29f4c938ca6127c6494c33839605e24d2cf2313492b1e2d0920688eb1e0439481dd08ea3dfa28ece6f1d620924744447588ea147250bcb9102ae26e60a88c329327021c14f48ed91da26e450b8117158d251e2e1853e90730fbc41c4427884e264c08e8946993734a40f9852a992747e43fa4c919af230dc12d8d6e991335e43df8ddc99070bb463fc22510a50ac615882ad1ced2bce8df84ea85f3463417c462195e62d7a30dc61b0c42349a5ebc1ab17ad31e62e391aa8f7706ac3dd468b806a1a2a63ac1d119350a2e2e0828a8c6b170c31a4c73838a42e2278c02709e1261630e8984989b093c8b14c31888248ea3e8c0f30fa130be07990ae9853021c8134bb181aa2ec2611c459203921560a688549047124c41148058302201260dc40523712bde03f8af682fb071c0be4295841e0a525fac6611955190e07b864290a716f44294be98b8e45fa5f1c6291ee913c600984f0930b120c938450d829a31fa257c4af130905c6286817081c7038c61742bf89d20afa5ebc0d719512f260d98ce2974f09fc67243e3889a0f8a5d2c319017202ec1928d3a85870b0c87d4573879a15ca582c2c504892b7e296880f0b02398418a48b185ba22c2561c2dd223127f631e8e2f23d63c6490349f78b464682289c4510172144a4d9c1c52099269e2e285f2932b077425c851c891718a424549818b8e1a224bfc5c71b75124608e8490831704740c547d188a611ca147c0951e1a0a3a2b7c2d50add12ee313862917510a262ea8288895f1f4425784ba8fa31f4425984bf17491f464be84a512fd130e2618981174e26542588bc88e8714a43e8427d80a60eaa0fdc74304fa342a077c0ef03f5252e2ca90c4921f42546654879844a425440148679c4e37a40a78c9690c739dc1848e808ee3104c3b88540909f18a488646258c4a3f8a29fc2250a7d20462fd868f0e1d14fe31587b30cce1e443898edd0a7d16ce02f85b2901f128410348078cba418a3f5c40308d51f160d681e28f87055c83947bb82aa218a3bec117023627da3bdc2ed24951d962b386448bbb18fc28385dd0cf105ee0ba817b039613aa016c44500591d2e0298ea307551d0e047827d1bc20a0c6f746fba18a3d6a375c0151f811ba616290a28747009c0158ec507460eaa360c05321251ade48786b7023204744a546b79332045c56144c989921d943a5873b0dca0ed405880ad03c51ace223851909260ed475384c88d6318fc33e468da08219f2345c3d90fca3f146b3467781f21ada318c443229117e6133823e8bb7012c05045cba4b62bfa20dc22508360bea2e4c5c90b9631dc1258e248b9709541248c748b933884639824f1c3d16ce2b984490d1915e618c88068aeb011c03b456f8b26171c2ea88110b9514f63158f1a862b0e4418a428783ae045c143441b90ce106a29bc5c305e1143e2e29186898b17148da448b82324432213c4271416045c55f44278232046c4e743358b920cd425f84c517910fa60468065058e40221dbc44d086e108a1c0c08d08ae455a19ac5c917d2172425c8bcc86632f8c27d8bf4854b0a944d9899d0942269a15fc1cb23c50aae6d582ab1aa6056462c42ab82a6053461f42a5854a462c4ca42a5896e36ca148c323063605d2144c5c30b0214b42f991a30a7909b66aa8bd6849b0a2483082f4847f16ec2d9423d81f641c2103c4790722122a100c12b1cb905ce07f8878821f037c087416d83923a920b2c4372246005c627402d86e24512001c003005a03cc679402d805a306c12a824f02ca33b41068cee82cb000c05d802d1836093c3bd40c18a4a0302010c3c91e9d00162268200800705940108005058e34140b28c79000640cc67d4003805a306c001816511d2308a001c005058e341415f8cf101060b1467b82a1019e059411e816d19fa080467c836f000505b66828cf101060dcc001c555089234340168c1b00b2000c582825519da44dc67c83cf076e1cfc0a086ad0372339a002c165005a001460d416599e605940b9816c84030fec1f14173805a306c12582e1052e33b20b6cfe519dd05961b18cf4805b00b40b68cf2805b03b40168d05021a340c0088061160a114c0b2416d805a34140868d0300220184582800a82d3) (ReplayFast.packedGroup 6 0x1d9a259d24d0aa5122e24586410965122e2458963154a45a4598494780da48b2245c59b0b76122a3fdc2d514b91df620185ac8e4738a43be897280ef090c00a80768c93093c755448b8cbe192218ac31509162722337c9471dc2375c5ce461d81aa1fea30ac62b0c290cde19b8722874703545d3402380460e8a1c2c61d070900760e4801c8a6b03c463944f1805213c21cec5350739186e040866e862f0c5c30d49fd8cbe44123fdc03b0ff513fe0db84fe8c8700c432149fb8b3e27f23b8c5bf0ee10e8e00a83a28cef056433b498981be327a280c4470a010e161c28e5290f7021443d470d8cc61c324a3c9fb124e077451344b7928e12dc6bd438d871e0e344c44a0d82963832174ccef17190a6614c82e880cb18fc0324a0388a2114c67a49f58ba6301a27cca5716c90cc619884f917c9260e30b898282d70d140b585050d19269e331865f14b5260e30e850515e6018a1cec39d0a950dd629991eb06ea15da4b8c0bb019e11c24a3ca1b141925064f481d703b626c248ec11d109d08c60158017046109ce015827291df0e1c72b45cd83a20342147c5cd051d23ae32e8f8885f311e408e82f9091923360a48e168fbb1f7433d48cb83ae2b0a143c2dd050d22be05d90d091272d843464835817a03340f947a78a5a21e2391c72310690d1687983450a1219f211fc2670ba208fc3d38c7890df18ec4379014910b1a340b6867c9107165437d448b862a419a09dc479091504be097831b0275003e0078c6c90eb003c568486f801e338a3b7c00f0edd0e0600783808747003c1d1486d801e3ec2005c00f001521a60078e04908b003c7114835801e4a1a40ec00f2519205e0078882902b003c652480b801e48c21d0c00f07411fce00791b08d23003c8144633801e44f22bdc00f1a3d07a600781e88a43003c87444bb801e4272243c00f207d034600780d08323003c784413b82760644097831f12e22e242e184bb00ce44744fa811923262e1a181c1db11ad0a166e68c2c83230c0c09784bb162a0c7403385c30f9a1d7c36e84870322329c4a0419180ce075c08c819123262adc1428a68890f019c48e8a0320c6272218ac11d02322502181c31f025d0b7e0ed82db8b8a1482159c505117e2eb42774279823a18ba103d10900c504be0978207161908ce86984ee845b003c31f85dd1c09082613c8691058219ea103ca9512a60f84587413b97522ad42e18067194d04be0338b710b86329c555410980ce251a064c5930722104c6fa91cf075d031e04781a680cf197c552865f175618345d9905d1305019600785051092338c031c5050cf1018618a8e61040d007e282852a803b0c640bc401b82120502007c7f305b6003c00f801b025a0194104801d00c601846ac82b303de20740634065825e032409d886c803b007400780c9045a08cc2bd812f05be0194030832523ee207403388cd101604ec2d282b30185019e064801d001e08cc1168325103a47dc16f806700ca3f8409d85a51b7a364c2ad8dc685bf1fcc16dc86f094e21d2159c01f00c6018415583691ab108e676c8e890abe3b9a0adc5bf102904f628d89a7024f13d42e7867881f739d466f824b1d3d03260648208818f019403080c701f630ec1248c3c81f7092c12a8d8c8193032440b801f03de0c0c3f991f72421032618188930fe605fc03180610036003c09388450556127c7fa886e818f01940308d7d1872093c6c040c59b1a49ac61e401f819222147f582df003d02de8fa8da0803f007c03080b7191e23bc9008cb6816f02dc12792011a0902de912801f8fe6031c0ad82df1fd2007c682824f04aa232a00fc0c702b60b7c7f4806500c6018400f8c5700af08e462a401f818e056c06282df090e3fa405b81f3033e064c0bf82090fe621a4032806100ae007c64a8c69184a232c16d82cf010206cc824869d0d52149c651401f818e056c06282df090e3fa405b81f3032605fc03380610c6609246598c6b092e03ec0d9806100ce32cc097813d05661af463186cf02ce136400f4633818e056c16f8fe910d2018416e8c86890f1fcc063806300c2488c3198fe9090e092490c463382b2054c1258d4c890f018c03088c685bf007416f800f0466221441a80c882b70b7c44287f30192018c030801d02b622bc50b8cfc82b748043f9806500c601842e48d5102b605442438632915f43b441ac5a506090b7e900812f10d2019c031806105be20d416e8c57243e32ca41ac06105be3a8443442df85be1fcc00d883511d6052c4578d051b420c9483548eb80ca018c92c483585be21a416e87f302a6056c0318d011ba10b7e3f98869018e02dc031806105be20d41698d5111d631dc6e881531c7134163f980651a0a054c733824b1cf9341603280631bc627061258de691d7031405b81f3106a031c16f87f300c60184007801d11d60c7c4e082731a07179c697815303f5221600e800f1a06019403080b7018e0b7c44249019202061c4854d0380ca018406380b705ce1fcc434806305ba340448091f70ce1340606280b7064a07ca67fc4d902cd328e033806500c2328c2238c9c99fb018c0308b9118a2053461b4cb5996a069a477c06500c209541248ca091331e343858edd100522161168778815302a4037485b9f3a2f22064c7f30192019c03180610036003c437812d055639749178525110a)) (q (ReplayFast.packedGroup 6 0x3d7a13ec0f31cf20aa40768c9700b2039c699802f00fe03c471380d3179e3a14224827d1d120f4c6b386930d5206b46f480b9028909f65e78e85089203cc73c82a901da325c02c80e71a6601fc0788e2701a60fe469886ab0d3e240c118c055005e31342a4827d046209ec04d8429112134c60788e27035606b4697ce19075344bc6f4427d875209f421488011b1d04fe4338155027e363a694c5e11dd52ad63288ebc94030b841178e5e92f318f43294315862a25f45008117156925064a089789a33128c90d4c8b865a322a675c5d119653326319800f19d532ce2458b66993b0ca433e867b09ea173c28f834f0bed315e2e38c5695a718a45694a178ebe285a4fec62b0cbe27f43088f5098a710d41d248a581b641e2448c549074921be2b388a48c9f314c4f545cd8c9e2b0a216c4cf10dd0b36274889084c31a8c2168443010a035c39380b303c2087413082cd1e1d0ec61b8842b0c62489c04c41fb88a21732001c1fb00060ec263ec083214d2b6626d84fe95172b646f28a8a95b3089456c4c5da202441a2bbc5c7123912e67488fd088eb14cc2cf863d0aee3e4406782c71eb638ba17bc11b097211d4169c70b0eb20bdc30990dc85170b4c145497f8c5645ea3c3c2d505151c0e112897f0e063db43c3912b18871844401428b84420a2c830925286930d2484f4a6185ba0b545304c218cba23b460544b7896e30825cfcb9f188633641288c9c9887096c6214b9f9d7e32cc1298e7a9583335424a8c5c93d3017c04284410d59151e2a389d0928327a44a081d9173d1ba63b286e894e329c41108ac084ef0c7c13b4c7b98f60f341ed8c7c991718ac33185bb0ba60cd48bd87c70fb21c5433984db1a81315e110870c8be716ec2f94c5584361c32441c8831eb5314e08e8b3298a318ac8054c3b8aca45524e0c0d91991253635d873b0936111c4a683889267050c0a2801301723cea45cc2d505ba24ca327c9c10c9e22e41248c3b092e315245ccc8b092e314a327c64f04aa093c45c4b91838607146e1459982b216640a98d4e937335645c889b90a1a055c62849b9972226e461b4bbd977a39d24e0cd19092e378c4e08c5699bf126c66f4ca1a2820aec7f647fb85ba1fea374cf730dd2405263dce4907aa31ea632c0cf203d03be07780cb1fd128360618a0d18ca05340ac8c5704a23152632c0b71942094465b4a0d941a05340ac8c649a4f084460e829e9a3f474471b4d1d85763dca68ccc3b1cc5343658286451ee5342e6d48c3f079e369a682c4532029340622985e899fb3a142238e8a99eb18ac9344bf797ee4052677c5bb1239338e84888dd07860dfc2754ce189462472662c66109ee2e92651c5c70b1617546514ca58b8e328e8b991c2993f18a43158ab4981317546044bed94ea04744e24bab844a49024c9c2251e29088e11282231475000e001884105063662497c223044a24ba1d7c38f075d0efe7a783bf0879163e313858e8c4b022c4c945bd9d5639ac12a8cba8b1f1a248738baa87030e045f6453780563872178c58f0a6e18942de82f08c4b14dc2de865f0c4914de29b8aa4992b04d45b44c8f8c4e4062247c391091d322632e8688990f03b4237428582360a121c2c45907092e962e287d28b670f342d94941869a25023bdc5c30ef5109e0bf8426803b2e9400e4a1b9436313a63ccffd0cf131de16a828e8b2b047492b43838b2a0e0a639c65d0cbe2fba30ac4790c292b5e6c58da304aa312a312cad70c4931b62e285fa8b4316848ae4c6b9cde330412a8eb098d33a6c7354c63925a3d947044a878b862a1a612cc25237130ee3278ebb1939282616e8a0897ff2dfc5bc84a116f92f0e2c58bfe8eeb1e043d4813c8533013414c42178b8a2f0a104c21704110ce619c877494130b54532447b88f6282423e8a0a8ee314c40b1877088f711ec23c8a18984b11a479d4c21945a28542508a1e97ab102c2268bd49803171c8e0437986f215425fbc4e10bc9263e1c5898e97eb104c5fa4bed88b219e25f2cd191aca000a5efc52517bd08de78b82370cf52f7e34681c30cf91fd60bc81c9039619f2338c6711ade31dc0a58dd0876321046bf437986f20ec23dfc9390fea24d22f3c4a7027507ee0fd814b0bcd053e0a787bf18952f764ac895712c225544af8adf12b92f6e0678eb897772eec2e98bda97ab03b423845cb8b962d0a5ddcbdd17bd2ea632e8fb486630cc45d44bb38ba62f825d6cb3515d72bf41968aea9757189c7834979928225e24fac5d113e90cc61988bf709ee2fb25d4c33118012e9e693829e973b408c6624a0d9b8e2834670458387a6160a5c6c09523dd053e6448155029e3572480c90101852e261ec8c20970f160c61083cf1a32000c5c381831ac52e1e6b983cf1ae92dc661c824918752bce705814b1b891efe3df8c6495a33a240a98de88ab72b442ac855b1dbd2b4674285571d1d2b0e72c9235191e093c73340b79586093c05b4ac39b26052c6f642358a9208d2140ce551a660a0473b4ab79d5e3ab41e78cb095573adc1278e93079e3a5a52ec0bb14b929a67e591f11f2a11ca52ec0cb03e9296e84891552029295e2cf91a0896b12d45d98bab09422eea25aca57096a128c5f34a579b962f52513cf5d1c6d0f7e1c583de943700a40ba4a178c1e123a4e4d1d3192d0ba692182e892c714148dd46418b76) (ReplayFast.packedGroup 6 0x3a1c1b8850f079203bc1f78e850882012c6998bb1085604dc34984930e663a2c20c8451039e4322025ce870a1e0fbc742844102723a0c04d817300e2325c01a8059010a0f24043804b02fe067c0cc8e271c32036c6b3868b03561a4c74586a908a2073c15080d08097012c0fe81739d0e04e4741850f079203bc04d8de903ea100c1f784071d123a1464b8497006a16cc09b880d1a661d043a285db1eae1a6c2148bc91ace19b470c8e2709b206fc0b941f59bd23a1c0fa87cb1d110146028892c83eb143c1e480ef18360fb464b8e8509a604dc4068d330e8224244968f5703ea3efa269c50f07da3a142208c1b192e3a3402d808502723a0c1e4849b1d1611443eb817f10b6389c827922b09a5216e22880351d0a004402d80ef0136036c0d688e7201e22d4349855b0d9a1aa463a82a11d02034419581cb228638623ebc50f07da3a142208c1b1d1a02141e4809b0d4e1a4c39d8bb50aaa156c63a8e8120aa389c4c490db1cf11f2e24f865b05491a9e64b80ef176224244968fbf1a6516ce09c8e83006a143c1e480ef02fe1874699819f0332389c70c885b1acd04e628783c901de0fe41fe83e51d12325c742888f1bd2125c09c8e87026e203469987411c9a3d5c0fac19903cd04e664b8e851d1237a424b81f507b9002639d86bb076a002409c44cb8996325a287c4d109863a220fac0ef087610d469981f51d0d132e04d87d6893b0fc464b43dd8136113423843b188a211c213bcea7099507d61e9813683cf2f2470c418387a6125c09bce95176103be0c18e27093a325c1ee850f1a66127464b80d500b201fc0c18e27013614a407781f520aa06a40e181c11d163a046f481e70792100c1f683f91d1a3a1467e8e8309360dbc1da873f0d5a0a9c1588e79026e24a20f3c1831c4e026c29480ef23e207d2077c1831c4e14a42878d33093a325c01780d5013605fc0778d1f08e611ac067843f089e113422984291d0a3a1c04c83730d3a1ccc1de91a5064209da0a5cbcf1d0903be1fc8e8307da3a141b784031d1a00441e481831c4e14a42878d33093a325c06a807f0136313473c892901de42a4353813703ce3a0470c82b10016064c7478d8f0b66052c1d846a780223a142878d33093a325c06a807f0306389c07790a903ce3a0400581b51d1e156c15a8cf2893b28a40c18e270d4e149c7458e891e463a0c03c840707e23a3474288230e7a1cdc79f90431b1e127472a47519e7e389a353c1831c4e1a9c79f8d8e8d4f060c7138e89029a37a404d81c11ded143e0c18e270346060c713809b0dda325c28781f50a523a2456881590d4e363a287c6ed192e060c71381c11bd2052c28746a780963ffa287d0571b1d0f767448ad102b240146c743b1836a34ba161d0031bd108c6363815e8307026c0c18c97046237a40a487d71b1d08c60c18c970462363c0ab82959d12101403cc09b00f108c60c18c97013601c20d0c0fd02063a0c01780690792469c7a79083225e3a1c3e78e1902fe0ec20c1c06903a605546c78fdb10cd03c63dd8e1881c340146f440d3a25e386205ac1871f3e0d5a04dc0d301e6039c07880ed1cf234cc7138c9700fe00bc02c80b51d1e038404d825500de39541e4850f189a060c74291a70462152414a869f1cee314c1518e8708821aaa0c1c0b51d1e03cc73c80ed192e039c69980e10136313401780d300de0f2461d409b816a3a3c0768c9701e2389c0738d3301e639e406980bd01761a4c34a86970d3e0b0c28781a11b1e0f7404d8bcf1d060f6c74685650bc9026e1e48c9700b200bc03f8e85234e33f41ea8053131227047468e811cee026c72a8039209210a40bf81831ece457c70c409b91221524214875104f6026a1eecc9701ea3a24017852307ba3a148d383d500a63a343f584290072026c72a827b04fe15243a88e7687bb03d474483c918be3a0c61d83db1d1903d61ec83dd07a63a0c74680f51d09143e0d8813f1d163a241ec83d31d06202474242c381e639e40738d3301da325c05a8e8f01c21a5434f827d181e3044484857f0a1d09f6508803904f609fc13e8e5483431a5434f818703421c9c1d18e5504f609f61618e76827f06c40d78e8b18ea3a02070c0ed192e03c471380b9027d02d60768c9701ce34cc01780f11c4e034c13e87cb1d1603848d380b500de219c0aa90071b1d02d60708e8508921f2c74580f31cf20aa40768c9700b2039c699807f01e2389c0698693016a1aa40d58e1881c334c474487cb1d1609f474180f31cf2039c69980bd01720fb47ad80e11e9e0db426c8e87088a10ac20c87530d4e0b5487047cb81e2389c0d880e71a6603b464b844b01e639e41548d311d1209f474180591aae1a5c12d8e8d080602e469b91a71206365c7a78e870f9609ec7c54d37992e389c09f8bb09a6309f474180f31cf20aa40768c9700b2039c699802f00fe03c471380d307b2359c3498d311d16112c0d886a89a63034c07980ed01ce34cc0788e2704fa3a0c64b802f07b2359c48186950d3e39e405d80b51c32060c1d180971cee09ec87d40b58d2a1a7c349827d1d0603cc73c82a901da325c02c80e71a6600bc03f80f11c4e034c05a89890d523a040d68de9020a34c42158e8709d21f540be817f07460c6473b4d318136026413f817f22be39da05ac0b9017602d422484451d0a3a1c8e284e91016))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c13e81bd066619ac74740059d1200bc6c78c9701de001423284351d0605ce1ec848912f9001664b809b05c600141f18909125a0f9414c8e851a6606640b98e1885c7145c744802f1b1e00c40778e8307b2122403786930d321cec3b48823099a3a141be8d970b363a32141ce9500dd0a0613d8e55050639e40478281056e026c17140d381f2034a166c08d005e363c01b80ef176204a42148f29059a136401c8e1887530f9c7a7436f8a520dbc71343a7886a09cc3a18e26807300bc6c7818501f21a4c34a86cd0d3e00e40b3427f805e363c70c8185192e035404d8e830cee3a2422681b58a5211c201cc02f1b1e061404d81b7036a3a2c74084570fe615ec01c42619c8a02d618f817c809306b40178d8f01ee016c0c380d7006e0214077809b181e30441ab80b50d7a1afc7ab85170d3e1bbc3728801024210a42158e8300920ff41d3926706da3a2c130868684e7113404d8273192e1014237427384e63a140178d8f01de01a406d827f0d261a6437383b502fe061c69987471c9a13a48d38e8b129a0ea21dac44d013611c41b7c0ef0a2e148c0f181b11d1509fe06d802f1b1e00c422680ef013601bc1e4846e84e73a140e9802f1b1e03bc70c80f9030206ac1398c970062036c13f86e50dc61a5c367806f02ce07d48d3427f83a63a141398c9701b600bc6c780311c3206ac0c0849f089a1034077809b03c6145c23683c907f201bc3dd8e830d261a5c3b6873b0d76043c5e4909b1bd2073c67e42739c321134017809b080a1ec42368e8b02e634cc0218cb5014107f60178d8f030203e40778e8903fa41cc64b826384523a0a087c09b10da11340178d8f0da241940878e790d220aec431410f805e363c07c81ab0da2059c26c809b10da08f4747810f1ec23a12087c1ab0102017c224810e847b03bc15e82c91cf2067c740422986ee01241fe8c4083fb00bc6c780db0fca19dc7458e8310123c8474284d907a61eea0f3c1ab005e363c07c8de903ce325c06d86430cee1b44741816703eb136479041e7805e37a46c780f901de3c8c74190730d6a1aec70881a199323a120cfc0df207106662268517013606647138529037e21d4150819f037643646f4419f9d1201fc226808d033e036473c800b0af63a3c740866b0a022d6c741419f8926111c02f86ad238e1cfc26c88231e423a0a0ccc07f088e017c0178d8f01de026c0d880d7030e41e40f182a10dca21b435f81c71bd2126c93c4173805e363c01b807f088e017c28b80ef01f206dc0c281391d1214a471380d717ae362483c86e304f60a84367816720ca13641838263084a09cc73b4139805e363c07c844701de124c27f84d91e423a0c09bc8230f0641ca07ecf4913a611941df40e1a3a634ca056c3f5213101462cd899c806b00d46b3402f825600bc09b403b9e46325a017c02f02e500e673b83a31cf100be0568e2700a2325c01780d500763a0c01c817f0a2e03bc5eb86e50dc61a5c34f8bb101320f242148228815b00ec741817f0072064c70c80e101de06cc29385291d163a2466586bd0d9e337426c84db1e423a1a028c03b00973c8c741403b8076035406b8751192d00ee01c804b1d1201446f48c1b00760e1c0bf851701de026c64b85291c4e1f1437286e30d2e1a7c5d8900f0132469c746842900e3113c7ea405180963a2401c817f0a2e03bc04d80fd028e3a2c0388c970a52389c0d881e30dca1a5c0d08bb08097026c0258de900a202b470c80390a2e03bc1ec8bb10d321b9c5eb90051c4d02b60388c9680a30ea4025c49f007605fc01c851701de012c24b84951d0a3a2c02881931c4e1f14371869f013210a421591c51d0d014601d817f0072145c07780510852026435186e70f8a149c71340519c3200e401d817f01de014404c86a10d7e3e8a028c323007605fc0778c0f182210ac7438c990a4e3ca47a78c971c4e007c18f83c90f6a239c4838018809700e4191803b02fe03bc02887410d46012c04c8e85085210ac7438f2909b202b470c81b3047902b6227817f013647140c98e8b1c4e1a2c24e846e80a305fc01c851701de3d5c3738bc90f8a38640c98e2680970dbc1e5803b0a2e03bc41183b9076a203474585550162112474385271d1e389c6c4827b185e39e413f88d51ced00e6077809b0a1e0f2409c8e83009600e40bf8051085210dc699803b0252325c60d83f100e23a247428de9092e02b404c86a10d7e2f240b9c19b1c3102b628780ef079200e40bf80510852012c21b8d3302723a0c01d8129192e0fc47428c1b1d12026c0388de9092e02b406b91d51c4e1d040c98f5703cd04a65d880d5216501461ee804a8073012c04d8039086e176a01cc4cb0a1e34cc025844d0072143c1e480ef0096113404d84710852284413d90b680730f2469980ef17621a5434f809b1caa11c42148a11007209ec1408e79202e1a42025c50f013605cc07e807100963a24201819900a204a20ccc1391d06026c0b98071192e00d4743850f079203bc0bf81991a662ec406a842b216506660b9804b1d123a1c28783ed1d0a11042018e8d013601c464b81391d0603bc0cf8e2701b6162c45a404b809634cc0b99059009604de0d28d328097012c746809b02e601c409c850f192e3a0c7438371079203bc30e80d5085605fc914853b21623952025c09b02e601c464b81391d06) (q (ReplayFast.packedGroup 6 0x8474480051d0e02140178d8f01de026c35686ab0d521ce434f86e1000e34cc043804300f205fc0c080a11c3210a40e580d1057a39e41a781e50a2e01d478e83fd1d0a1edc7414079835e001474380850d561a7c35486e1000e34cc356873901de41e40cf85171cf21f443d783fd1d1a01e47414007835e00bc6c780ef030e1c9c0cf81e104f639e41a68c2e800300b474081af00423a240028e87010a00bc6c782b500023a0c0038d33006e035c05a803b0183016406040b580023a0c0108e891d160f2409c8c9707a602d209cc0071a6600bc6c780d700023a0c0168e81056a06bc0108e891d160014743808510123a1402f83d10d563a3434f8fb305021c9a060cf971acd001e0008e83009e0c947264001805a3a0415a81af00423a240028e87010a00bc6c780ef091200d464b80070002017c74281291a6603041f888c4825310ac1054007800a3a1c04280211d1200b474081af056a00d464b802f1b1e001c0608d3301ae10ac73f86aa81830f248e94007800a3a1c04280211d1200b474081af056a00d464b802f1b1e12241c3800701ae037c6998e790f5e3a3403c87350e7615cc74283f11e5a39542a988f080f300147438371005e363c244803f072e0e4c29d842905323952003c0051d0e02140d782b5006a325c1b8802f1b1e122401f80ef0d5a1aac87a86b90e721be43708393085210ac69980430efe028c0bf827b033e41cc73c800722c2358473b403580b20f6406d8f97006900b60108e891d160014743802f1b1e026c0e884510c6639dc0608e83007e12241b8802d192e01641ec80db006a1a5434b8737072610ac699808709763a3c63e81ab035a386403c8de8805b00bc6c780211d12030474184891d16001474380ef013600b4747872d097634cc044842b0416043e07c8e18805b00bc6c780c11d0600fc74581d1013611443198e7703a6001474382af005a121c04480871c32069c57a8d330fc610ac3e4402d800a3a1c73b85b11d06026c73c810f080e3ecc72a91330dfe1d4c818802c821f39e42f78e8c818300ec0108e8901820f4c0a540c181b600bc6c780311d16074404d84510c6639dc0108e891ace1a5434f80c11a66061c04b83a304f639e415d90ca81831a5437786930dee1a5c06d802f1b1e00c402c81d1013611443198e770652001474380ef010e013c72684bb03f6121c13d817f1d1e46941508e791ac231f41389133000e06ac83e40b5a11a3a12010c0211d15014606b80db139234ca010c09b08a241d41fc83c9000a3a1c0108e850882017c042802f1b1e03bc04d8e8308a210142018c971d1a036c45a900f0022156c349813f0d520a8406881cb039e38646f4818110b5008604d845b0a46404a002c0051a0e02d469980511c4e00bc6c7818700423a0c01f800501de09cc2148a29192e469c09440b5886e014471380051a0e09ca028c00501360144699844d086e06d2028c021000a28a402883c91e9e469a028c02f000a00846c780511c3206145148c971d0600fc0778129085209fa028c07f00423a0c002802f1b1e03bc86c8de901ee030474581bb102e0a840288e8519fa0e2424d86c51f561d1406a80d92136325c73c83cd09ae3a32028cd07000900e61c4849b0d8a1d1484d4021800a0ea422683f9074d00160108d33000a010c05a80391d0610e41f591208073043c0bf80b506fa11540288e1900723a2c0db802f1b1e03e40108d331d1203bc83986b50d9a059c26c8437083d043e0108d33000a010c04d810e816b008469980050086026c05a810f886e028205ac0391d163a247428005005e363c0288e1901f203bc0bf813704c5001601c8e8b00a238640108d331d12103404d8c97000a113421b81991d0a0f4c05a817f1cd204e205ac493005e363c0778e4d09163a0c2448277104500e60108d33086e00e400b9190807323447418457005e363c0288e1901f200846998e8901de026c050817f20e61ad436680391c4e108c27884d902ce06cc1614039805e363c74480511c3203e407790730d7200e40e781e6811b149c2384079820a051a028c0211a66026c226843700a205fc3e04051813600846998437089a1f040108d3300a23a2c21b844d1d12065471384210a3200bc6c780ef06da0ddc1be8e831d0a12241e584930991014627483b680433a240178d8f006e008471380d7030e068474580511c3213a47908e83091201e46f488cd0a2e0afa03cc4e9016a1f52028c0211c4e0684745802f1b1e061c74480f90356079c0e780390d721f0c0fe8e830dc63c843678cfe80731b9408740219d1202340178d8f01de014464b80d500423a141e98bb100f238640c28677007207d4741407980a210340de8e8b09d23d12010c40d00a206f47458c970042309c70c402186fa00bc6c7818500420b32028c05100f107e67988e8a80a33a240178d8f01de08a42038e831d1a122432d8050834310340de802f1b1e3a2407780d70362061c28c81e304521b94741873f104606820decc9701aa00120ccc4371e9e0fbc1f88e8d192e037473c8299125100160028e8681e300bc6c781c1038e03c471340059d12325c04d844d000a11c4226802f1b1e00c4077809b085210dc21a8d331d060f6403781290d261a540bf8187030a1c8435d869f1c4e386442a887503f237a4150834d06ce0d6c86b8e791d02) (ReplayFast.packedGroup 6 0x3bc03c8d3300963a1402889e9006a1cfc34b874d08320e2c01dc06f101a00ec64b404b800a026c025407986e210ac40092270831012e841837f002e00a40ce804a806b00440028e870002110c0d8808500be0144355402d8042001474380071d060dc4000802f1b1e386426d88050dae1d4c318842b071634cc3dd89c8804300bc6c780071d0600fc00080051d0e03bc0168e1901f2060426d8021024500b60038e83000206c40028e87005e363c07780350a2e022c699807901b6037c64b8e79053600b203cc0ef005e363c0028e87000206c40038e83006a145c0458d33004a01e46f487a100f5022e21587f680f7145c008802f1b1e001c741803f000a3a1c0008443036213d404280ef192e016445286ad02fe1a5c722806f09d6469c241908280f300d428b8011005e363c0038e83007e00147438001088606c404280ef013603dc46681291f5605fc699849b1d0a420c014801706fe012e0bd831d013d00d60128011000a3a1c0038e8306e200bc6c7803f0002110c0d88085013611ac2398429089e3a1402f80510d5a1aac39c869f072620048d387a11a6500b60ce8fb8804b3a240038e83000a3a1c0178d8f0002009470c802d000a3a1c04280071d06000422181b1002200d464b802f1b1e12241b880ef07920fc43598e84805b021422181b1002200d464b912f005901262279030804b03e40c084db0f8600862dc88048023000404d80250022325c010803b1bfe3a1201dc00109260a52010c3f1080a3a142498e888023009405582a1005e363c0038e83007e00147438001088603bc010804b079201bc34980791d0a22d4249894d1d1237a4201804900763a3473c80110016156a03cc3c9005e363c04d83ed089e0fbc7448e8d10aa00446f4803b01a1012e03480071d06012c1ed91a71d1a113c1e285650ad23a3c37d82b5055e3a0418b8e768097001c034807b015600bc6c78e83007e03bc03786990dce13441b7817f062900ee0028e87038e22340784025815600bc6c780071d0600fc0028e8701de00ec6f4804b192e01e40128e85234e0a0a012c2a10136113c84183c5161e00941ed90bb1d1a3a042b282b51d1d01ee64b8e83005e363c07781731d1101e60178d8f000e3a0c01f80051d0e000422180ef079201bc34986990e761da484d8e8507da3a2428c913a8097001474380071d060dc4000802f1b1e03bc02583c907e210147428cf11d11012e01d8de9005e363c069803b1bd2012473c8f2d1caa02bc05580071d0600040d880051d0e00bc6c780ef0136012c73b82b1055e080c7408e8f10f641a43e886e70112021c28b8e1503c5012e01d8de9009239e415080071d0600040028e87005e363c077808b00963a3c15a8e81039a1e947428079026e3a243d08d3309ae10ac746880121d615ca03cc02f1b1e05fc0c38eff1a65012e0028e870002110c0178d8f00161f440e385171c32060456c404981360a9c15182a91d0239dc747808b20d100ee0028e87000e3a0c0178d8f00020d5c0108c97009234cc8e9802f1b1e03dc0028e87088603bc1e483f100723a12010cf570d321afc37280ab054200bc6c780071d0600fc00081b101de026c034806f234e0f2422784730a2e00ec0f24007800206c40178d8f01de001c03c8de901420d5c35f86e500420a84055804a8043000403c8de9014200bc6c780f700420f240028e87088606c404280ef1f561f8406d8e7900f6325a050c49b029501e679180791c32028426c826081432f3c7428f2300f2386405080051d0e00847918c9701b601641e480070002110c0d8808501de229435585170e9a30c4214846a814304140e3808901360a8406884531d1e0aa415a82af1cf23a0473b90bd0646457a03ccc9701b600bc6c78059000e00147438001088606c404280ef09b6201436986cd01661b84150804b83c200ee1a682cf217a39e2010c00700423864044804b038e00ec0028e870002110c0d8802f1b1e03bc04d80590062036c03786930d321cec399805d0dce0a840f180d108a6113c7478e8506e620345da84f70bb21072025c001005e363c0778de91e46325c01880db00de1a4c4a6814a804300040028e87005e363c26d87bb0075001e0178d8f02fe061c7268d32800300147438e8b00021104742800710123a0a003ce8b00420014743800108823a142228e8f000e3a240178d8f0096325c0188d670d321b9c34a87370d261bdc058843f013612241b88393085210ac208840f1a661eec0438e190396003c068800b1cee08f473c817f226638fc72a404b9d1600840028e870002110474283f1211a3a0c01681cf1bf2420a016c02f1b1e3a2424480051d0e03bc6f480f723a604a469940079d120f248468e8307ae00b2000c0011d1e0084744800701ea325c02580011d1e0084744800707920f2c1eb8e85005b30ec746400780023a3c0168e81035e00847448e8b000a3a1c042802f1b1e026c03c8c970062036c6b380c10d2a1a6415382b10d3e1b9c73c800f000e072c6998e190526060433b804f1d0501e60008e8f005a3a04745809b014202d403c82a7056239e46a1800e816b0084745805f1d0a3a240178d8f10120fc47418489118902860108e89005e363c07780d701be34cc73c87af1d1a03947918e550aa63a0c29d8489132d01e674580011d1e117c0168e81035e))) (q (q (ReplayFast.packedGroup 6 0xde32e8caa806b1ffc47e89fb00aa4042018c5c305ba32ac2fa8609100500be2e18225194e18346c8402da25e2c1c8e684ec804b009417882e114c200bc0168031045e0c1472f8e3300660434658815302b237c48028d9a806724ec1108948806300b42d683c90b4e00bc530802505c200c417f8555045e397c65880331ace092c34980010e76159c2b68eb51d5e00d411d4031805a101c2d6402d94c200b41708030806b1294538403185fe3aca017ca61005a0b841828eb30efa3ac2016c59b004b0b84504822f15160bfc72f40219742300c5428b7f05162b6a008c00903d1003e2458a088013141403182c90cf9001e6c18d9b04aa30fa002c2ed23090006000800f1d05000600883c90012325c00380011c4e03bc1f780050d2a2ec435381a31a6500160178d8f00423a2424480ef0012325c0028e8706e2001c008803107920fbc74682591caa0004713809b0e6e1bbc1c98429085634cc71f817f032a043c839402180220fb40034011804200440078e830012325c0008e2701360f6480d8e888043001c0088f5b002e00bc6c78009192e000471380ef004249b45d880dd1a6639e40d1829b1a7d00860028e870042003c7418371005e363c0048c9700621a5439b83950a7204ba010c00701360122008c44f000d003e5e78006801328a4791800707e2113c0008e27001237a40e0909880133a24741800707e2026c3578e5501c200bc6c780f700b600147438371007e00047138085001e1a0c35e8008801f00147438371085600bc6c78489007e00441cc80f70002389c077821f024a003c35a4011805e363c0008e270e6a003e35d800990aa07e2003c0011c4e417c7428de90012001c24b8294800f0024003802f1b1e37a407b80051d0e3a141b9844100be000471380850042203400886bd0e9a1a7c61883bd09b2003c74584db1c3200940bf81951a6600dc04c80d9013a1a0c73c827b03fe099413a8e76804b000471381bf079205dc0098072801f3a140028e8706e611046f4800700420eec00886bd0e9a30c426c86c30e4a1a7c36785550002389c04d81c5004a003c73b8035005a422c74080391c320c6c6194039855a0d342aa81b306120ccc33485e0806b000471381c50136003c73b802f1b1e03dc0bf80391c32428401a8e8103de144201cc17f0002389c0178d8f0112065440a8d331cf200dc06c8098806b000471381c50136003c73b802f1b1e03dc0778d0921420c1c74082c9068d009674280051d0e0dcc2208de9000e00841dd80110d7a1d341de853118621b0c392880d079200240178d8f01ee017c042809b181e304474791a50bb215742d785d70d5e395401e8683040a009426e8e18805b00046578e26804b017c0028e87010a00bc6c780f706e600f434181ff0002389c3a68c3109b20f2404d80251d0206e40168caf005e363c01e86ef0d3e000471380ef02fe06540908d33043a0272016c34d06660c1c471920e804b0c6493a4011800a3a1c7428de9000e008440683c906e61104004802f1b1e03dc02f80011c4e0214077809b24f20e245e4899103523a2c70c8e810d5e395401e8011077a1d3c34281ff040639dc2bc912d0fe60b047e683191ed60d84285867502f2068c5d340118136022425d8005002100860178d8f01ee00147438373088203bc04d873d0e821d347ab83bd07122f244c88e8b1c323a0404484bb002346942bc8fcd063219d410440099bd23a140028e87005e363c0778c9700620024010801110190086004802f1b1e325c01880071bd203dc0028e871d0a0dcc220805f0002389c04280ef07920f4c1ea8e891d1a042c74780211d1606ec1c4907f0d7a1b140ff874d0e8a0ef41dd91a50bb23eac06e80d51cf234cc1498274804300047988e268013008464b80071bd23a140008e270936125c7458e8900120f2479840099d0a000471380051d0e03bc7a2800909b210ec6188d330e9e1a5c5d84021805e363c64b8031000e37a407b80051d0e3a141b984410002389c0778e83234e00e40108e8b092e3a247a284d918621d3c39f8739176a0e542c285391d1a100c09740098002389c292809b0761001e0178d8f1bd203dc0028e871d0a11040008e2701de026c21480071d0610ac6998009234e00e474584510119008601f909b00231d043a28f570d3602a493c4009805e363c07b80051d0e11040008e2701de010c3bf80e31e9605fc70c8e8903660f2c24b907300121ad2003cde908523a140008e270136001c6998011192e0ff40128e8b03760082012c52724cd00860008e270022325c79c8e89092e0ff40178d8f000a3a1c220805f01de026c93c86c50d7e1d1440683d11d1a100473c846f1aae114c7474011800a3a1c077801103063a22008c0010022389a003c001000e389a008c3f92185001e0d18e4c800300040d880051d0e00bc6c780ef000e3a0c01f8011004a00841e4840507da325c74280db00de1a5c4f44021804a00440038e83000206c40028e87005e363c077802d004200ec69980d70856200404586a10d3a1a7c27b86bf00ba00d41ab80591d0a37a464b844f038e02b201dc025000e012c742803b0f42469a025c04b005900ee008802f1b1e001c741803f000206c40028e8701de01444f4873f0d2e00ea010c02d004200440028e87000e3a0c1b8802f1b1e00fc00084430362) (ReplayFast.packedGroup 6 0xeb4810404982d6054c32d8f3315362aa40b88aa10b4a2a540248e310fb61d8c68c8a98809305ac54d8f3302a62a541d98f2f0cb60124671893f021a00b40368ac082e305ac7998aa902a615bc1908a3282d705ac32d83fb02e205ac1c38153051204fc0a9816b1e5e3e3479980c102e2196c2bf83230baa04ac1909217149608840b741718cb63ccc5a181770a721694060817302a63ccc5a1865b0b4a14e406083b31e5e05c20bbcf3316be054c09f87a682d7054c799816b168605dc5af852d10061e4c3af8b35185a259a0bbcf3302d62d0c0a98f2f0cb614e42d280c1076605c40b9c4a3166905c676c9155007a3b9a0b5c153027e195c30b8f2f0cb63ccc0b585390b4a03040b8832107660c8c2a890b71f160f0c6d441718cb605ac0a985d5027e15fc32b86170aa2086c0b78321149505be2be8dd482d7054c2ea865d0c56196c2bf816f064205aa0b7c153027e0c846ec890e82d73294527416789463e020a9c1530b8e3cbc1908a5082a70c8c0a9865b1e5e3ccc0b385a5165e2d9459e865d08f2279c6708b1682cf3cbc7998b650cba054c09f865b0afe059c112858e82cf3cbc5ac415b85aa2e320acc391231e123a0a9cf2f1545053608e811b1245052e08c893e827f0c8c0a5813f023a046c48b413f864604fc4ee414b827e0c8c4e3413f809624fc025811d12ad04e655084a1026f3dec8ee4129844229e202bc0c50b3204a40a68056818b03149378b70825316644634125857a3472091c5a524550186296806082430e3c4d0410f8c7a466a069c4cf0b4a0bf432d403585ba31b2011c5330b3e0ce401a854f01a6008c7d2410b8cbe1902082c931063a170c4a98321064a04144b4891b0cc60bb43cf8972820b170c2c882dd020a204461a41058b2225ac48c838f023a089417d841b142e1c4207ec5bb104103e626791d881eb185c5f140a198f60282078c8e91a4d037606680dc81df00241a24045808a3092074c5bf085d03962e3828c81bb033c501405580aa08d201ac59f08ea0e7401a40c1963a2c54060857f162a18ac06e80e50b3e2c5c2ea80e9148e0c8457d82dd163216ec3d68c5a81d3276c03385c70442336c58640e581ba276c2bf8b1b1fae1ee4385875901ca086c25983871b3e2c32072c9db05f6047458640c18182038e2458b1a8183254c03380c101ba276c08b80e18642291c06fc62b1302088471640dd864a0c7c5238ae90f0e2c62060cb1d05fa295c58b85d50b16030206dc53102b503662fe913e81ab405c0a240d38c7a167c1ba854e818348ac69440938b86085a048c4130b7e058c7b786a51fa206bc38787090e221e6c3b587150dba3c2c27190fd031e183c23f848104d209ac04980910a82112c7d040b598ca42aa00fcaad21f2007a058d05d0c1a418a057c58b1d6502ae6588651197102a6036808d844a0b7412e88990de1019608d8b2a803f2dec595905d12d900461428b2a80130044004806509aa1194008850500121ac403289630bbe177442482b30392064426a4011801214144b1884900221dbc3584011909200242ee89630bbe004406880f300ca133c31f808d101603b44c1801b003e19442b2859f025e0e94054812b1cba24fc55b8d0b05ba1c8a054c00912c60044424863f0bbe202c2ee8505056602345e5816f02d5007e915808d05f9004600485050d6202340b88ca100120194514800900ca133c05c85050d62072427783e3188a103445f848501fa05c44b185cf011a00447f382fd003d018e63783cd18e1007e9158567120500463ff812f039207345c8816d170e00442bf86511cba249c49083af125500464c28f93062602aa004c0090a0a00445fb40098012191403140098012007c05484030b5502a603180110152032c2f240a980c62124005808d0602002400f84d5080a2422031c505202a0234180867f00c6186445f81c909d62374004801f1092122c26a8b630322100c162805a802314142268453040d00264248505015202bc0f68193117e13bc30c800907020042057c12b015102b649e8a3f023629d2055c29f064d02a60468505015213bc27581bf0c321a34004806302de20d42f240a98a0a02ac046867f00c6186445f81c3015a03a405440ad811a1414055867f0386018c30c88bf202a0c042458b63225e2374294881719360aac162833d064a24f44bd896f136e156c11f40ab88b2179405d80090c3222fc065808d0153065c0f9408d8152141404681ef063607ac1198849103a19fc0f880d10cfa186445f887f0052108400982bd07d2370c294846524c212bc03a9152811b02a4282831b064602ac63c867f06760cdc233808c81570c8c054831b0a0a02ac05c8467011a0aca055c0ab0646007c05483210a0a0c6c424822d066e21a46e18619117e02b406582c70522023423285ab1d822382056c5050152212411685e481570c8415e90ca8153141418d80cd089a0c8c11940a19c9e392c1e78c80813b3ccc1af8dc281370b7444440998b3e25e2046ca1b21a5022e08e8ad280f70c5435b83b3128901e61ea8db480e726b45e984bd177101be7f787c480bf3ad47398255198d01763248cba80b7156c445405194822a341108ae0806724bc019404b8232045c54c404995362aa427e8a9c807f327400c403d96ca17445b4403b998e093c75a40398f7a331a018c5930061)) (q (ReplayFast.packedGroup 6 0x2a7c595806102ae2f72030c09300c230b43ae8791013e2fec5e2822507221fba04fcf8f16a101864d7898d00c226c2038c057005a0124038809f08d6054c06a407180ae00b4038809f92e20912038c0c5005a015c03d8321021203ec1e48dbf0ef201c40b88f8b23123b0449f80c32042050c1d081ff041e3c9c4b88d4514b238ac5cf8d01013e02fc48580b7189e047c08a8e9d19d244e45d84109a046459a07dc057018a2a7c595895d07c20c6c00f40bf894226644cf84fb1d3102de66f8c60813f26644cf8bbb0b1613ec77d409d8b160cc203dc057005a11aa038c8e91d82050c7f3804913720da45064033947a00cc0ec85e280af0c8c022802d00ae2d840a2405780960314016804500ae026431e86530afe01ec0958071162a042454a4071808a01c4062407b874a04ac4a9804b12ae128c6db838d131d015e0958045018a015c35b8961162e01c66ad806d0962311a02bc071009201146ad812b00ad01c6022802d018a254c1d9858d12aa0f7c4ab404581f6064c02280fb00e202dc062804900f648fc05f8d0d013a0c8c3758242808b03ec0388469018a01ec022904706460c8404f40fb88d203ec7918119a08e1eaa07dc0b70642169407d8469009201ec91f802d20420c2c0c28ec11fce23a44dc832306c6240448b40fb80e211a400b8f3b01f616941cd840a81f711a402480171e7648fc015824300e2031403d8537017f0d8c2e6409d8a5613d403d89b90646031404e81771b09027649f822512bd01c62348049247e00b404e804d00e20fc405f853701ab0d8c3bc40bf979e02741908f8b0f5502de1b28048813b48fc23183c6809b0914067885e805b00b4026807788ca356a026c8c9009200b403d804d00ae24fa016c8c900ee1bb4062802d009a24fc54f84ad064602dc04e81cb017d0276016809d00ed02fe05f89c6816f0714721409d821a36fc2b84077809200b4583804d127e232402bc365137100b602b802d009a2a7c191812b018a012449f84ad06b20d946e1809d09f623b48ca89d680af0c8c09580c5009a24fc54f84ad00ae1bb44998077013a2b2c27b863b228e273c3fa80be813b371470581491ca101de0628049127e2a7c256836914ba02748218f3d1596475c5de4057818a013449f8a9f095a0c8402b8fc7028605146e180271d82032c5658fa501f5015e09580c5127e2a7c25689b9013a2b2c579817a809b0c8405b8465016e015c1918077009a031403d812b013f37640258d8480af0124062835d064601dc05b804d00f6383c841863d0f9e431432982eb0afe40cc02b895300660bd4388875f013e283c0b38996813f0bd4387879112a624c44298597133501de05b807b064601da03dd05f160e14aa03bc049016e0134095911f0c9a11946ad80c50132383c930836306ca17344dc8d0d0c8a090c109887308ce0054013821506f2139c04f807712a6493c4c388f90ba606046b5404d845e3b04191804920d6050c03d8549063611942ba926106ca2c8c026818280f7012423285750132383c474815106460d8c03d40b7864202dc08c80d5045d046605b810f06420c8c4648185018a37640ca8157009604644ae41858b4a447a05bc3210646232426180b7030a064403bc077032b012c6c34077844224546d082550492311c03b8d92832302646ec8d871cce061e16a8914830b0c845ce40b7973a01247c5822f01320f0c47484c30aea3b040a180b700f601545558c4718c233541b2818480f72e7c0618a0d00f50616286807a82f7012c62340b792a60c5405b8c4682ef283c47686350d6d05ae0868dbe82af129c2568b2a82a304ac7f383251d810466256895f121e258207aca5d0489031619180f5018a2cfc297887902f62562062c0c50c7a194c2cf8b3a81eb0c8c09580f5018a18f432985a3161e24fc036859f159a2af4928838f188e4a0c6db40f58646273407a893e818b031454d40f582322af2062c323018a256459e8b3b13be14b408b8878818b055c2d286530c2e15341918157025616948ec80c504360c84760814312b203d48218c7302a2273455e8a39157218a463b41518c56054450e8bc118ee29ea0a8c9df022e05aa07ac04906422564760814311d20c8c0ab812b0b4a03140c280f506d226e207ac12b0186242c5068915124602544c540c582ae031406ac5a501ea194a062c193030a0c8c0248321153604ac0628369149605dc5f586b710821c0a062c32302560c840628a9b025224cc191817713461adc0a840c5864206140c380c501aa0642062c185030e25640ca8fdb20be03120cac1850322061e123824311d2091460e80f1002a009c05d895902863cec6818a4a830b055c19186ed032a061c1218245002a02ec0c241958b4a194c72d86171071061e0c38193864208ba0c3c6ed0646061c0c8c323009204ac4ac805793720da402b41878286051400980b903090136073804d030b0c8404f404b9de2012c4ee811b138d031606285c8830726e44a98183122d05466b68d8702a235320c1cbe5171202fa0abc15712b106060888583183d055e191815702f72a6c08b89de82af356c587806d064604ac62384bd164d031656181570189015e02b8ac282530894094417984420bec38786f3245905de59d835105da0c6c57641738cba328a0b8cec11fcd05ae2c58dc71aba05446bc41538a6e) (ReplayFast.packedGroup 6 0x8c0188b4680472d3c01680450792008c52d80f987922ca45a48b370236167403683b301f219446d491b9197d03e666c91b91b8100c659480f901f600c45a740fb81f20b745a780f9008a16442e18aa50bea34aa07cc10901f22ca411185c3008a16441c785430f2a1bd407d8a3b128e24fa07dc045005a127c111812112b503e608482230b8601142c88b8f15620e3c07c831f01f5042654e8045165208941908975097a048207dc77b16d903e62ca89f881ab00b48ed40c587c22bba022cb4f008a02fe2458b4c816f162c6ea40ab89162b52022ca9d162218ec022834d006202dc0558bd0816f00c405b834d0c760bdc05f923317e502fe31d834d015502de1a6863b006226ac055c5a523050116588895b015648fc267804501f22e5c5c78b9502361e9a055cb45166e2ca461683e10eb21e045808aef095a18ec8b89146814702ac65b409f8706107a04ec11b05a5024e2e381db0e55021624589648107126417d408189162d8a03fc663195501f651785d3146101ee34085f680e318a43334061a2fa449a009c48b002602dc435401380c201c4417807100260184040807f0fda075c08b81890dba1cbc46b407180e208844234071908e18ac16c807f01060934306810e8027004c40c40618102021403886d90ed601ec030887c80e3004c038881880f743dc272847d11a501c604f887080c30184038886100e201f400980b70012204c4268a9f031a076c36e88510e5e440c051407180e201ec030831d115901c60048881012602dc4358871031a04740384093816e004c40d8061105a0024412807d0c76207c17b87e680f7004c331807b102618ac646871f0cce004c2dd882680f7024c040807f00f6002454f809d165501ee030808100fe239403d871d0dba441c430407b80c201ea049c061012601f40408083031a1b6438a8c8d061e0ca442888610147063436f87891b8613d442b84a12509024e00980b7010201fc049881a813b31746464093909a323438e86dd220e22ca030c31d0126021404191150f3a1c7c04e80b700c102760428083222a1e7438f808122362192049c0b7063a004c040807f0106209c45488bd22361c7436e88db154901f6486807d016e2304009882b010a020c32f85bb01261f343e386dd0f2e063488a88ff0012244a049c62b10b901f647b88df002620ac040807f013a020404286d90ed6024a009c895016e004c18f80a3064a0354432832500fa020c4188081018a18dc7bb80be818b22dc1928831065a046203ec0a3064a01f406280fb107a13ec41d40fb864a028c03e80c501f6007c27d88a281f70c94051807d018a0204041830f0e361e6c382871f0cba03ec08441198102020c187871b0e0a01fc072410980fe020c07288bc81f7021404185c10b6a17fc33340c5810201fc04188c310860314456407d81460c9403e810909f603ea084c843115a02040418e0710c10316062830e81ab01fc04188c3108622b406a886081f7020403f808311762414578883d018a446a05fce071099028e05f8325014603ec0b28af681f718ec11b40bf81460afc6e184e103920d02051c3250c7602040428083014608dc70d40a3864a067431d808500fe020c11b8d3880fb22dc47a832d114501ee646886080c3226c646884c80270c9405b80bf00f648fc44384cf010a01fc041831f08c601f42958013033606740e58fad01f6101c1f88dbf0a2a13a469c8dc900c1004e267852b063e48fc08481a50146448c009814701f726e407d893e8213221c040807f0106344430d8cad11aa343c692855f0ab2346c1f78d2280fb118c03e808100fe020c29381a3032e07a42168d211a22186c16082b71846345c6898d250cd6210c16c88c2817f119403dc07b109a20bc18f884b0232214203dc31f01f602fc08d807b113a12f408440bf863e02fa084c109109a20bc42581198cc618a4087c07f010603942e38f0c8213021403f808301f6046c887807b114e20cc44d8009115a03943808797222a22a207dc07f01061ff43f687f901ab3234062c71b0e0a039205fc081010620dc703889e816f2254438802d093e02dc1918818816f027c36d8f6d0eb602dc08e8db0816f24fc8cf8856813f020403f91070296063a04ed10710b9024e87b88de80f71c6464640718db61d6c098887680c3021403f8d471a69015e2b39264809324fc7e8894e805b00b4087807a805b01840b5804906c6015c0168d4500c2024c79d80150486031402b807102ae356c8238169126600b45de83f1021a194c5ea861909d6027467d409381da0182038c07100c2024c79180ed0231024e02b802d17b901c66ad8061805a015c03882d701262a645508093018a00b402b80710afe018454b8adf1545024e062802d00ae01c42bf809f016e02fc2e18092817f01240628057005a01c42bf8061013e02dc5ee852d0c9a200c3c5878d1e0a46f458f80c500ae055c3ba8b34816f00b402b8bdd165a031402b8c2d0eb21e043ae868f009200b4038857f00c204e427d83e102ae193405b8b83027a2dca05bc0c500ae012401680710afe018409c84fb09ea19348a38b5e813f0124062802d00ae01c42bf80610c9a027c5ec89b502720f8427a84fb1702451c603409f805a015c5ee80c5005a01c42bf8b2f0b86089423c811b02b22c82049cf8f0f261d7c6168bdc80c3)))) (q (q (ReplayFast.packedGroup 6 0x14a426780090156321c23781a7003a0c7c0be80ef1d82000a04fc31f1109015e31d80d50a4619f429484cf00ce015c7e380bd0192027c2ce814e813f035400d863b0a4619f480a80bf08a6173c19484cf00ce00240118661127e250c06287e917d21c8c8a38869129e119c2ce82d504421e3c04f8ec309b63b1a062c63b01a2031402440d181aa148c80a85cf099e019c387868f0b3a3752064c0d50036127c00489150192086c068893f1b9a1efa068c63b0036015c06a85230cfa405405f8915017a032410d8009004629b47e38529093e19840a786710be231444278a368193006c06a8523202a114c0648a4f11fa2fda064c0d50036245405e863b0a4619f402b8fc70a52133c0338009004603240688591029d034649f894f192624d2064c63b00ae031618d9182817b28a406a405781aa148c80a84cf0036194461d8057017902fe22980f3066e30ba05ec06714522b7455b81871a15015e06a85230ca2405422984cf00363c8c05e805500ae0eac52b8bf680af03543288523202a005402b40bd9e4640540158c6700af2b7402b8902817318ac5d7401b81aa006c26785750036002431d8529053a0c94190831d0fea04ac67b82fd1cba2bd448b401b803603cc00d812506420b9a00dc63b017e0a7c00d80b9202a114c31280bf0c760a7c00d80b9202a19f4216800901a221a419f8deb08de10f479180c481730024284813c80370354233852901a602f405c80bf053e002431d85230cfa0074192801b0ca2039a00dc12b202a008c31d922b15ea2fdc47e85610192006c10040e7853e08443bc40d3899e356a018c03115f9032649589271242032448f40d181a218cc8f640bf81aa133c8e9863b063a0c848c18651017d031631d82fd230602fe37489028157133c29180e71a0a11ba054c18112ed0266082893a811b002401140778cbe02fa011ca9d1652008c110895b02360bec388875f23d101ce2c9808c80472934192802312b501161c780668047008c03b91691651008e011807722d6273c55f81d7097e191a011c02300e6011403b865d01fa2e6203bcb4d153a008c0c2807300ce01dc0698b4680ef01cc01b804480e701dc0558099084e01dc1e4802301522e6c0398bd303ae063205fc5bb02b502a626380c4813301dc4e78a25098e02fc3028a0a80ef03e404c8a23004627e403b83c9143212c470783b31db2162403682dd01f5026601180f913f201dc0af80991442164405440f98256057c08b80770792008c03680f9097a2bf40eb828711ae2ddc394870b05f60c741108a6e81f3356c623407782be008c24f80bf0312042403b81d715fa0ba486e83e10ec22db438982fb04420c7452f4077893e11ec505807701f2281432e84c480ef01b40af8185017e04ac03b8c3f0b3a19446254109804604245c9418d813a1b1c872418980da008c095815f017e062482d8c3683130f246ad415f9592008c55889cf03ae01b455f815f1142467a0afcabf084e12f40af418593c2008c54e8b01168a18ac181872902162d2a0c1c49f02b5059604e8780817f045c08d8a0a8047008c05f40c593c23fd45944023966e2ca40118479005a127c0b2865d06420c6c06289250aee24e20b2c65d139e24fc55f8ac90bce171c1908a3a826b0b8450482ff1a7904be437800081c7122473240e18ba23022060c9f5180902de0ee809d1bbd019e05b8067018232ac54a40b781c604bc31d80b70ffe27ec2c3859f08ba0dd205bcb17152a02dc58c8165018102de07080e300ce327c09a8afb148e171c00c876706521ea47b985cf016d06062e39112826b254c07080e323b618ec2c58a9515f62c3417b8b13064a04d44ed40e180ce0c8c18a80e1152905ee2c98c8282e314c40b44135823633dc24f834d000a05fc0eb812b013a1b1c0af8069026a0c745ef41359af2194472e4031899e04bc1a68b2d245616a42ee8031044a05c416e813482e33fdc8c0800a826b127c67c85371ec63d6c85f8ab680632cb400480310cc20d3449f82dd026a0c945d58a00828f0b8472f4135828e272a041cb31154a3f7c5aa8b3f044a020a06dc48b154d0016245800502e218ec31f848b16ba122c5b185810012122c5fc8669192a174464787a90be500160b8863b000a04d455385bb0c762954192831d0c9e399457c40058c762a9c0b880090c762fe431f8b631c02185c3348c95169a174406d8b25000a2c24600857f0b122f8c58d40058c7618fc5b1853106460c6c4f5800515f1036e2e880db0f2e32a20bbc48b166505c6245863b154e18ec0b8865f16cd05c631d863f16c638040b890ff0ece295467587a9016d05c60bb81710c760c945a08b6713d611e467741778c762cca0b8c63b054905ae2e2851e82d318e430a40c181822a520b3c59f0c7a460a0b2c5851325056e7a88613109d05661ea83cd19a1055e2e38a42812315d494185508027004c048415380262292059c01301650036009800c8297004c342414985aa0b7453341478b86189c465413d8a0e332209cc2c505720daa098c5a5073e152c30b8658824308840ad411985aa373a018c6690061043e0e481cb1b8503e601880f9168d002e005884481f3008c07c40fb821e225c07d410f956a3afa084c1d7143103ee66a865119b103e65a7863b23b6460c2cf895b169e01141e48a5b01f22a72011ca9d12b6) (q (ReplayFast.packedGroup 6 0xdec03dc0350026036c01286631c02026428b86891eda01ec16d8773096d020604c80250cc6036c00980351c02145c33386df0f8e1c54186807b05b6062c25b407b8652009404c86630026145c70087cd0f0a1ecc347800503b60d3c071807a806b004c06d80250132198c70087cd0f0a1f1c38a87b30d1e001401a84f50a3605ac0e9803f0102031a01fc099004a198c70080130f661a3c0028325007e042201ac0990026009406d82ed0cc6380433387310f661a3c3aa80051ea2044401a8161035a1034218808f034e074c64e8352806b00943318e010132004c06d87c70e2a1ecc3478005006902060b08035993a0c3200ec0db004a380404c80130a2e19a46598035003a13043318afd1c020b7c04f8081064a0422040c6631c021a247b68f8304f606fa00ec6630f8e1c54344875b0f661d540e38db9003a0b6c5d2846109221d5c2198e5720de06c406b84f5023e1034208850308ee1ddc0d5869f02c20c4404b40358cc638040ac80311bb500862d08cb302e20202009c0130642004c0108cb3006a068c3328025012a023420986631952180c3b585cf03250256012817b02b500d60128099064a00d40ad81531cc900d6192808d004a32cc04c80350102380406d85330cc61ecc62a875503ce154201ac08d0826009433180990ba2333c3cd8c490f6602ac30087708043009404c8a9f0e1a086c010857f006a068c903819c806b2a7c03f802480432a7c04c80250e1a198c0c08cb31956086c624868f0cc6068c16e81c901722b1c0f24013804a0c1c0098021004a026404a8035015a399201ac095011a32cc01282670c56198c04c8c4912fe365467a86670e0a1e6c39483290e2600d478985b702aa056420b832b01ca3fcc11387c8812b04940468cb302b6104c0128307034202f43318e01185600641948034802732cc0128013153e1e1c08240358b9e17440a7867a802700946598099011a004c133803502b60c8c055816317e900d60128267027e02341838fd109721c3c194879b0bf202048e585cf1e26072a009c13f011a009405e815f031e004c191813c804b00d4070831b063e039c17082ff182a026460987b30d1e00940e480a5012a04d2052cfb9014a46a405380bb0b42091448140e78636003a01ac0991966197c18e80e7022e18ac190818503d245e43d9875f0d1e32ac16e8035034607242c5808101aa46740c4819b11dd07a608b862b0cbe02342098ca90f661e5c3478ccf0102045c65582dd0346072456383250436030466d80d483cf0e1c07441e58ba202020c9c0050cf2064c26f41e3893625620e1c1c31b4d07862dd8cb283a3168404041c18382037a0a9c17d023a054a0e0c1c101dd028627a81ac812b025405041cf844203220e6c731211d053e31f808081c7053c27a84b70a35031e73280e30222031c8d641c7803a071a0e5c15f02b61e1c07341c9806217ea0e3cdb921490256064809502d9071662c8dfd037a37ea0e1cc3f00ce36a20e0c0d1023a02fa0dfc10f04420422033c3cf00cd06f61e9806680d701ac03341bb87aa019a0dcc3d900cd01b60368066836f0f6c03341b58796019a0d9c3b300cd06be2548066804713b401141ad89de008a0d5c4f3004506a62e191fc834b04ac61041a389162d7209ac48b026901f6245807c815b122c0564021891600820d0c48b15c9067e2458bec833b122c5e1419b89162ffa0ccc48b1765065e24589bc832b122c7de41938916437a0c8c48b1051063e245883e831b122c5e6418989162df20c3c48b159d06162458b6e8303122c5d0417d89162efa0b6c48b1649057e2458a6a82b7122c55d415989162e2a0aac48b119d054e2458a06829f122c516413d89162712092c48b1565045e2458aae821f122c5624109891629d2082c48b150903fe2458a6481fb122c5c240fb89162fc207cc48b16d503be2458be081cf122c5ba40e189162be206ac48b16f1034e24588aa81a3122c57340c989162952062c48b13fd030624589f2817f122c51840bd891628fa055c48b13a902a62458a1e8143122c4f5409f8916285204cc48b178d02262458a8f0ba62a42043c48b100e2daa03cc0e10181018e16e8b0a80b30b5416e8a6280af01640a9404f85a20b92018c59d00cd00761c580668037133c01640158946019a004c5630ad6188a001c00900060c7c09540098012000c06a8ea31e8e133c8418523202a114c31d80150c3e006c36089fb17ed006e09584530a4619f400d80ff070a0c8c0d28f37087a11ba00dc12b01de433c1c28323087a224a00ac1010c4604b400a82f28007000c02b80d50a46405422984e10c7619f429484cf00ce006c00480230062119c00e8087009e474c622880b20d20c7c08780a91106018c04c893e80c73974328814f0142018c1ed815500f1000e00180318c7603542918057064602ac04f400381aa000c4a1863b0a46405422980570646173c33e84e10a52133c033801b0012008c330801d009e0bf4054803101120e3c5f4897681531ffc5fb4089a45615fc06a8943127e127c00480230cc200c442c875d0f2248e40544063811202f426d8062817b056466b4089999a0f3466940038c760354291901500ae0c8c270867d0a52133c0018467003a021c8e9906905fa397200ec1a702da022440540038c760354291901508a6015c00d867d017e) (ReplayFast.packedGroup 6 0x354c0ae814304960c847608d82800f001c19180f500a9020e006802d000e0c8c095804901020fd41f98c3f1b5e096c1298d9b183a0002024c00d00fe015c23c802d093e12343b087130636012202bc957001a01fc191812b001600b4040801b1656015c6d684fb1669015e006802d064604ac040801b1656002c4d98d7103b2015a03fcb27064601ec0a6800d000e01fc59e83230256020c2d2858b1b5d020e1908323025601ec11781291b0501fe006800b064604ac003807b0c5600b459e813f145230fc03689a902e60c8449b405786462772003c00d13ee0c6c003800d005a14a41918a2680ab04e41224007801a00b45148323025604fc00381c31a2a113c31e8882800f002c00388af16c20d2c1908cc2800f003403f813f064604ac0168a29187e2f3c6d481bb1b5e0c8402a8057202e001a02bc00d064604ac09f87f1086a00b42918dad179e36a42238e4d1ae206c45148c3f0a2e202c0a290d30542080457a805680ff002c5348321173a0daa03bc00d0c7603748f2405580aa3ecc0e1400b80160c84117831b00f62a240448663181a088451a400b864200340418123245615fc0018b9d001601dc03f82d5182901fe18d89a68017002c18d815680170034041922b0afe198c03b85bb0b8e002c1908a7c80170034915857f010601fc33180770b8e295c005832100f609e4539400b801a00b4041812314ae296c915857f0cc601dc00181b3010e17ac8f8800b134a3abc65f85ed04aa093c76f812f1cd9021e006922b00061faa03fc08706360c8c03d808b00fe02344f785c30162253a046c087011601fc03d83e10646245a03fc31b064601ec596807f13d9022e006922b0afe020c045866300ee171c2dd83230642270a045c00d0246021c52b8a5b245615fc18d832300f618ac4f881b3182e046419089ba81130034041922b0afe01de006863b00f618ac016849f00ed021e19189de81070c8400680030636007c03d8323165648ac041808714ae02244df8a83150214c43b9870902d229da044c00d0646000c18d801f00f60bb4595802d093e0224515822105f22f9a044c00d00060c6c00f878700f5021e03d8a7f0f0e2ff2041c00d00f60bb42bf800318fe020a042c00d0e921952040c06d145230fa03ec06d187d01ee1918aa515362a644e3800d0cbe24fc016849f0b7604ea03bd187024e1f4a032c065153d01c6006802d06b20d8c18d832106ca13440958071009601dc00f894f03b2324203bc04b190a04ac061807700f62b5c12d8257187101ee474822f1d8208341d0919c80ef030c1088da3187a36746cc8259061236046af8ec1201a05d2038c04b13ba271c4ec89e30c5e277a030cc43235d013e08d809d0461010603b8bfc807f46840064035800208e4774849519d9009662c8cbf0072008624b8b3c803b32ec76681bd03723b2c7c68ec8803332c40dc8eac8027330476b80671db1003e0658f78801b036c00683210026078400780ef01f6021c042400f8cba003409f81e1039e3142006c01903c232cc32f800d021e02ac0128186801b004c659801d001a006432f80c5024a065c31481e10cce1c4c06f877301fe0c740c2400d83c2006400e800f01b618a4659865f0cce1c7c389810b0fb2008401a85d3001900d63b980fc801b18a432f86670e26047417d87b30f361b7c01a832d065e034c3cf808b02260bbc4fe8611008215041b8887b001a1b4c37e91350c0e441c6968ba8806b18a447586070f3d008665980bf018201f41968d4119160cd43398161081a0282007ccb30cbe006418e800f0ba602240e080d0801f00743148cb3063a042c3d481e1001e17da00ec01d1966197c00c80ef15fa027c0be819900420c740848e011802024c018846516550076659801d15fa197c077819900420c7408482d90032027c70081bf051d008657e81e101aa065416e80d9013500766598021003a078400c80c10cbe0624012c5e7010900760128cb301f2174c18e81e10192197c00e4025804232cc0f080190cbe0614062831d01fe01c43838121024900860f0801901f218a46448f6d004203143b981248043078404d4019863e006200ec2d900c1006600c801d064a03fa00ec0e118ae036a00cc0db0c56078407086630f661c1465983250192099c1108efc802705dc0098085023601dc659401380260a9423284ae8027036c0bb8013013200943318517004200641768e010ece1e0400284a108f22474071867d065232cc00e8219027900661918018804300640128099031a061c17686630f3e0c8c054401d864200660b680190026009404c85170cc638043e3876b006a00740c68cc50e2e00fc25b401d804a198c70080990d123db406d8f830436006400e87b30f361d540104035804a198c70080990d123db406d8f830436006400e87b30f361d5457e8021996603a420983870722333c0e881a28033009406d801d0132198c0098e010f8e1a243ad8f6d00322bf47c1821b15fe203c2508e5703460e1c0104019804a026433180131c02199c398803500320c0c04f4019806a009406d82ed0cc6380404c80130cce1cc43e387150d123db43d98755010201ec843825f011a076c0ef81d503223d447c1804f0a7a006408f8115100a086c10182cb033e1b4436a86d3053e052c37e80b3011e09bc20a8430811b026401286631c02))) (q (q (ReplayFast.packedGroup 6 0x3b2c71e806b01ee126c03787a2801b001c84480a10e9600dc029815101a6090c6314007801e0054006809f0afe0214203822f00261d9402f8015008e0034003865d0baa016460991250b8e2a1a009c00d001e027c042822f080e0054481400f8026003a00ac00d010d004e0238e0f001a027c0438013021a2c1c0e280430032005424b80168033004c293809f021a2c1c136800d010e011c70780dd1d5d004e0068087008e004c00a80170366016200bc00d01bd00560198eb08027003404380471c1e004c06f8eae8027011c7078edb1db2020430c8007092a13f46fd912f00450036009800d002a005c00c80cd01ae05044818909010a274200cc019002e005400980470166050c0a280290196350c1e3831d0bd2000402e8039018500667e38017802a003402380130166005c068907700e200048a9802b078e00e40128b3d049e339a00bc019002a003402380130166007401083c70052005c04f80850a6e04b41558c69063a0302015c9091206021429b4021889e00760098047001a0c7400080070166007406480c300b600d404284f50c6a031200ecdf70c5a3b2c0108ecc8033011c07c4015813e101c006c047001a027c04085a90c2e0242006c047013e383c0068013000e02cc2d485490032350c06d831d003a02c406480151fe100660238e0f001a027c2d485491206004e02380130032001c0598b0511d2013432288f3063a027c01d802b1dce010c7378ecd23fe474c1128085018900ee00380b31dbe3abc7368ecb23fe09541128cbf018a02148e9402b800e02cc01591ff007639ac2de8225007a474a01dc5d5018500ae0598ed300a2380a00ccd4301ae30a2009c04701e100360738012800f027c00380850166018c5b28aa9005e2d7a003c0b3001a001c0408099183a035c05e83c504722d92006c0070166011c04f8081183a185c05380f3016a021c2d482bb04560c7414b8075166a00346344007808e02cc003807b00560b7475880331d5e03ac00c4033836a06f47568f23196100ae04f857f0166001c571807b010a301c16e85c3182a14fa003c09f00660214059800700d201ca003c007016600ac2f08038800f00cc042802b000e033c1fb8061120500ce0158007017616a403c80fb1206152470780e68057001c16282c7019e02cc121802b00763ad401985a9078203a4757403381663aac758824300560214019831d078e23cc67380c880a3125c0644007848a02cc0288007015d0146059805100d201e4042807395522d7c039807e80f302cc7d989870a39014607c9153121200e401d83ef00333e3400c403b8166001a01cc001007600e42af91e6806702cc11780510065018e04780a4801f11ac007928323a603b44888472801f011c00780b31c1e018c59e85e1096a174476f81bd198d003e007804781320202021c0fd22a5003e05980431dc603bc0078ee6807b021403c400f8166144c00791df1e0207ec2909255015a00f2021cc19016613d407a80f90086035405382bb1eaa2b8c6558c0701c225c2021c047008603f64748c6a808703d402382471d62016447d829f0086352404f40479d6200048a9851d04a2011c6a48ee481f7454c357851c81eb02cc2f08ee701f63b6411c85d51dce03d477280b301d202cc77388e900f239bc1128aa881d302140d980e881f703d4772804d089e0f141e3808507ee14dc7f840f581ea03e477385570ab23b6442f800081f302cc2f040f58166035c75885ef0bc23b9a077c00f0f3103a62e88bee81cf039c65f81b91da9039e0da81bd1979018e00a81af1655003600a80c8800f001c03140038006003202cc00700b10396003894081c7048c00640a381460032070c1310019037e00387fa816b001c05a40dd800e22e206dc007248903660038f3681af001c63240d5800e3392069ca57001903460038bda8193001c2e540c7800e19ba062c0070c41030e00384f88183001c48340bf800e291205ec00711b102e6003853481673ccc00640b1800e2baa056c00724c502ae80a800c8153370c00640a7800e42f2052cf4100190286267800c813f196c006409b8c96003204cc63d0019025e0038afc812b001c1a14093800e07da047c5a30019023600389508117001c5494089800e2c0a043c00705c102162d2800c8107195400640818cae003203fc007161501ee0038ba280e3001c1a440618a6e0f1a02bc00705f9006e00d89dc80ab001c57f403782061d2c006864b0a8a0402019c0070292051a00dc01b1532001c57e8b2b0c560c0c394810b166100c6003800d153246dc2d285a3165a00bc597401b803600340018b3480372a6400680070c562bf40018037165a059c59787df175a0c740b98a48801701b436488d6800f0c8c003800d003604fc001800b00f600cc4cf8031064224d4110816f0ba6266a019c321001a006c09f800b00f600c40368179149100b63ae879100c1001e006802d000e1944019400b864601ec00580550cbe284a02ac00d0c1a182c03d8e3b00590126655895e801704fc00585c70b760c845294033945201c2005c00d005a060c03d40078646012c003800d064604ac0418da9005a0124040801b00fe002c099849b1b5a144c4d98d71040210241ff9047064202140198d82800f0034016832302560124040801b000e000402b807f08f2127c24687610d96) (ReplayFast.packedGroup 4 0x340038001093e001402a8097011601fc04680e3185a046c0168088800b0004002893f12ce258400ac0e3005e257a002c007002e001424f81dd0026005200bc0311669005655480e3015202ac55083290b9e0b741aa81a8802707748ee8285009e1d8412a81cc800b2d0c5938a9b12b2001417b400d800e127c27d8055164e2a6c05b895880030034005831f0016000c007800123e60912000c32500020254003849f010e01745db8909120602fc2d48f8b0a920f0c16a80a31d5e019c756400d8016000c18f800500ee11cc05d80d90fb9002e001800d00160214049812b007e012c6d78d710b160392006c00d0026000c00380930256012c6b88c0b01ca031c2c28daf0812080400a40138132020c047800d8006002e26880068007000c006801301a606940058015809224fa005c007001a04ac00980150142034c24f801b002e369c02289e50112075c0054017800e0284842807c802b00340254013800e3454003800d009604ac6a9800f1b52148c2948dad1cba078a007ca29000d00360038a29063e001c0bf80a10006148c294800d001e0324060806d1cba12ac62c8ea30936420c65f400f8006025400380a119763b2403381b71d963b44841809b1295003600385290a46000c04a80a10a2e2f3c0068e5d018232ec6fb8ecf1b4a)) (q (ReplayFast.packedGroup 3 0x350c2a38902800700040a281430106026406580270482003c6a189088003001c00184d10002026404780828003000c0008005001a002c02a8097000e127c04681370115002e0018001000a00340058007093e22c44ab400b80060004002800d000e127c0058959153605944ca400b8006002c0078001000a0034008893f132a1e043ac91930222397405c8ef48023001c24f801312c2004400a89668023001c24f801312c219a418f80c10fbd0036003849f153e2cac59c8b5312ba003404e87d91c610016001800b000a2ce454f8b2b12ba0f8418f801e801b001c0328a9f1656127c008822516ae038c020400589ea) (ReplayFast.packedGroup 1 0x15c00091cd028a050c0658027020e000c00280090481001600081450286000c0038001239a041c04d8623001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25738 : (runProg 6 (evenMask 217) (s25738,get4 s25738 0) p25738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h46 h56 h64 h76 h84 h90 h91 h94 h104 h106 h107 h117 h120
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s25738 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4010 u76 76) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R Z4992 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1860,Z5846,Z1860,Z1860⟩,⟨(R u57 Z2936 57),(R Z7255 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4343 u27 27) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5293,Z1082,Z1082⟩,⟨(R u57 Z2102 57),Z6791,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3263 u125 125),(R Z7588 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4668,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5435 u27 27) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2426,Z6898,Z2426,Z2426⟩,Z3527⟩,⟨⟨Z653,(R Z4842 u76 76),Z653,Z653⟩,⟨(R u65 Z1701 65),Z5572,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2667 56),Z7084,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4084 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z875 20),Z5030,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1920 u117 117),Z6716,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),Z7400,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z295,(R Z4386 u107 107),Z295,Z295⟩,⟨Z1129,(R (R (R Z5321 u27 27) u90 90) u91 91),Z1129,Z1129⟩,⟨Z2243,Z6814,Z2243,Z2243⟩,⟨Z3375,Z7630,Z3375,Z3375⟩⟩,⟨⟨Z461,(R (R Z4741 u76 76) u106 106),Z461,Z461⟩,⟨(R u126 (R u94 Z1541 94) 126),(R (R Z5459 u27 27) u91 91),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6929,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3606⟩,⟨⟨(R u94 Z690 94),(R (R Z4869 u76 76) u107 107),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1754,Z5636,Z1754,Z1754⟩,⟨Z2695,Z7124,Z2695,Z2695⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R Z5207 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z6740,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R Z7449 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),Z4463,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5376 u90 90) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2259,(R Z6844 u28 28),Z2259,Z2259⟩,⟨Z3427,Z7719,Z3427,Z3427⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4787 u76 76) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1600 u91 91),(R (R (R Z5479 u27 27) u91 91) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2584,Z6988,Z2584,Z2584⟩,Z3647⟩,⟨⟨(R u71 Z736 71),Z4931,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1814,(R Z5720 u107 107),Z1814,Z1814⟩,⟨(R u62 Z2781 62),Z7156,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4311 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1024,Z5241,Z1024,Z1024⟩,⟨(R u104 Z2058 104),Z6760,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7514,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4584 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5407 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2318 u46 46),Z6879,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3469,(R Z7757 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z599,(R (R (R Z4808 u27 27) u76 76) u91 91),Z599,Z599⟩,⟨Z1640,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1640,Z1640⟩,⟨Z2640,(R Z7058 u28 28),Z2640,Z2640⟩,Z3715⟩,⟨⟨Z779,(R (R Z4958 u27 27) u91 91),Z779,Z779⟩,⟨(R Z1843 u40 40),(R Z5788 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2872 u117 117) u120 120),Z7203,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4026 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),(R (R Z5012 u106 106) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1864,(R Z5859 u117 117),Z1864,Z1864⟩,⟨(R u57 Z2942 57),Z7274,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4352 u27 27) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5299 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2151,(R Z6796 u28 28),Z2151,Z2151⟩,⟨Z3325,(R Z7593 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),Z4688,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R (R Z5441 u27 27) u91 91),Z1461,Z1461⟩,⟨Z2437,Z6904,Z2437,Z2437⟩,Z3563⟩,⟨⟨(R Z673 u30 30),(R (R Z4849 u76 76) u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1713,Z5592,Z1713,Z1713⟩,⟨(R u56 Z2672 56),Z7092,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4113,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z5037,Z882,Z882⟩,⟨Z1924,Z6720,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7415,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4407 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5326 u27 27) u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,Z6818,Z2247,Z2247⟩,⟨Z3382,Z7674,Z3382,Z3382⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4746 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1553,(R (R (R Z5465 u27 27) u91 91) u106 106),Z1553,Z1553⟩,⟨(R u104 Z2498 104),Z6938,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3615⟩,⟨⟨Z705,(R (R Z4875 u76 76) u107 107),Z705,Z705⟩,⟨Z1761,(R Z5666 u106 106),Z1761,Z1761⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7130 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4256 u27 27) u90 90) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z971 20),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1996 7),Z6745,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7461,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4480 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R (R Z5382 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2264,Z6849,Z2264,Z2264⟩,⟨Z3434,(R Z7733 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z547,(R (R Z4793 u76 76) u90 90),Z547,Z547⟩,⟨(R Z1604 u91 91),(R (R Z5483 u27 27) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2602,Z7025,Z2602,Z2602⟩,Z3656⟩,⟨⟨(R u71 Z745 71),(R Z4940 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,(R (R Z5754 u106 106) u107 107),Z1818,Z1818⟩,⟨(R u62 Z2789 62),Z7170,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3874⟩⟩,⟨⟨⟨Z141,(R (R Z4318 u27 27) u91 91),Z141,Z141⟩,⟨Z1038,(R Z5249 u107 107),Z1038,Z1038⟩,⟨(R u104 Z2074 104),Z6766,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3211,Z7520,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z365 71),(R Z4594 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5419 u27 27) u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2336,Z6885,Z2336,Z2336⟩,⟨Z3500,(R Z7767 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z625,(R Z4813 u76 76),Z625,Z625⟩,⟨Z1649,(R (R (R Z5505 u27 27) u91 91) u117 117),Z1649,Z1649⟩,⟨Z2647,Z7066,Z2647,Z2647⟩,Z3729⟩,⟨⟨Z788,(R (R (R Z4962 u27 27) u91 91) u117 117),Z788,Z788⟩,⟨Z1847,(R Z5800 u107 107),Z1847,Z1847⟩,⟨(R Z2876 u120 120),(R Z7217 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4058 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z5016 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1874,(R Z6411 u28 28),Z1874,Z1874⟩,⟨(R u57 Z2946 57),Z7299,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z262,(R (R (R Z4356 u27 27) u91 91) u117 117),Z262,Z262⟩,⟨Z1103,Z5312,Z1103,Z1103⟩,⟨(R Z2162 u46 46),Z6804,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3341,Z7605,Z3341,Z3341⟩⟩,⟨⟨Z440,Z4730,Z440,Z440⟩,⟨(R Z1472 u30 30),(R (R Z5446 u27 27) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2451,Z6920,Z2451,Z2451⟩,Z3569⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4859 u76 76) u106 106) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1729,(R Z5615 u106 106),Z1729,Z1729⟩,⟨(R u56 Z2678 56),Z7100,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4195 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),Z5056,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6729,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z3020 57),Z7427,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4430 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5344 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2251,(R Z6829 u28 28),Z2251,Z2251⟩,⟨Z3388,(R Z7693 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4769 u27 27) u76 76) u91 91),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1574 u27 27),(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2518 57),Z6960,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3619⟩,⟨⟨(R u7 Z714 7),(R Z4884 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1770,(R Z5673 u107 107),Z1770,Z1770⟩,⟨Z2735,Z7138,Z2735,Z2735⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4275 u90 90) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z977 20),(R (R Z5217 u27 27) u91 91),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6749,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3117,Z7483,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4554 u106 106) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1191 56),(R (R Z5389 u90 90) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6860,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3445,(R Z7739 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z553,(R (R (R Z4800 u27 27) u76 76) u91 91),Z553,Z553⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5488 u27 27) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7042,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3666⟩,⟨⟨(R u71 Z751 71),(R Z4946 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1826,(R Z5762 u106 106),Z1826,Z1826⟩,⟨(R u56 Z2826 56),Z7191,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4331 u27 27) u91 91) u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1047,(R Z5271 u106 106),Z1047,Z1047⟩,⟨(R (R u104 Z2080 104) u120 120),Z6772,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R Z3234 u64 64),(R Z7529 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4616 u107 107),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1245 57),(R (R Z5424 u27 27) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6889,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3509,Z7827,Z3509,Z3509⟩⟩,⟨⟨Z641,(R Z4826 u76 76),Z641,Z641⟩,⟨(R u1 Z1666 1),Z5526,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,(R Z7072 u28 28),Z2656,Z2656⟩,Z3738⟩,⟨⟨Z804,Z4974,Z804,Z804⟩,⟨(R u104 Z1851 104),(R Z5816 u107 107),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u56 Z2891 56),(R Z7238 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4063 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z5021 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z6555 u28 28),Z1893,Z1893⟩,⟨(R u121 Z2956 121),(R Z7322 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,(R (R Z4366 u27 27) u91 91),Z269,Z269⟩,⟨Z1114,(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),Z1114,Z1114⟩,⟨Z2204,Z6809,Z2204,Z2204⟩,⟨Z3355,Z7615,Z3355,Z3355⟩⟩,⟨⟨Z453,(R Z4737 u76 76),Z453,Z453⟩,⟨Z1487,(R (R (R Z5450 u27 27) u91 91) u117 117),Z1487,Z1487⟩,⟨Z2461,Z6924,Z2461,Z2461⟩,Z3593⟩,⟨⟨Z683,(R (R Z4863 u76 76) u106 106),Z683,Z683⟩,⟨Z1737,(R Z5628 u117 117),Z1737,Z1737⟩,⟨(R u56 Z2683 56),Z7107,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4218 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z918 20),(R (R Z5199 u90 90) u107 107),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1957,Z6734,Z1957,Z1957⟩,⟨(R u57 Z3032 57),Z7440,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4442,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5364 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2255,Z6837,Z2255,Z2255⟩,⟨Z3415,Z7708,Z3415,Z3415⟩⟩,⟨⟨Z515,(R Z4776 u76 76),Z515,Z515⟩,⟨Z1588,(R (R (R Z5474 u27 27) u91 91) u107 107),Z1588,Z1588⟩,⟨Z2560,Z6976,Z2560,Z2560⟩,Z3635⟩,⟨⟨(R u7 Z722 7),(R Z4921 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1789,Z5685,Z1789,Z1789⟩,⟨Z2744,Z7149,Z2744,Z2744⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z986 20),Z5229,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2019 71),(R Z6754 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3121 u122 122),Z7497,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4570 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1197 56),(R Z5397 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2295,Z6867,Z2295,Z2295⟩,⟨Z3451,(R Z7750 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z561,(R (R (R (R Z4804 u27 27) u76 76) u91 91) u107 107),Z561,Z561⟩,⟨(R u94 Z1633 94),(R (R Z5494 u27 27) u91 91),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2620,Z7049,Z2620,Z2620⟩,Z3708⟩,⟨⟨Z771,(R (R Z4952 u27 27) u91 91),Z771,Z771⟩,⟨Z1833,(R Z5774 u106 106),Z1833,Z1833⟩,⟨Z2838,Z7198,Z2838,Z2838⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4336 u27 27) u91 91) u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1075 u117 117),(R Z5279 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2086 57),(R Z6783 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7578 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4644,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),(R (R Z5429 u27 27) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2404,Z6893,Z2404,Z2404⟩,⟨Z3519,Z7849,Z3519,Z3519⟩⟩,⟨⟨Z649,(R Z4833 u76 76),Z649,Z649⟩,⟨(R u65 Z1694 65),(R Z5549 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,Z7080,Z2662,Z2662⟩,Z3753⟩,⟨⟨Z808,Z4983,Z808,Z808⟩,⟨(R u104 Z1855 104),(R Z5833 u117 117),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z7249 u28 28),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,(R Z3995 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4012 u76 76) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z4993 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1861 104),(R Z5848 u117 117),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u57 Z2939 57),(R Z7256 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4346 u27 27) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5294 u117 117),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z6793,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z7589 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),Z4670,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5437 u27 27) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2427,Z6899,Z2427,Z2427⟩,Z3530⟩,⟨⟨Z654,(R (R Z4845 u76 76) u117 117),Z654,Z654⟩,⟨(R u65 Z1703 65),Z5576,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,(R Z7085 u28 28),Z2669,Z2669⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4086 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z877 20),Z5031,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1921 u117 117),Z6717,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7404,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z296,(R Z4387 u107 107),Z296,Z296⟩,⟨(R u7 Z1132 7),(R (R (R Z5322 u27 27) u90 90) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2244,Z6815,Z2244,Z2244⟩,⟨Z3376,Z7631,Z3376,Z3376⟩⟩,⟨⟨Z462,(R (R Z4742 u76 76) u107 107),Z462,Z462⟩,⟨(R u126 (R u94 Z1542 94) 126),(R (R (R Z5460 u27 27) u91 91) u117 117),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u104 Z2485 104),Z6930,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3610⟩,⟨⟨(R u94 Z692 94),(R (R Z4871 u76 76) u107 107),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1757,Z5646,Z1757,Z1757⟩,⟨Z2700,Z7126,Z2700,Z2700⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4251,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5208 u27 27) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1992 7),Z6741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3092 u64 64),(R Z7450 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4467,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R (R Z5377 u90 90) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2260,(R Z6845 u28 28),Z2260,Z2260⟩,⟨Z3428,Z7721,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z4789 u76 76) u90 90) u106 106),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1601 u91 91),(R (R (R Z5480 u27 27) u91 91) u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2586,Z6990,Z2586,Z2586⟩,Z3649⟩,⟨⟨(R u71 Z739 71),(R Z4933 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1815 u107 107),Z5732,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7161,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4314 u27 27) u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z5242,Z1025,Z1025⟩,⟨(R u104 Z2061 104),Z6761,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7515,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4586 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5411 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2319 u46 46),Z6880,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3470,(R Z7763 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z609,(R (R (R (R Z4809 u27 27) u76 76) u91 91) u117 117),Z609,Z609⟩,⟨(R u94 Z1643 94),(R (R Z5501 u27 27) u91 91),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2643,Z7060,Z2643,Z2643⟩,Z3719⟩,⟨⟨Z780,(R (R Z4959 u27 27) u91 91),Z780,Z780⟩,⟨(R Z1844 u40 40),(R Z5791 u107 107),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2873 u117 117) u120 120),Z7204,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4030 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),(R Z5013 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1868,(R Z6131 u28 28),Z1868,Z1868⟩,⟨(R u57 Z2943 57),Z7287,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4353 u27 27) u91 91) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1098 u30 30),Z5301,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2157 u46 46),Z6799,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3326,(R Z7594 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),(R Z4696 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R (R Z5442 u27 27) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2441,Z6905,Z2441,Z2441⟩,Z3564⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4850 u76 76) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1723,Z5606,Z1723,Z1723⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7093,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4115,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,(R Z5038 u117 117),Z909,Z909⟩,⟨Z1931,(R Z6721 u28 28),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7416,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4413,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5328 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R Z6819 u28 28),Z2248,Z2248⟩,⟨Z3384,(R Z7688 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4747 u76 76) u117 117),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1555,(R (R (R Z5466 u27 27) u91 91) u106 106),Z1555,Z1555⟩,⟨(R (R Z2503 u110 110) u128 128),Z6939,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3616⟩,⟨⟨(R u7 Z707 7),(R Z4877 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u106 106),(R (R Z5668 u106 106) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7133 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4259 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1997 7),Z6746,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3105,Z7466,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z330 71),Z4486,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R Z5383 u90 90) u107 107),Z1182,Z1182⟩,⟨Z2266,Z6852,Z2266,Z2266⟩,⟨Z3439,(R Z7734 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z548,(R (R Z4794 u76 76) u90 90),Z548,Z548⟩,⟨(R Z1605 u91 91),(R (R (R Z5484 u27 27) u91 91) u117 117),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7038,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3661⟩,⟨⟨(R u71 Z746 71),(R (R Z4942 u90 90) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1820,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1820,Z1820⟩,⟨(R u62 Z2790 62),Z7173,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4319 u27 27) u91 91),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1041,Z5266,Z1041,Z1041⟩,⟨(R (R u104 Z2077 104) u120 120),Z6768,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z3231,(R Z7522 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z366 71),(R Z4598 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1235,Z1235⟩,⟨(R (R Z2342 u110 110) u125 125),Z6886,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3501,(R Z7768 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z629,(R (R Z4816 u76 76) u106 106),Z629,Z629⟩,⟨(R Z1657 u128 128),(R (R Z5508 u27 27) u91 91),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2648,Z7067,Z2648,Z2648⟩,Z3733⟩,⟨⟨Z794,(R (R Z4964 u27 27) u91 91),Z794,Z794⟩,⟨Z1848,(R Z5802 u107 107),Z1848,Z1848⟩,⟨(R Z2877 u117 117),Z7219,(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4059 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R Z5017 u106 106) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,(R Z6493 u28 28),Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z7300,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z265,(R (R Z4362 u27 27) u91 91),Z265,Z265⟩,⟨Z1105,(R (R (R Z5314 u27 27) u90 90) u91 91),Z1105,Z1105⟩,⟨Z2194,Z6806,Z2194,Z2194⟩,⟨Z3351,Z7608,Z3351,Z3351⟩⟩,⟨⟨Z446,Z4731,Z446,Z446⟩,⟨(R u94 Z1475 94),(R (R Z5447 u27 27) u91 91),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2452 u107 107),Z6921,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3570⟩,⟨⟨Z679,(R (R Z4860 u76 76) u106 106),Z679,Z679⟩,⟨Z1734,(R Z5617 u107 107),Z1734,Z1734⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7103,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4199,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5193 u27 27) u90 90) u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6731,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z3021 57),(R Z7434 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4431 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5350 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,Z6832,Z2252,Z2252⟩,⟨Z3390,(R Z7695 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z493,(R Z4771 u76 76),Z493,Z493⟩,⟨Z1577,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1577,Z1577⟩,⟨(R u121 Z2535 121),(R Z6961 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩,⟨⟨(R u7 Z716 7),(R Z4887 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R (R Z5676 u107 107) u117 117),Z1773,Z1773⟩,⟨Z2740,Z7143,Z2740,Z2740⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4276 u90 90) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z980 20),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6750,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7490,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4555 u106 106) u107 107),Z334,Z334⟩,⟨(R u20 Z1193 20),(R Z5390 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6863,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3446,(R Z7740 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z555,(R (R (R Z4801 u27 27) u76 76) u91 91),Z555,Z555⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5489 u27 27) u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7043 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3670⟩,⟨⟨Z758,(R Z4947 u90 90),Z758,Z758⟩,⟨Z1827,(R Z5766 u106 106),Z1827,Z1827⟩,⟨(R u56 Z2827 56),(R Z7192 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3879⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4332 u27 27) u91 91) u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1070,(R Z5272 u106 106),Z1070,Z1070⟩,⟨(R (R u104 Z2081 104) u120 120),Z6779,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R Z3235 u64 64),(R Z7530 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4618 u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5425 u27 27) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2347 u125 125),Z6890,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3512,Z7828,Z3512,Z3512⟩⟩,⟨⟨Z644,(R (R Z4828 u76 76) u106 106),Z644,Z644⟩,⟨(R u1 Z1672 1),Z5536,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z7074,Z2658,Z2658⟩,Z3739⟩,⟨⟨(R Z805 u76 76),Z4977,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1852,Z5817,Z1852,Z1852⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z7240,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,(R (R (R Z3990 u27 27) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4071,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z5022 u107 107),Z864,Z864⟩,⟨Z1894,Z6713,Z1894,Z1894⟩,⟨(R u121 Z2957 121),Z7337,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,Z4371,Z270,Z270⟩,⟨(R u94 Z1116 94),(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2207,Z6810,Z2207,Z2207⟩,⟨Z3359,Z7616,Z3359,Z3359⟩⟩,⟨⟨Z456,(R Z4738 u76 76),Z456,Z456⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5452 u27 27) u91 91),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6925,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3594⟩,⟨⟨(R u94 Z684 94),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1741,Z5630,Z1741,Z1741⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7118 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4219 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z943 u27 27),(R Z5200 u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 Z1963 104),Z6735,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3045 121),Z7442,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4443,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5371 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2256,(R Z6839 u28 28),Z2256,Z2256⟩,⟨Z3422,Z7709,Z3422,Z3422⟩⟩,⟨⟨(R Z518 u27 27),(R Z4778 u76 76),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1589,(R (R (R Z5475 u27 27) u91 91) u107 107),Z1589,Z1589⟩,⟨Z2576,Z6978,Z2576,Z2576⟩,Z3642⟩,⟨⟨(R u7 Z723 7),Z4923,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R Z5689 u117 117),Z1790,Z1790⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7152,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z989 20),(R Z5231 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2021 71),Z6756,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3123 u122 122) u128 128),Z7499,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4575 u106 106) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u20 Z1199 20),(R Z5401 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2310,Z6868,Z2310,Z2310⟩,⟨Z3454,(R Z7751 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z564,(R (R (R Z4805 u27 27) u76 76) u91 91),Z564,Z564⟩,⟨(R u94 Z1635 94),(R (R (R Z5495 u27 27) u91 91) u117 117),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2623,Z7050,Z2623,Z2623⟩,Z3710⟩,⟨⟨Z774,(R (R Z4954 u27 27) u91 91),Z774,Z774⟩,⟨Z1834,(R (R Z5779 u106 106) u117 117),Z1834,Z1834⟩,⟨Z2851,Z7199,Z2851,Z2851⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4338 u27 27) u91 91),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1076,(R Z5280 u107 107),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6785,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7581,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4646,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5431 u27 27) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2407,Z6894,Z2407,Z2407⟩,⟨Z3521,Z7852,Z3521,Z3521⟩⟩,⟨⟨Z650,(R Z4836 u76 76),Z650,Z650⟩,⟨(R u65 Z1695 65),(R Z5552 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2663,Z7081,Z2663,Z2663⟩,Z3754⟩,⟨⟨(R Z809 u76 76),Z4985,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u104 Z1856 104),Z5838,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z7250 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,(R Z3998 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4014 u76 76) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z819 1),Z5004,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u104 Z1862 104),(R Z5853 u117 117),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z2940 57),Z7262,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4350 u27 27) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1092,Z5296,Z1092,Z1092⟩,⟨(R u121 Z2128 121),Z6794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,(R Z7590 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z424 65),Z4671,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5438 u27 27) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2430,Z6900,Z2430,Z2430⟩,Z3531⟩,⟨⟨Z657,(R Z4847 u76 76),Z657,Z657⟩,⟨(R u65 Z1704 65),Z5586,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u20 Z2670 20),Z7088,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4095,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z879 20),Z5034,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1922 u117 117),Z6718,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7412,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z297,Z4390,Z297,Z297⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2245,Z6816,Z2245,Z2245⟩,⟨Z3378,Z7639,Z3378,Z3378⟩⟩,⟨⟨Z464,(R Z4743 u76 76),Z464,Z464⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5462 u27 27) u91 91),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2487,Z6931,Z2487,Z2487⟩,Z3611⟩,⟨⟨(R u94 Z695 94),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1759 u106 106),(R (R Z5663 u106 106) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2706,(R Z7128 u28 28),Z2706,Z2706⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4254 u27 27) u90 90) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5209 u27 27) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1993 7),Z6742,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7451 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4473 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R (R Z5380 u90 90) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2261,(R Z6846 u28 28),Z2261,Z2261⟩,⟨Z3430,Z7727,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1602 u91 91),(R (R Z5481 u27 27) u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2589,(R Z6994 u28 28),Z2589,Z2589⟩,Z3651⟩,⟨⟨(R u71 Z740 71),Z4935,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1816 u107 107),Z5733,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7167,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4315 u27 27) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1030,Z5245,Z1030,Z1030⟩,⟨(R u104 Z2067 104),Z6762,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u62 Z3181 62),Z7516,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4587 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u120 120),(R (R Z5413 u90 90) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2320 u46 46),Z6881,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3471,(R Z7764 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z620,(R (R (R Z4811 u27 27) u76 76) u91 91),Z620,Z620⟩,⟨(R u94 Z1644 94),(R (R Z5502 u27 27) u91 91),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2645,Z7061,Z2645,Z2645⟩,Z3725⟩,⟨⟨Z783,(R (R Z4960 u27 27) u91 91),Z783,Z783⟩,⟨(R u104 Z1845 104),(R Z5797 u107 107),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7211,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4042 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z5014 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z6363 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2944 57),Z7288,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4354 u27 27) u91 91) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1100 u30 30),Z5302,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2159 u46 46),Z6800,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3328,(R Z7595 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),(R Z4715 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5444 u27 27) u91 91) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2443,Z6906,Z2443,Z2443⟩,Z3566⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4852 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1724,(R (R Z5608 u106 106) u107 107),Z1724,Z1724⟩,⟨(R u20 Z2676 20),Z7096,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4119,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5040,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1934,Z6724,Z1934,Z1934⟩,⟨Z3018,Z7419,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),Z4419,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5333 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2249,Z6825,Z2249,Z2249⟩,⟨Z3385,(R Z7689 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4750 u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1557,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1557,Z1557⟩,⟨(R u57 Z2509 57),Z6942,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3617⟩,⟨⟨(R u7 Z710 7),(R Z4881 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u106 106),(R Z5670 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7134 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4263 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z974 20),(R (R Z5214 u27 27) u91 91),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6747,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3106,Z7470,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z331 71),Z4494,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,(R (R Z5384 u90 90) u107 107),Z1184,Z1184⟩,⟨Z2268,Z6857,Z2268,Z2268⟩,⟨Z3441,(R Z7737 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z550,(R (R Z4798 u76 76) u90 90),Z550,Z550⟩,⟨Z1606,(R (R Z5486 u27 27) u91 91),Z1606,Z1606⟩,⟨(R (R Z2608 u118 118) u122 122),Z7039,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3663⟩,⟨⟨(R u71 Z748 71),(R (R Z4943 u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1821,(R (R Z5759 u106 106) u107 107),Z1821,Z1821⟩,⟨(R u62 Z2792 62),Z7185,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4322 u27 27) u91 91),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1044,(R (R Z5268 u106 106) u107 107),Z1044,Z1044⟩,⟨(R u104 Z2078 104),(R Z6769 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R Z3232 u64 64),(R Z7524 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4600 u107 107),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1242 57),(R (R (R Z5422 u27 27) u91 91) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6887,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3503,Z7773,Z3503,Z3503⟩⟩,⟨⟨Z632,(R Z4819 u76 76),Z632,Z632⟩,⟨Z1659,Z5513,Z1659,Z1659⟩,⟨Z2649,Z7068,Z2649,Z2649⟩,Z3735⟩,⟨⟨Z799,(R Z4969 u106 106),Z799,Z799⟩,⟨(R u104 Z1849 104),(R Z5810 u107 107),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u56 Z2882 56),Z7223,(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4060 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5019 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1883,(R Z6495 u28 28),Z1883,Z1883⟩,⟨(R u57 Z2948 57),Z7303,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z267,(R (R Z4363 u27 27) u91 91),Z267,Z267⟩,⟨(R u94 Z1107 94),(R (R (R Z5315 u27 27) u90 90) u91 91),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2196,Z6807,Z2196,Z2196⟩,⟨Z3352,Z7609,Z3352,Z3352⟩⟩,⟨⟨Z450,(R Z4734 u76 76),Z450,Z450⟩,⟨(R u94 Z1476 94),(R (R Z5448 u27 27) u91 91),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2453 u107 107),(R Z6922 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3589⟩,⟨⟨Z680,(R (R Z4861 u76 76) u106 106),Z680,Z680⟩,⟨Z1735,Z5626,Z1735,Z1735⟩,⟨(R u20 Z2681 20),Z7104,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4206,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),(R Z5194 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1951 104),Z6732,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3029 57),Z7436,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4434 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z5353 u90 90) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2253,Z6833,Z2253,Z2253⟩,⟨Z3412,(R Z7696 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z500,(R (R Z4774 u76 76) u106 106),Z500,Z500⟩,⟨(R Z1578 u27 27),(R (R (R Z5472 u27 27) u91 91) u106 106),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2541 121),Z6965,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩,⟨⟨(R u7 Z719 7),(R Z4889 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R Z5678 u107 107),Z1787,Z1787⟩,⟨Z2741,Z7145,Z2741,Z2741⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4278 u90 90) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z982 20),(R (R Z5220 u27 27) u91 91),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2016 71),Z6751,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7491 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4562 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5395 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6865,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3447,(R Z7741 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z557,(R (R (R Z4802 u27 27) u76 76) u91 91),Z557,Z557⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5490 u27 27) u91 91) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2613,Z7045,Z2613,Z2613⟩,Z3675⟩,⟨⟨Z768,(R Z4950 u90 90),Z768,Z768⟩,⟨Z1828,(R (R Z5770 u106 106) u117 117),Z1828,Z1828⟩,⟨(R u56 Z2830 56),Z7193,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3880⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4334 u27 27) u91 91) u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1072 u117 117),(R Z5275 u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R u104 Z2082 104) u120 120),Z6780,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3256,Z7561,Z3256,Z3256⟩⟩,⟨⟨Z387,(R Z4619 u107 107),Z387,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5426 u27 27) u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2401,(R Z6891 u28 28),Z2401,Z2401⟩,⟨Z3515,Z7830,Z3515,Z3515⟩⟩,⟨⟨Z646,(R Z4830 u76 76),Z646,Z646⟩,⟨(R u65 Z1689 65),Z5540,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,Z7075,Z2660,Z2660⟩,Z3741⟩,⟨⟨(R Z806 u76 76),Z4979,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1853,Z5818,Z1853,Z1853⟩,⟨(R (R u56 Z2900 56) u64 64),Z7244,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R (R Z3992 u27 27) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4082 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z869,(R Z5024 u107 107),Z869,Z869⟩,⟨Z1897,Z6714,Z1897,Z1897⟩,⟨(R u121 Z2961 121),(R Z7355 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z272,Z4375,Z272,Z272⟩,⟨(R u94 Z1119 94),(R (R (R Z5319 u27 27) u90 90) u91 91),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2210,Z6811,Z2210,Z2210⟩,⟨Z3372,Z7619,Z3372,Z3372⟩⟩,⟨⟨Z459,(R Z4739 u76 76),Z459,Z459⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5453 u27 27) u91 91),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6926,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3595⟩,⟨⟨(R u94 Z686 94),(R (R Z4866 u76 76) u106 106),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1744,Z5632,Z1744,Z1744⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7119,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4227,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z956,(R Z5201 u90 90),Z956,Z956⟩,⟨(R (R Z1975 u110 110) u118 118),Z6737,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z3046 121),(R Z7444 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4455 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2257,(R Z6840 u28 28),Z2257,Z2257⟩,⟨Z3424,Z7714,Z3424,Z3424⟩⟩,⟨⟨(R Z519 u27 27),(R Z4782 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1594,(R (R (R Z5476 u27 27) u91 91) u107 107),Z1594,Z1594⟩,⟨Z2581,(R Z6982 u28 28),Z2581,Z2581⟩,Z3644⟩,⟨⟨(R u7 Z725 7),(R Z4927 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,Z5691,Z1791,Z1791⟩,⟨(R u62 Z2777 62),Z7154,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4307 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5238 u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u71 Z2022 71),Z6757,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7508,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4582 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5402 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2313,Z6870,Z2313,Z2313⟩,⟨Z3456,(R Z7752 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4806 u27 27) u76 76) u91 91),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1637,(R (R Z5497 u27 27) u91 91),Z1637,Z1637⟩,⟨Z2630,Z7051,Z2630,Z2630⟩,Z3712⟩,⟨⟨Z777,(R (R (R Z4956 u27 27) u91 91) u106 106),Z777,Z777⟩,⟨Z1838,(R Z5782 u106 106),Z1838,Z1838⟩,⟨Z2868,Z7200,Z2868,Z2868⟩,Z3884⟩⟩,⟨⟨⟨Z194,(R (R Z4339 u27 27) u91 91),Z194,Z194⟩,⟨Z1077,(R (R Z5281 u107 107) u117 117),Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z6786,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7584,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4666,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5433 u27 27) u91 91) u106 106),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2413,Z6895,Z2413,Z2413⟩,Z3524⟩,⟨⟨Z651,(R (R Z4839 u76 76) u106 106),Z651,Z651⟩,⟨(R u65 Z1698 65),(R Z5557 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2664,Z7082,Z2664,Z2664⟩,Z3756⟩,⟨⟨(R Z810 u76 76),Z4986,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z1857 104),(R Z5839 u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2933 57),(R Z7253 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z3999 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4022 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z5010,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1863 104),Z5856,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z2941 57),Z7270,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4351 u27 27) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1095,Z5298,Z1095,Z1095⟩,⟨(R (R Z2131 u106 106) u107 107),Z6795,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3323,(R Z7591 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),Z4676,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R (R Z5439 u27 27) u91 91) u117 117),Z1447,Z1447⟩,⟨Z2435,Z6903,Z2435,Z2435⟩,Z3534⟩,⟨⟨Z663,(R Z4848 u76 76),Z663,Z663⟩,⟨Z1712,(R Z5589 u107 107),Z1712,Z1712⟩,⟨(R u56 Z2671 56),Z7091,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4107 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z881,Z5036,Z881,Z881⟩,⟨(R Z1923 u117 117),Z6719,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z298,Z4391,Z298,Z298⟩,⟨(R u7 Z1137 7),(R (R (R Z5325 u27 27) u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2246,Z6817,Z2246,Z2246⟩,⟨Z3380,(R Z7650 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4745 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u104 Z2489 104),(R Z6936 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3613⟩,⟨⟨(R Z700 u110 110),(R (R Z4874 u76 76) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1760 u106 106),(R Z5665 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7129 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4255 u27 27) u90 90) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z969 u91 91),(R (R Z5210 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1995 7),Z6744,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7454,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4478 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R Z5381 u90 90) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2262,(R Z6847 u28 28),Z2262,Z2262⟩,⟨Z3433,Z7730,Z3433,Z3433⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4791 u76 76) u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1603,(R (R Z5482 u27 27) u91 91),Z1603,Z1603⟩,⟨Z2590,Z7016,Z2590,Z2590⟩,Z3653⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4937 u27 27) u90 90) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),(R Z5748 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7168,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4316 u27 27) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z5246,Z1032,Z1032⟩,⟨(R u104 Z2071 104),Z6764,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7518,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4590 u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5417 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2334,Z6884,Z2334,Z2334⟩,⟨Z3472,(R Z7765 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z621,(R (R (R Z4812 u27 27) u76 76) u91 91),Z621,Z621⟩,⟨(R u94 Z1646 94),(R (R (R Z5504 u27 27) u91 91) u117 117),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2646,Z7064,Z2646,Z2646⟩,Z3727⟩,⟨⟨Z787,(R (R Z4961 u27 27) u91 91),Z787,Z787⟩,⟨Z1846,(R (R Z5798 u107 107) u117 117),Z1846,Z1846⟩,⟨(R (R Z2875 u117 117) u120 120),Z7216,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4046 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z5015 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,(R Z6409 u28 28),Z1873,Z1873⟩,⟨(R u57 Z2945 57),(R Z7297 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,(R (R (R Z4355 u27 27) u91 91) u117 117),Z247,Z247⟩,⟨(R Z1102 u30 30),(R Z5308 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2161 u46 46),Z6802,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3335,(R Z7596 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z436,(R Z4716 u117 117),Z436,Z436⟩,⟨(R Z1471 u30 30),(R (R (R Z5445 u27 27) u91 91) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2449 u107 107),Z6919,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3568⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4853 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1726,(R Z5609 u106 106),Z1726,Z1726⟩,⟨(R u56 Z2677 56),(R Z7097 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4191 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5052 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6727,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u57 Z3019 57),Z7421,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4422,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),(R Z5338 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,Z6827,Z2250,Z2250⟩,⟨Z3386,(R Z7690 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4768 u76 76) u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1562,(R (R (R Z5468 u27 27) u91 91) u106 106),Z1562,Z1562⟩,⟨(R u57 Z2512 57),Z6955,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3618⟩,⟨⟨(R u7 Z713 7),(R Z4883 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u106 106),(R Z5671 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2722,(R Z7135 u28 28),Z2722,Z2722⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4274 u90 90) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z976 20),(R (R Z5216 u27 27) u91 91),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6748,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3107,Z7472,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z332 71),Z4545,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1187 20),(R (R Z5388 u90 90) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2285,Z6859,Z2285,Z2285⟩,⟨Z3443,(R Z7738 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z551,(R (R (R Z4799 u27 27) u76 76) u91 91),Z551,Z551⟩,⟨Z1614,(R (R Z5487 u27 27) u91 91),Z1614,Z1614⟩,⟨(R Z2610 u122 122),Z7040,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3665⟩,⟨⟨(R u71 Z749 71),(R Z4944 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,(R (R Z5760 u106 106) u107 107),Z1822,Z1822⟩,⟨Z2825,Z7189,Z2825,Z2825⟩,Z3877⟩⟩,⟨⟨⟨Z163,(R (R (R Z4330 u27 27) u91 91) u106 106),Z163,Z163⟩,⟨Z1046,(R Z5269 u106 106),Z1046,Z1046⟩,⟨(R (R u104 Z2079 104) u120 120),Z6771,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R Z3233 u64 64),(R Z7527 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4614 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),(R (R Z5423 u27 27) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6888,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3505,Z7778,Z3505,Z3505⟩⟩,⟨⟨Z635,(R Z4824 u76 76),Z635,Z635⟩,⟨(R u1 Z1663 1),Z5519,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,Z7071,Z2651,Z2651⟩,Z3737⟩,⟨⟨Z800,Z4973,Z800,Z800⟩,⟨(R u104 Z1850 104),(R (R Z5813 u107 107) u117 117),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u56 Z2885 56),Z7227,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4062 u27 27) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5020 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,(R Z6543 u28 28),Z1885,Z1885⟩,⟨(R u121 Z2955 121),Z7309,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,(R (R Z4364 u27 27) u91 91),Z268,Z268⟩,⟨(R u94 Z1113 94),(R (R (R Z5316 u27 27) u90 90) u91 91),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2198,(R Z6808 u28 28),Z2198,Z2198⟩,⟨Z3353,Z7614,Z3353,Z3353⟩⟩,⟨⟨Z452,(R (R (R Z4736 u27 27) u76 76) u91 91),Z452,Z452⟩,⟨Z1484,(R (R Z5449 u27 27) u91 91),Z1484,Z1484⟩,⟨Z2454,Z6923,Z2454,Z2454⟩,Z3591⟩,⟨⟨(R u94 Z681 94),(R (R Z4862 u76 76) u106 106),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1736,Z5627,Z1736,Z1736⟩,⟨(R u20 Z2682 20),Z7105,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4215 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5198 u90 90) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1954 104),Z6733,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3030 57),Z7437,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4435 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R Z5354 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2254,Z6835,Z2254,Z2254⟩,⟨Z3413,Z7705,Z3413,Z3413⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4775 u76 76) u107 107),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1583,(R (R (R Z5473 u27 27) u91 91) u107 107),Z1583,Z1583⟩,⟨(R u121 Z2542 121),Z6969,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩,⟨⟨(R u7 Z720 7),(R (R Z4899 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z5679 u107 107),Z1788,Z1788⟩,⟨Z2743,Z7148,Z2743,Z2743⟩,Z3858⟩⟩,⟨⟨⟨Z88,(R (R Z4279 u90 90) u107 107),Z88,Z88⟩,⟨(R u20 Z983 20),(R (R Z5221 u27 27) u91 91),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2018 71),Z6753,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7494,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4566 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1196,(R Z5396 u90 90),Z1196,Z1196⟩,⟨(R (R Z2293 u76 76) u107 107),Z6866,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3449,(R Z7744 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z559,(R (R (R (R Z4803 u27 27) u76 76) u91 91) u106 106),Z559,Z559⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5493 u27 27) u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z7046,Z2619,Z2619⟩,Z3677⟩,⟨⟨Z770,(R Z4951 u90 90),Z770,Z770⟩,⟨Z1832,(R Z5772 u106 106),Z1832,Z1832⟩,⟨Z2836,Z7195,Z2836,Z2836⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4335 u27 27) u91 91) u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1073 u117 117),(R Z5278 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2083,Z6782,Z2083,Z2083⟩,⟨Z3257,(R Z7568 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z389 1),Z4643,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5427 u27 27) u91 91) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2402,Z6892,Z2402,Z2402⟩,⟨Z3517,Z7831,Z3517,Z3517⟩⟩,⟨⟨Z647,(R Z4832 u76 76),Z647,Z647⟩,⟨(R u65 Z1692 65),(R Z5543 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z7078,Z2661,Z2661⟩,Z3752⟩,⟨⟨(R Z807 u76 76),(R Z4981 u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1854,Z5831,Z1854,Z1854⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z7248 u28 28),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4083 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,(R Z5027 u107 107),Z873,Z873⟩,⟨Z1919,Z6715,Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z7398,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z294,(R Z4383 u106 106),Z294,Z294⟩,⟨(R Z1125 u118 118),(R (R (R Z5320 u27 27) u90 90) u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2242,Z6812,Z2242,Z2242⟩,⟨Z3373,Z7627,Z3373,Z3373⟩⟩,⟨⟨Z460,(R Z4740 u76 76),Z460,Z460⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6928,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3596⟩,⟨⟨Z689,(R (R Z4867 u76 76) u106 106),Z689,Z689⟩,⟨Z1750,Z5633,Z1750,Z1750⟩,⟨Z2694,Z7121,Z2694,Z2694⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4245,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5206 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1977,(R Z6738 u28 28),Z1977,Z1977⟩,⟨(R u121 Z3055 121),(R Z7446 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4462,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R (R Z5374 u90 90) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,(R Z6841 u28 28),Z2258,Z2258⟩,⟨Z3425,Z7716,Z3425,Z3425⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R (R Z4784 u27 27) u76 76) u90 90) u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1595,(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),Z1595,Z1595⟩,⟨Z2582,Z6984,Z2582,Z2582⟩,Z3645⟩,⟨⟨(R u71 Z733 71),Z4930,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1813 u107 107),(R Z5715 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2780 62),Z7155,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4310 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5239,Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z6758,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7512 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4583 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z5406 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2316 u46 46),Z6878,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3458,(R Z7753 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4807 u27 27) u76 76) u91 91),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1638,(R (R Z5498 u27 27) u91 91),Z1638,Z1638⟩,⟨Z2632,Z7057,Z2632,Z2632⟩,Z3713⟩,⟨⟨Z778,(R (R (R Z4957 u27 27) u91 91) u107 107),Z778,Z778⟩,⟨(R Z1839 u40 40),(R (R Z5785 u106 106) u117 117),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2869,Z7202,Z2869,Z2869⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4342 u27 27) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5292,Z1079,Z1079⟩,⟨(R u57 Z2100 57),Z6789,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7586,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4667,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5434 u27 27) u91 91) u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2423,Z6897,Z2423,Z2423⟩,Z3525⟩,⟨⟨Z652,(R (R Z4840 u76 76) u107 107),Z652,Z652⟩,⟨(R u65 Z1700 65),Z5570,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z7083,Z2666,Z2666⟩,Z3757⟩,⟨⟨Z811,Z4989,Z811,Z811⟩,⟨Z1859,Z5845,Z1859,Z1859⟩,⟨(R u57 Z2935 57),(R Z7254 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4002 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25738 ok25738)
