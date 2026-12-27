import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s32370 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539307) (lf 8560262124484747264048) (lf 155653)) (node (lf 125355399856260) (lf 864785690750517292) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564335817) (lf 1035937872572366920) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 1130525564072607792) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552835717) (lf 918828891312324652) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 105557411676212) (lf 3288719399) (lf 3288719399)) (node (lf 114912724066449) (lf 1035953265466703958) (lf 114912724066449) (lf 114912724066449)) (node (lf 16645021926) (lf 1130534362850115672) (lf 16645021926) (lf 16645021926))) (node (node (lf 10805764245) (lf 105560230330375) (lf 10805764245) (lf 10805764245)) (node (lf 105015911276715) (lf 102261695397942) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305037) (lf 1130491477332590612) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 8560199054298754662412) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 16643981323) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 1116994970223018042) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 138001058627616) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 6272631663363885400096) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3424633) (lf 118761215950936) (lf 1335443)) (node (lf 162734700544036) (lf 837764095804915756) (lf 162734700544036) (lf 162734700544036)) (node (lf 120410416439491) (lf 8486484170782192386124) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317522370664) (lf 118759604838488) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1302667) (lf 105557411659787) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 12885426228) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 126458467762266) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056315) (lf 7453151215494289850380) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 1008918476045942860) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 13422362678) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018337) (lf 1130531059751780372) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293467) (lf 828753600833699860) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 837755296490635292) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 12483117114) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076843046387410583718) (lf 1130507971080994852) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260747) (lf 7010528450110397169700) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074117765) (lf 774704900767711243) (lf 8781650085962545086532) (lf 11074117765)) (node (lf 837764100167843978) (lf 8043699245025388494892) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871693) (lf 125351037157460) (lf 130305886871693) (lf 130305886871693)) (node (lf 111830139851395718072385586) (lf 134704134651972) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1450129) (lf 1138740) (lf 1450129) (lf 1450129)) (node (lf 97318457409680) (lf 13690830900) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769431) (lf 126459138850916) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007277) (lf 7453178237092054122508) (lf 2007277) (lf 2007277))) (node (node (lf 8043618172539944263818) (lf 1138772) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581121) (lf 125351037157430) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005126304) (lf 134704134275094) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195179) (lf 8560009908611962896406) (lf 3195179) (lf 3195179))) (node (node (lf 123705863938193) (lf 105563585773596) (lf 123705863938193) (lf 123705863938193)) (node (lf 98530627489893313900199942) (lf 9150593972437638709312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 860233) (lf 138001058676774) (lf 860233) (lf 860233)) (node (lf 3424599) (lf 909828290939273254) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155211) (lf 1026906486276390940) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 11543429164) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 15301640276) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 1130525565817438282) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 864793387331960839) (lf 1220629) (lf 1220629)) (node (lf 1387172460461588500) (lf 1117012562409111604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909840411) (lf 1130491476795719692) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 7453232280287582666764) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 123154631311456) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695649) (lf 126450951569462) (lf 141300197695649) (lf 141300197695649)) (node (lf 107598678076773038304280644) (lf 1130507970409906202) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 7969714100451206758426) (lf 3359035) (lf 3359035))) (node (node (lf 12013887651) (lf 10469687324) (lf 12013887651) (lf 12013887651)) (node (lf 1477237858288345158) (lf 109958277005384) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 61030076801067) (lf 138002669322282) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440993) (lf 8781650071668893925418) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286731) (lf 3375473) (lf 972881985465417790) (lf 286731)) (node (lf 6912663591) (lf 1008900880973856812) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 136352864600136) (lf 1663051) (lf 1663051)) (node (lf 130307430383788) (lf 1130534360165761072) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7527046280383705464964) (lf 981879282806915083) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 5771804724) (lf 4228243499) (lf 4228243499)) (node (lf 8265082710607389065360) (lf 126450951569494) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1693419988264583256) (lf 1130534363923857512) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1515671) (lf 12886040640) (lf 1515671) (lf 1515671)) (node (lf 9224227824150620029098) (lf 105558753935414) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034775) (lf 1130496974890811412) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 6125012668180596998164) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 7084324429206577840156) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 1116994970223034426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 1130514567882424352) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227973) (lf 936845490254118944) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 3539321) (lf 999917876880851032) (lf 1089541)) (node (lf 25841543503907) (lf 8043645201829859950636) (lf 25841543503907) (lf 25841543503907)) (node (lf 981896882577490058) (lf 1008918473831350348) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958563) (lf 134705745166440) (lf 958563) (lf 958563))) (node (node (lf 1695903) (lf 5637570571) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 1008916274136809524) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 8486529217773582450784) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056411) (lf 8559955859918876213260) (lf 2056411) (lf 2056411))) (node (node (lf 85232590831888008332066826) (lf 112159515033676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 112157300195382) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556769312) (lf 1103472078725873686) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490077) (lf 972878684514615316) (lf 3490077) (lf 3490077))) (node (node (lf 10625756967207516225564) (lf 981870486713974812) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125907571875973) (lf 8486421113790339317824) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274597) (lf 138002669273124) (lf 7047274597) (lf 7047274597)) (node (lf 3391821) (lf 8560081973902582349860) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221798021) (lf 85771235541020) (lf 999913480042299466) (lf 13221798021)) (node (lf 26941055131661) (lf 918828889097732140) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 704596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007251) (lf 1103509465208782916) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 112155286749195) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 125351037141044) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 15435907174) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941693) (lf 8781343810401557757964) (lf 1941693) (lf 1941693))) (node (node (lf 18143888236565) (lf 9329000534) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047604256) (lf 1035947767908483126) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913040483) (lf 1103503964563554326) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 8191120063133374562326) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 900805694495195164) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1035933474525855808) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 138002669289510) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342681) (lf 1044936279760633894) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1155085) (lf 1116978478823964700) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 8412724198492798189612) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 136347495776340) (lf 16040730831) (lf 16040730831)) (node (lf 958549) (lf 118761215451224) (lf 958549) (lf 958549))) (node (node (lf 10182836931262867980292) (lf 102263910219834) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65425170161703) (lf 1117015860944044084) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696388194831515674) (lf 1130496974353940492) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3416479) (lf 7453250294686092181516) (lf 3416479) (lf 3416479))) (node (node (lf 6936696433977169445004) (lf 125351439925259) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595480224) (lf 7379562422871689527354) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108474425541) (lf 138002669191194) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506491) (lf 828755800259641370) (lf 3506491) (lf 3506491))) (node (node (lf 29140078338083) (lf 8412724189696705167388) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490512069) (lf 1008916274136924232) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133265261609002) (lf 1130531061228175402) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391845) (lf 114361558761520) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 999906881764573252) (lf 77978150488493595035746308)) (node (lf 15436406946) (lf 864785690750533676) (lf 15436406946) (lf 15436406946)) (node (lf 58829979607107) (lf 1117004865827668044) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503516619794991923246) (lf 134703463465030) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647185) (lf 94565113888779) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 7113982004) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229187940496) (lf 868438) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956185273) (lf 6051198665889813790732) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1515669) (lf 1008916274136809483) (lf 1515669) (lf 1515669)) (node (lf 9224227823600260169882) (lf 105560230330422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025195679) (lf 138001058529300) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227927) (lf 7305604288900155785236) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 8412490002516081475612) (lf 14966595743) (lf 14966595743)) (node (lf 55530505183301) (lf 119859250413626) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 1130522264463933472) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 8560172043696106668064) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 1071978769453793374) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 9150449846254446313516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710733) (lf 9150611993433217990732) (lf 59928551710733) (lf 59928551710733)) (node (lf 974931) (lf 1130514569895690302) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 123154631229492) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605713) (lf 1117002666804314164) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 1035951066711900256) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105595) (lf 6272568601973985820684) (lf 2105595) (lf 2105595))) (node (node (lf 102815008792731) (lf 5772050439) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405487) (lf 119852807913526) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490641) (lf 1130500273559961622) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244321) (lf 936857584076898324) (lf 3244321) (lf 3244321))) (node (node (lf 106113677910173) (lf 85769020948508) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026930679425286276) (lf 1008911876090413120) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274569) (lf 1103509463061299236) (lf 7047274569) (lf 7047274569)) (node (lf 3375445) (lf 1044936279626416164) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646725) (lf 918820090991050763) (lf 1044957173300133982) (lf 1646725)) (node (lf 59926403915789) (lf 981879282807242796) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 14630469716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 1103500669249847366) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 9328836662) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 688180) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987498056) (lf 138000521404464) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17249018049) (lf 7010483400919983849484) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279039888305635340) (lf 119853881704455) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197744825) (lf 1026943867054456886) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181459491) (lf 1130534358420930582) (lf 7181459491) (lf 7181459491)) (node (lf 3375413) (lf 8560172038198548529174) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 112160655638556) (lf 2886000675) (lf 2886000675)) (node (lf 126457260597442) (lf 136352327729216) (lf 126457260597442) (lf 126457260597442)) (node (lf 1117020816129425608) (lf 1044926381270302758) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473755) (lf 8560262118987189125158) (lf 3473755) (lf 3473755)))) (node (node (node (lf 81000833945388945089052676) (lf 94567328546860) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 1026915280154820652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972615) (lf 119853881704534) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 127557308424296) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 102263910383674) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 15301640244) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 1130507969470382092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 882806691430170636) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 15301640203) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4765294659) (lf 105565599039546) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1130531060154433562) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244351) (lf 114361558581274) (lf 3244351) (lf 3244351))) (node (node (lf 6778429477) (lf 1026906484061798428) (lf 6778429477) (lf 6778429477)) (node (lf 14564270279) (lf 13422477384) (lf 14564270279) (lf 14564270279)) (node (lf 7315742821) (lf 138001058758704) (lf 7315742821) (lf 7315742821)) (node (lf 3539301) (lf 7231979457584931782704) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1044943977549987910) (lf 1597573)) (node (lf 7046750245) (lf 94565113970732) (lf 7046750245) (lf 7046750245)) (node (lf 99740291233317385788735498) (lf 1026932871938097228) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040706222) (lf 16443375800) (lf 16040706222) (lf 16040706222))) (node (node (lf 1187979) (lf 11543085067) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 105558888153140) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 123159932829786) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812360888) (lf 828743704692031500) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1777825) (lf 112155958018059) (lf 1777825) (lf 1777825)) (node (lf 12953559213) (lf 981894675969933366) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 138002669142036) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 7010483405318030360596) (lf 3162395) (lf 3162395))) (node (node (lf 12819095703) (lf 85765531271196) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 9150611983537613340730) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 1130494776941264932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457353) (lf 828753601907441700) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1220741) (lf 3506557) (lf 8560181070686570725444) (lf 1220741)) (node (lf 102816082649251) (lf 8486403088396713525292) (lf 102816082649251) (lf 102816082649251)) (node (lf 12249124496039062568972) (lf 1117004865827848268) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007667) (lf 1130531062570352702) (lf 1007667) (lf 1007667))) (node (node (lf 10805715085) (lf 136347495333899) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 1026932871938015284) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348821) (lf 15033253984) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105589) (lf 6493947545257412608012) (lf 2105589) (lf 2105589))) (node (node (lf 120409073885339) (lf 9329000532) (lf 120409073885339) (lf 120409073885339)) (node (lf 105565935583390) (lf 136347495596086) (lf 105565935583390) (lf 105565935583390)) (node (lf 141302345441489) (lf 1103489670912180246) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260711) (lf 1071971070456479764) (lf 3260711) (lf 3260711))) (node (node (lf 10805813393) (lf 837755299711893532) (lf 10805813393) (lf 10805813393)) (node (lf 43435608825923) (lf 12885606464) (lf 43435608825923) (lf 43435608825923)) (node (lf 860261) (lf 1130500274633703462) (lf 860261) (lf 860261)) (node (lf 3490133) (lf 828759099599880230) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106507) (lf 85771235803164) (lf 106507) (lf 106507)) (node (lf 11068532857727317475340) (lf 11543412780) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 15033172052) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 1130531063107223622) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 9329000502) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 136347495612468) (lf 12550824083) (lf 12550824083)) (node (lf 16711885001) (lf 1103463281961631756) (lf 16711885001) (lf 16711885001)) (node (lf 3187075) (lf 6272631652368769122316) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638235) (lf 14630469639) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557171377) (lf 15033172022) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 765696606900404250) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 6272613645666841002010) (lf 3506485) (lf 3506485))) (node (node (lf 15235063971) (lf 1026906483659030556) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 112163608428616) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030211084331) (lf 138001058709546) (lf 61030211084331) (lf 61030211084331)) (node (lf 3277151) (lf 909828291207708714) (lf 3277151) (lf 3277151)))) (node (node (node (lf 112710479126669) (lf 837764092583575563) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 126455380754476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858317001) (lf 1035951066443415638) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798679) (lf 1103503968992739416) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777031044682629126) (lf 900825483422728203) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 16643981364) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 1130525561656688652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162383) (lf 8560172032700990390284) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 15436177510) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 918836585679126586) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041038983332) (lf 1130494776672829472) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375425) (lf 936859783502839834) (lf 3375425) (lf 3375425))) (node (node (lf 125905692565637) (lf 126454307012636) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906181) (lf 123158724870216) (lf 128107668906181) (lf 128107668906181)) (node (lf 893005) (lf 138002669371440) (lf 893005) (lf 893005)) (node (lf 3359083) (lf 972891880533196848) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155655) (lf 3211631) (lf 8781623053369664536624) (lf 155655)) (node (lf 125355869642884) (lf 918828887084269612) (lf 125355869642884) (lf 125355869642884)) (node (lf 15638077641) (lf 9150620998433449492552) (lf 15638077641) (lf 15638077641)) (node (lf 15906676941) (lf 1044931878425788464) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552966797) (lf 94563637493771) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 109955995058228) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 125351439925334) (lf 123709085556881) (lf 123709085556881)) (node (lf 2039929) (lf 1103509466953613406) (lf 2039929) (lf 2039929))) (node (node (lf 1237141) (lf 1116998270033264704) (lf 1237141) (lf 1237141)) (node (lf 105015911276699) (lf 12482723894) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304989) (lf 1103472078591655956) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 5682272796012252938260) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 16644137080) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 12482936890) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 1130507970812559392) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 6493992592248802672672) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3449251) (lf 122059750834270) (lf 1597587)) (node (lf 162734700625958) (lf 102266124582956) (lf 162734700625958) (lf 162734700625958)) (node (lf 8043708269824413548682) (lf 981896876067078220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657385143260479536) (lf 138003206307928) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1433739) (lf 109955995041803) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 918844280247222324) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486623812) (lf 1117012562409242714) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007723) (lf 936830095748923404) (lf 1007723) (lf 1007723))) (node (node (lf 50031738724379) (lf 1026932871938015243) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356211759) (lf 981896874993221686) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556818520) (lf 1130534358286712852) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326235) (lf 936842190913880084) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293661) (lf 864776894657511452) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 136351925076026) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266164902) (lf 1103490771363348516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293515) (lf 828759099465662500) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221601413) (lf 774704907143184412) (lf 1044949476047650886) (lf 13221601413)) (node (lf 837765199679471754) (lf 8265060173910305767468) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724033677) (lf 126450683002964) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 114362363633732) (lf 2023669) (lf 2023669))) (node (node (lf 1712273) (lf 102263909990454) (lf 1712273) (lf 1712273)) (node (lf 864788446912544912) (lf 5772050484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 1117018059967381604) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007261) (lf 7969687071156861091852) (lf 2007261) (lf 2007261))) (node (node (lf 8043618171440365453450) (lf 119856096297046) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 7114244150) (lf 35738356162593) (lf 35738356162593)) (node (lf 9445746397715736690848) (lf 138002669158422) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3244331) (lf 6272631657866327261206) (lf 3244331) (lf 3244331))) (node (node (lf 123708011454621) (lf 900805693018800156) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 123158187999296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 1130507971215212582) (lf 8121032777) (lf 8121032777)) (node (lf 3178841) (lf 114361558679590) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1269899) (lf 85769020735499) (lf 1269899) (lf 1269899)) (node (lf 130303739125925) (lf 981879283881033772) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448523) (lf 126450951569492) (lf 14027448523) (lf 14027448523)) (node (lf 2007157) (lf 1130531063375659082) (lf 2007157) (lf 2007157))) (node (node (lf 46732801122323) (lf 900822184887795723) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307680295) (lf 14630469684) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 1103472078054785036) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 828755799320117260) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638221) (lf 1117015862219309152) (lf 103914654638221) (lf 103914654638221)) (node (lf 7121298999747529801888) (lf 15435874358) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 107598678076773038304280612) (lf 1130511268944838682) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 6272631660065350516762) (lf 3391803) (lf 3391803))) (node (node (lf 15235113123) (lf 8486484144393913319452) (lf 15235113123) (lf 15235113123)) (node (lf 1477237858288345156) (lf 1117002666804412488) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 61030076604459) (lf 1130522265135022122) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490145) (lf 855785096081817648) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 999903583229689918) (lf 286739)) (node (lf 88859811120685952352403462) (lf 94565113954348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081294923) (lf 1008918473160163404) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 134702926594110) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 981879286095626284) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 119852807667764) (lf 7449468971) (lf 7449468971)) (node (lf 941365585509941392) (lf 1117019159478976598) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988130267224) (lf 5534689831825006821388) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1777815) (lf 918844280247222283) (lf 1777815) (lf 1777815)) (node (lf 9224227824150620029082) (lf 105558888153142) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105784551419033653416149022) (lf 1103478675661520916) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277077) (lf 6272586620770541846548) (lf 3277077) (lf 3277077))) (node (node (lf 10805829787) (lf 774704903452196892) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 12482953274) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 134704134357024) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 114361558630432) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1044953873154637912) (lf 1409392645)) (node (lf 58826892337187) (lf 8412580083304722071596) (lf 58826892337187) (lf 58826892337187)) (node (lf 981897982089117834) (lf 123158993305676) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958547) (lf 138004682702958) (lf 958547) (lf 958547))) (node (node (lf 1695919) (lf 9328820276) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 1026930672914726964) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308436063486509076) (lf 1026943867457142880) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056379) (lf 8781316788803793485836) (lf 2056379) (lf 2056379))) (node (node (lf 85232590957989897477251082) (lf 1117004865827602443) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732417495893935505438) (lf 1117004865827602486) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025212113) (lf 1130493676490096662) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522845) (lf 1044936278552674324) (lf 3522845) (lf 3522845))) (node (node (lf 10625756967207516225552) (lf 1008892084880850972) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907840311429) (lf 112163071557696) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 1103500666968145956) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440973) (lf 855785095276511268) (lf 3440973) (lf 3440973)))) (node (node (node (lf 188423) (lf 837755301926486044) (lf 1071971074080358474) (lf 188423)) (node (lf 24741897609229) (lf 9150503889449974857772) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 1008926169741606996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007219) (lf 1130514570432561222) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 112159514787894) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 126450682986548) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 136354877866086) (lf 66526963769417) (lf 66526963769417)) (node (lf 1810621) (lf 6125039685380314759180) (lf 1810621) (lf 1810621))) (node (node (lf 18143888236557) (lf 136347495612427) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 119853881704502) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 1130525562327777302) (lf 7181475939) (lf 7181475939)) (node (lf 3440941) (lf 936845489583030294) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 9150485866255372320796) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 126456722931776) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899593) (lf 1103500667102363686) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359067) (lf 1071957877524906022) (lf 3359067) (lf 3359067)))) (node (node (node (lf 24740957921293) (lf 10469212171) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577741) (lf 1008900881645305900) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 868436) (lf 13893198023) (lf 13893198023)) (node (lf 958517) (lf 138003206504536) (lf 958517) (lf 958517))) (node (node (lf 10182981046450943836164) (lf 1008908580441292858) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65425170161687) (lf 15033172020) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610245066907) (lf 1130500272888872972) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 936842190377009164) (lf 3449251) (lf 3449251))) (node (node (lf 8117288054694580748428) (lf 125353654567012) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933327044768) (lf 8043645209526441345082) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 125909316706469) (lf 1130522264061280282) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 936842191316533274) (lf 3522875) (lf 3522875))) (node (node (lf 55528894275619) (lf 1008892085552283676) (lf 55528894275619) (lf 55528894275619)) (node (lf 119311039013063) (lf 1026930672914841672) (lf 119311039013063) (lf 119311039013063)) (node (lf 109412288167125515646877738) (lf 1130534359763107882) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424613) (lf 972878686393663536) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1044942878038360132) (lf 1138821)) (node (lf 15436464295) (lf 900814488306368556) (lf 15436464295) (lf 15436464295)) (node (lf 99739700883462732043010058) (lf 13690896460) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 108864000188486) (lf 16040902862) (lf 16040902862))) (node (node (lf 385031) (lf 94567328989228) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 442420) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 16643981398) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 6124985642184786214924) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1777813) (lf 1008916277022687304) (lf 1777813) (lf 1777813)) (node (lf 12953559227) (lf 12885426230) (lf 12953559227) (lf 12953559227)) (node (lf 123160269373646) (lf 1130507970007253012) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277079) (lf 6125039689778361270292) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 774704904928591900) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 1008908578226700346) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288199) (lf 1130525562998865952) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293511) (lf 8560181050895361425440) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 1071984267011932264) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 105564659515436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551661581) (lf 125358016593996) (lf 59928551661581) (lf 59928551661581)) (node (lf 974899) (lf 138002669486142) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 125351036878859) (lf 3288473613) (lf 3288473613)) (node (lf 4362477613) (lf 13422362676) (lf 4362477613) (lf 4362477613)) (node (lf 52232641372183) (lf 9150621011627589025888) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056429) (lf 6051225687487578062860) (lf 2056429) (lf 2056429))) (node (node (lf 120407194837147) (lf 5772050443) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405471) (lf 125351037141046) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025113761) (lf 134702523662358) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 972891878654148628) (lf 3277089) (lf 3277089))) (node (node (lf 123705863954589) (lf 10469425180) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026932878448541828) (lf 1026926274868330560) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 860263) (lf 1130534359360454692) (lf 860263) (lf 860263)) (node (lf 3391829) (lf 8560172045895129923620) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1646737) (lf 918820095219302428) (lf 1071978771064406110) (lf 1646737)) (node (lf 11068262641749675245580) (lf 1035922479140995116) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898083468) (lf 1026943867054456916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 1103503967784779846) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 119856096297014) (lf 10403094675) (lf 10403094675)) (node (lf 3691405347) (lf 119852807929908) (lf 3691405347) (lf 3691405347)) (node (lf 136904298930377) (lf 138002266234954) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248821441) (lf 7305631306099873546252) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279038238836817932) (lf 119856096428122) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691323553) (lf 1035951066443415606) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 1130491477735243802) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 1044949472826425366) (lf 3391797) (lf 3391797))) (node (node (lf 11208532131) (lf 1026906483659014172) (lf 11208532131) (lf 11208532131)) (node (lf 126457663258823) (lf 8486421118188385828936) (lf 126457663258823) (lf 126457663258823)) (node (lf 136355080093896) (lf 1130531060959739942) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490139) (lf 8781650069469870669862) (lf 3490139) (lf 3490139)))) (node (node (node (lf 81000834017446539126980612) (lf 94561624227851) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 9150611975841031946284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714439) (lf 1117012562409111638) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 134705745363048) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 1116994971498381370) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 15435874356) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956933029675162) (lf 1130514566540247052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 114361558466572) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615890572) (lf 15301959780) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033730115) (lf 8486403096093294919738) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 1130534358689366042) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277119) (lf 999900282681540634) (lf 3277119) (lf 3277119))) (node (node (lf 29140078338053) (lf 9150611967044938924060) (lf 29140078338053) (lf 29140078338053)) (node (lf 15638012103) (lf 119860189937736) (lf 15638012103) (lf 15638012103)) (node (lf 7315742797) (lf 1130507971886301232) (lf 7315742797) (lf 7315742797)) (node (lf 3359079) (lf 7305766433879904206896) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1071965575314260038) (lf 1204363)) (node (lf 7046832167) (lf 11543167020) (lf 7046832167) (lf 7046832167)) (node (lf 113813212455107) (lf 1035940071327055948) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 13960151163) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 11543863340) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 981890277923356724) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1026940568922259546) (lf 14698569923) (lf 14698569923)) (node (lf 9445854497302812229816) (lf 7010429357724455305228) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139169) (lf 112159514869836) (lf 14564139169) (lf 14564139169)) (node (lf 12953559197) (lf 1008916274136809526) (lf 12953559197) (lf 12953559197)) (node (lf 123160269275294) (lf 1103500665894404116) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195163) (lf 7305631310497920057364) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 85767544537116) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 125356808634426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 1130496975964553252) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162443) (lf 7969741127546529169444) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1351813) (lf 3539325) (lf 936859786321412164) (lf 1351813)) (node (lf 6862972516324592599178) (lf 900814490588217388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 13691076684) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 1130534361105285182) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 136348770959412) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 1035940071326974004) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106603593) (lf 136354475212896) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105581) (lf 828747003226963980) (lf 2105581) (lf 2105581))) (node (node (lf 120409073868947) (lf 136347495596043) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 688182) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9445746397716005191888) (lf 1103490770423824406) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309863) (lf 8781650059574266019860) (lf 3309863) (lf 3309863))) (node (node (lf 12953329821) (lf 102265050841116) (lf 12953329821) (lf 12953329821)) (node (lf 47833655337027) (lf 981890278997311552) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121032805) (lf 101166210785318) (lf 8121032805) (lf 8121032805)) (node (lf 3539285) (lf 855785095410728998) (lf 3539285) (lf 3539285)))) (node (node (node (lf 221195) (lf 1008892084880637963) (lf 221195) (lf 221195)) (node (lf 11068532859376786243596) (lf 1008900880974135340) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731147) (lf 1035953265466703956) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 1130534361642156102) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 136347495350283) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703204) (lf 704564) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136354476007624) (lf 1130484879725854732) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195139) (lf 7010501415318493364236) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 14630469643) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171361) (lf 1035953265466703926) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731139264581) (lf 1130496975293464602) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522869) (lf 828750302701420570) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 1035913683047989276) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 109956934828104) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930565173323) (lf 1130507971483648042) (lf 59930565173323) (lf 59930565173323)) (node (lf 3318163) (lf 114361558712362) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112711552868493) (lf 837764098019508268) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 1116987273641803820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573325) (lf 123152416637014) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 1130525566756962392) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044239291965446) (lf 105558753935371) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104751532957909034) (lf 918836583665713206) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305051) (lf 1130534357749841932) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 7453376395475658784780) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 136348770959466) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 102260353433658) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1130496975696117792) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 1044949473094860826) (lf 3408193) (lf 3408193))) (node (node (lf 94569074278532) (lf 10469851164) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270277) (lf 8486529204579442917448) (lf 14564270277) (lf 14564270277)) (node (lf 892973) (lf 1103500667773452336) (lf 892973) (lf 892973)) (node (lf 3391851) (lf 1044949474571255856) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 891817192172601406) (lf 548871)) (node (lf 1368103) (lf 94563771777068) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 126457259802696) (lf 15638143177) (lf 15638143177)) (node (lf 15906676909) (lf 1044931878828441648) (lf 15906676909) (lf 15906676909))) (node (node (lf 6346382602072256233604) (lf 94567328809004) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 112155286749236) (lf 7449485359) (lf 7449485359)) (node (lf 123709085524113) (lf 1117018059967332438) (lf 123709085524113) (lf 123709085524113)) (node (lf 13872496543863466164312) (lf 1130534363252768862) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416376981) (lf 12885426183) (lf 12416376981) (lf 12416376981)) (node (lf 105015911211163) (lf 900825483422728246) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 1103473178103300116) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 5903633724897170210836) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 774704901304713244) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 1008908577555529786) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 1130511269347491872) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178821) (lf 828753601639006240) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 3473785) (lf 127557308973160) (lf 1597603)) (node (lf 162734700625956) (lf 7379562415175108132908) (lf 162734700625956) (lf 162734700625956)) (node (lf 927853687049044106) (lf 9150566957436944203852) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 202317522370608) (lf 134705074077790) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1695883) (lf 109960491499572) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 109956800512052) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486623764) (lf 14630600794) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007707) (lf 7969660049559096819724) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 112157300195335) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148527) (lf 1008918473160097846) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457315872) (lf 1130488178931875862) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391773) (lf 936845489448812564) (lf 3391773) (lf 3391773))) (node (node (lf 10625612834976808796176) (lf 900805692213346332) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907840344261) (lf 109964048269376) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 1130514568150859812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342667) (lf 7010555471708161441828) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 85765396856843) (lf 1071971073811923014) (lf 11074183301)) (node (lf 1417261) (lf 8412634126500250615852) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 7114244180) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056437) (lf 1103500669115629636) (lf 2056437) (lf 2056437))) (node (node (lf 11879587985) (lf 105557411676171) (lf 11879587985) (lf 11879587985)) (node (lf 105564995960976) (lf 119852807913524) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287332425) (lf 15301689444) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007229) (lf 8191048000041778364428) (lf 2007229) (lf 2007229))) (node (node (lf 8043618172539877081226) (lf 123151745466379) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 136347495612470) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746396616225063072) (lf 1103500666028621846) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3309867) (lf 828753600967917590) (lf 3309867) (lf 3309867))) (node (node (lf 15101075617) (lf 900805693153017884) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821732469624815622) (lf 8486529200181396406336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835916005) (lf 1130512369261789222) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227993) (lf 972878685722574886) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1400971) (lf 85771235967004) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 9150566939844758159404) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448519) (lf 1117019159478976596) (lf 14027448519) (lf 14027448519)) (node (lf 991349) (lf 1130534361910591562) (lf 991349) (lf 991349))) (node (node (lf 46732801187861) (lf 102260219002891) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307680279) (lf 1026943867054456884) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696389844703002698) (lf 1130493675819008012) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3285391) (lf 7010528436916257636364) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682637) (lf 15033171979) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602264933595545776) (lf 868406) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598678076771388835266596) (lf 1130512368456482842) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 6493992588950267789338) (lf 3440955) (lf 3440955))) (node (node (lf 8338730055520019054755) (lf 981870487788011548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614661) (lf 13422461000) (lf 114912455614661) (lf 114912455614661)) (node (lf 58830516477995) (lf 1130525563669954602) (lf 58830516477995) (lf 58830516477995)) (node (lf 3514795) (lf 882806693846089776) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3457393) (lf 1044939579503476798) (lf 548883)) (node (lf 11678310562) (lf 1116987273641361452) (lf 11678310562) (lf 11678310562)) (node (lf 58829979623499) (lf 1035940071327039564) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960551) (lf 138001461477438) (lf 7449960551) (lf 7449960551))) (node (node (lf 253969) (lf 1008900883859898412) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 123151745204276) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 15435874390) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956300009) (lf 5682263784414951669772) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1319061) (lf 109956800512007) (lf 1319061) (lf 1319061)) (node (lf 9224227824150619963546) (lf 1008911876090232886) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913153249393756454942) (lf 1130500273425743892) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162391) (lf 828747003763834900) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 8043555121041219354652) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021443) (lf 8265123232001670463546) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726957799) (lf 138002669240352) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211591) (lf 1044936279357980704) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 1071975470918910040) (lf 2483134469)) (node (lf 58827831877675) (lf 8486367059599694495788) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 8486529206778466173004) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 1130511271360757822) (lf 1007735) (lf 1007735))) (node (node (lf 927837191354318986) (lf 5771788299) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4362477613) (lf 1035937872303685684) (lf 4362477613) (lf 4362477613)) (node (lf 52232775721031) (lf 9150612004428334268512) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007725) (lf 5682272791614206427148) (lf 1007725) (lf 1007725))) (node (node (lf 85232590957989897410068490) (lf 1117004867103031372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893667069982) (lf 13690830902) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025179345) (lf 1130494776001740822) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 936853186030321684) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516209168) (lf 1026906483658768412) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1026932878649893058) (lf 1116998268757901376) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274597) (lf 972867687720615972) (lf 7047274597) (lf 7047274597)) (node (lf 3457357) (lf 114361558663204) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 900805692213133323) (lf 1044953874765250648) (lf 319495)) (node (lf 59926403964965) (lf 112161729380396) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707800064226900869260) (lf 119853881704532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056439) (lf 134704134668358) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 9328820278) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 7114227764) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210438565960) (lf 16643981418) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445858999802391134396) (lf 6272613637970259607564) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 15944730714125) (lf 136348770959446) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 1117012562409111606) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1103509462121775126) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 114361558548502) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 109961632350236) (lf 2885984291) (lf 2885984291)) (node (lf 113263121064130) (lf 1116998268758081600) (lf 113263121064130) (lf 113263121064130)) (node (lf 136355080093924) (lf 1130522264866586662) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391835) (lf 972891879862108198) (lf 3391835) (lf 3391835)))) (node (node (node (lf 42334217805837) (lf 10470121500) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 9150593961442522431532) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 16643981396) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 134705074274398) (lf 2040053) (lf 2040053))) (node (node (lf 10182981059645083369476) (lf 1026922976333217803) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11437512784544503578662) (lf 125351439925300) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 134702523580428) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 8191120057635816423436) (lf 3482023) (lf 3482023))) (node (node (lf 8117414157133615939732) (lf 1117018061242564708) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602263833815416992) (lf 8486367067296275890234) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130307766132933) (lf 999883787524096026) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162431) (lf 8781415875692177211418) (lf 3162431) (lf 3162431))) (node (node (lf 3557138469) (lf 9150593952646429409308) (lf 3557138469) (lf 3557138469)) (node (lf 128107132035271) (lf 109958277021768) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 134702523875376) (lf 1941613) (lf 1941613)) (node (lf 3457381) (lf 1044936280431722544) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 114362498351174) (lf 1204357)) (node (lf 126455515504802) (lf 918828887084285996) (lf 126455515504802) (lf 126455515504802)) (node (lf 99740291179273090748661770) (lf 981896874993303628) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902830) (lf 138002266783818) (lf 16040902830) (lf 16040902830))) (node (node (lf 647199) (lf 1116987273641295883) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 12482723892) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 8486511200076538052698) (lf 5839167571) (lf 5839167571)) (node (lf 136904835801273) (lf 6272559594774731063308) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139157) (lf 13422362635) (lf 14564139157) (lf 14564139157)) (node (lf 12685107373) (lf 109956800512054) (lf 12685107373) (lf 12685107373)) (node (lf 1008928926708908190) (lf 1103490770289606676) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293463) (lf 6272613642368306118676) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 9150359765465805717532) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 9150593969139103825978) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288167) (lf 1103509462792863776) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342663) (lf 1071971071261786144) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 972891881472720958) (lf 4630814725)) (node (lf 102816082665643) (lf 900814489111822380) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495254455082893380) (lf 1035940071595622476) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1007715) (lf 1130522266477199422) (lf 1007715) (lf 1007715))) (node (node (lf 3288604689) (lf 125353654517812) (lf 3288604689) (lf 3288604689)) (node (lf 4362477585) (lf 112155823800372) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038939215151174) (lf 126458870415456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056413) (lf 6125012663782550487052) (lf 2056413) (lf 2056413))) (node (node (lf 102814874558611) (lf 9328836692) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299262110) (lf 126450682986550) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490593) (lf 138001058545686) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211559) (lf 999913476418420756) (lf 3211559) (lf 3211559))) (node (node (lf 12953329823) (lf 7527109337371195686940) (lf 12953329823) (lf 12953329823)) (node (lf 1026932878649892996) (lf 1035933474257289280) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8121032805) (lf 1130496976098770982) (lf 8121032805) (lf 8121032805)) (node (lf 3424597) (lf 8191327236412815376420) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13422952580) (lf 85771235786780) (lf 1071984268622545000) (lf 13422952580)) (node (lf 11068532859376786292772) (lf 94565114216492) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 123152416637012) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 1130525565549002822) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 123154631229494) (lf 12013707411) (lf 12013707411)) (node (lf 3691405331) (lf 123151745466420) (lf 3691405331) (lf 3691405331)) (node (lf 15101272265) (lf 134705744666728) (lf 15101272265) (lf 15101272265)) (node (lf 141303889002688) (lf 7453205258689818394636) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 88521223397525) (lf 1117012562409111563) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744817) (lf 123152416636982) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 1130493676758532122) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 1071971070590697494) (lf 3424565) (lf 3424565))) (node (node (lf 11476967587) (lf 1116978477548601372) (lf 11476967587) (lf 11476967587)) (node (lf 126457663250626) (lf 918844282260521032) (lf 126457663250626) (lf 126457663250626)) (node (lf 136355080077512) (lf 1130534359494672422) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539291) (lf 828759099868315690) (lf 3539291) (lf 3539291)))) (node (node (node (lf 81000834017453136196747268) (lf 94567328563244) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707655931444491223180) (lf 125355869110316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 14630469718) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 127557308473448) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 12482723851) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 136347495776308) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 138002669076492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 1044936278015803404) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 1117019160754192486) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 109963645616186) (lf 5033746499) (lf 5033746499)) (node (lf 9003056068993060733092) (lf 1103472079396962336) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309887) (lf 1044936278955327514) (lf 3309887) (lf 3309887))) (node (node (lf 55528894341157) (lf 125354795368476) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013061) (lf 1008916274808094792) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315742765) (lf 1130514568956166192) (lf 7315742765) (lf 7315742765)) (node (lf 3408231) (lf 7969849220534656024624) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335435) (lf 3375481) (lf 114362766786634) (lf 1335435)) (node (lf 7046832165) (lf 7084387488397454164012) (lf 7046832165) (lf 7046832165)) (node (lf 120410416455883) (lf 112157300277324) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 16846028984) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 9328574516) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 1026926274868150324) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 125358956118106) (lf 14698569875) (lf 14698569875)) (node (lf 9187586568371679461560) (lf 7231790286609372577804) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1777849) (lf 981896878281670732) (lf 1777849) (lf 1777849)) (node (lf 12684992669) (lf 1035937872303685686) (lf 12684992669) (lf 12684992669)) (node (lf 122610177917086) (lf 1130525562193559572) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244315) (lf 7453205263087864905748) (lf 3244315) (lf 3244315))) (node (node (lf 14966841503) (lf 1026906483658752028) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115941660810297348) (lf 1035930175990972474) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 1130500274499485732) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195211) (lf 6494019616045590200356) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1613957) (lf 3383707) (lf 999913479639646276) (lf 1613957)) (node (lf 783720904639398026) (lf 109962706092076) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 136353133035596) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 1103490773510832196) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 425991) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 112157300195380) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 1035953265735155812) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105565) (lf 7010456379322219577356) (lf 2105565) (lf 2105565))) (node (node (lf 6862900449933387776138) (lf 136348770959444) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105565935485086) (lf 119852807929910) (lf 105565935485086) (lf 105565935485086)) (node (lf 8302034753247350751392) (lf 1130512368188047382) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3408169) (lf 5903651740395191353366) (lf 3408169) (lf 3408169))) (node (node (lf 15100813469) (lf 8043645193033766928412) (lf 15100813469) (lf 15100813469)) (node (lf 47834058006599) (lf 119859653066816) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121032777) (lf 134702523793446) (lf 8121032777) (lf 8121032777)) (node (lf 3359063) (lf 882806693175001126) (lf 3359063) (lf 3359063)))) (node (node (node (lf 352267) (lf 1008892087766876188) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1026915279752052780) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 125351439925332) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 138002669584458) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 136348770959414) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703188) (lf 1035947767908483124) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1794139) (lf 1130485979237498892) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 6272640659568023879692) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186381) (lf 14630871130) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288670369) (lf 125351439925302) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930162520133) (lf 1130500273828397082) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359031) (lf 7010483408616565243930) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 85769021210652) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 1008916274136907848) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930565173291) (lf 1130512369530224682) (lf 59930565173291) (lf 59930565173291)) (node (lf 3375457) (lf 1044949474168602666) (lf 3375457) (lf 3375457)))) (node (node (node (lf 95118293049477) (lf 864785690750451723) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 11543593004) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 1117015860944044118) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986667575) (lf 1103509466550960216) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 105558888153099) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104751532957909018) (lf 981886979388424246) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853197) (lf 1130485979774369812) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 7969885229540465754124) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 868363) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 1008908577555513402) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616163) (lf 1130500274231050272) (lf 61029942616163) (lf 61029942616163)) (node (lf 3440961) (lf 1071971070859132954) (lf 3440961) (lf 3440961))) (node (node (lf 125355869642914) (lf 136349911810076) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638012101) (lf 9150611991234194735176) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 972874284790382640) (lf 7315693645) (lf 7315693645)) (node (lf 3441003) (lf 1071971072335527984) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 155659) (lf 3309935) (lf 114361961480254) (lf 155659)) (node (lf 3691307043) (lf 981879282806980652) (lf 3691307043) (lf 3691307043)) (node (lf 8560262142083443769540) (lf 13422641224) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906480301) (lf 1130531061630828592) (lf 15906480301) (lf 15906480301))) (node (node (lf 7526974222789667537028) (lf 94567328825388) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 5637586996) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322191048) (lf 15301640278) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1693419988264583272) (lf 1103512766159634536) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1319063) (lf 12885426187) (lf 1319063) (lf 1319063)) (node (lf 102816351084699) (lf 918839882200645686) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 1130494775867523092) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 936831195797438484) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 774704901438930972) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 102261695627322) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 1130512368859136032) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 828755800662294560) (lf 3195205) (lf 3195205)))) (node (node (node (lf 873787397950750852) (lf 3506553) (lf 130855843856494) (lf 873787397950750852)) (node (lf 1400875) (lf 864785692227010604) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 119860458373196) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 202317388120112) (lf 138003608961118) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 1433759) (lf 112159514787892) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 109956934729780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974708232082422267924) (lf 136354072559706) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007675) (lf 8191020978444014092300) (lf 1007675) (lf 1007675))) (node (node (lf 85231410240267290920763402) (lf 112157300195339) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148511) (lf 1035940071326974006) (lf 34638576148511) (lf 34638576148511)) (node (lf 193520556818464) (lf 1130491477466808342) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440925) (lf 114361558532116) (lf 3440925) (lf 3440925))) (node (node (lf 10625756950164884652048) (lf 918820090991263772) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 112713432342661) (lf 8265060184905422045248) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 134704134389796) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 7969786163542802956324) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221666949) (lf 85771235524636) (lf 8560262136579375169606) (lf 13221666949)) (node (lf 26941055131685) (lf 8486421102795223040044) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 136347495612500) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 1130525565414785092) (lf 2007267) (lf 2007267))) (node (node (lf 14027071633) (lf 112155286749191) (lf 14027071633) (lf 14027071633)) (node (lf 105564995944592) (lf 123151745450036) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769429) (lf 136354743648356) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 8559982881516640485388) (lf 1941725) (lf 1941725))) (node (node (lf 1286173) (lf 123154631229526) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 704566) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 1130522263792844822) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 828755799991205910) (lf 3326251) (lf 3326251))) (node (node (lf 8265006124671624773776) (lf 8486403079600620503068) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768226848774) (lf 125357211287616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659657) (lf 1130514568285077542) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277145) (lf 999900283486847014) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1663115) (lf 1116978477548142603) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 119858310889516) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 15435874388) (lf 14966989007) (lf 14966989007)) (node (lf 958565) (lf 134704671621208) (lf 958565) (lf 958565))) (node (node (lf 46732801122309) (lf 102260353220619) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307581975) (lf 123152416636980) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002650) (lf 1130494775330652172) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3318163) (lf 7231889365801174908940) (lf 3318163) (lf 3318163))) (node (node (lf 103914386137229) (lf 15033524320) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 16643981366) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 107598678076773038304034852) (lf 1130514567479771162) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473723) (lf 828753601236353050) (lf 3473723) (lf 3473723))) (node (node (lf 1351717) (lf 119857237147676) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 981894675970048072) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288176133265261609034) (lf 1103509463463952426) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539297) (lf 891813893100847152) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 114362364133444) (lf 548899)) (node (lf 126455515504802) (lf 11543150636) (lf 126455515504802) (lf 126455515504802)) (node (lf 58829979639883) (lf 112157300260940) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833839) (lf 134703329247300) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385041) (lf 1026915279751708683) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 125351036895284) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322158224) (lf 136347495776342) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956185305) (lf 5903624713299868942348) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416458901) (lf 109960491614280) (lf 12416458901) (lf 12416458901)) (node (lf 9224218816401005428890) (lf 1026926274868150326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025195727) (lf 134702523645972) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211543) (lf 7010456383720266088468) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 8264916049926136627228) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 981886980462428218) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777095) (lf 1103500666699710496) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 936856485370560544) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 1044957171689521246) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 864785693569187884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 1026932872340865100) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 1130512370872401982) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 119856096297012) (lf 1187857) (lf 1187857)) (node (lf 401453) (lf 109958276907060) (lf 401453) (lf 401453)) (node (lf 52232775720983) (lf 125359358771296) (lf 52232775720983) (lf 52232775720983)) (node (lf 208915397509228) (lf 5903633720499123699724) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 87421711769747) (lf 13690830859) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732412989545260630046) (lf 5772050486) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025179297) (lf 1130496975025029142) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211553) (lf 8560172037099036901396) (lf 3211553) (lf 3211553))) (node (node (lf 10805829789) (lf 1035913683047727132) (lf 10805829789) (lf 10805829789)) (node (lf 918844288368394372) (lf 12885590080) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032807) (lf 1130525563267301412) (lf 8121032807) (lf 8121032807)) (node (lf 3490125) (lf 972878685588357156) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 900805696709787676) (lf 1071975472529522776) (lf 581639)) (node (lf 26941055082509) (lf 94563772039212) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 1117012562409111636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023651) (lf 138002669551686) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 5771804683) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 136347495596084) (lf 3557187619) (lf 3557187619)) (node (lf 12691900403601495457864) (lf 137999850315814) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 17249018081) (lf 828750301761896460) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888187405) (lf 704523) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389089) (lf 14630469686) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181459523) (lf 1130531059885998102) (lf 7181459523) (lf 7181459523)) (node (lf 3522861) (lf 1044936278686892054) (lf 3522861) (lf 3522861))) (node (node (lf 3422855203) (lf 918820093004709916) (lf 3422855203) (lf 3422855203)) (node (lf 1035941177416278210) (lf 12885770304) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 128108541542600) (lf 1130525563401519142) (lf 128108541542600) (lf 128108541542600)) (node (lf 3440987) (lf 8191327237512327004198) (lf 3440987) (lf 3440987)))) (node (node (node (lf 80999653353768227677749252) (lf 94561490010123) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 123156845821996) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 1008926169741606998) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 138003609157726) (lf 2007269) (lf 2007269))) (node (node (lf 10537312403) (lf 1026922978950807610) (lf 10537312403) (lf 10537312403)) (node (lf 11437512780695877238806) (lf 1117018059967332404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410684874907) (lf 138001058463756) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 7010555458514021908492) (lf 3383707) (lf 3383707))) (node (node (lf 8117414157133615939724) (lf 15301640199) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 864793390150582330) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 1130525562596212762) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211583) (lf 936845489851465754) (lf 3211583) (lf 3211583))) (node (node (lf 6778363941) (lf 123155772080156) (lf 6778363941) (lf 6778363941)) (node (lf 14027399367) (lf 1117002666804428872) (lf 14027399367) (lf 14027399367)) (node (lf 893035) (lf 101166881923120) (lf 893035) (lf 893035)) (node (lf 3506533) (lf 1071957878195994672) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 972886383511928902) (lf 1335429)) (node (lf 3288653861) (lf 1035922479140749356) (lf 3288653861) (lf 3288653861)) (node (lf 99740291233317385855918090) (lf 1008918473160179788) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 13960151157) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81605370723245044590002182) (lf 1116987274916986924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 918839882200645684) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1008926170412744794) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360920) (lf 6493920523659648335884) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1515681) (lf 112159514853452) (lf 1515681) (lf 1515681)) (node (lf 12685107357) (lf 109956934729782) (lf 12685107357) (lf 12685107357)) (node (lf 123160269373598) (lf 1130514567077117972) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326231) (lf 828750302298767380) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 94568469331996) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021381) (lf 1026922976736215098) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608413863) (lf 1130534359092019232) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408201) (lf 6272640672762163413028) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1155205) (lf 3473789) (lf 1044949475510779966) (lf 1155205)) (node (lf 102815948431523) (lf 900814489246040108) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495254455082893324) (lf 126457528238156) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1007699) (lf 1130525565012131902) (lf 1007699) (lf 1007699))) (node (node (lf 1187981) (lf 9329000500) (lf 1187981) (lf 1187981)) (node (lf 532529) (lf 112155958018100) (lf 532529) (lf 532529)) (node (lf 1777753) (lf 1117015860944126048) (lf 1777753) (lf 1777753)) (node (lf 2056381) (lf 6272586616372495335436) (lf 2056381) (lf 2056381))) (node (node (lf 120407060603027) (lf 123154631229524) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935583406) (lf 7114227766) (lf 105565935583406) (lf 105565935583406)) (node (lf 123709890961617) (lf 1130507970141470742) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227943) (lf 1044949472692207636) (lf 3227943) (lf 3227943))) (node (node (lf 15100813471) (lf 8043618171436002656284) (lf 15100813471) (lf 15100813471)) (node (lf 1630279) (lf 1116998268757917760) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 792724802137096230) (lf 7047258185) (lf 7047258185)) (node (lf 3473749) (lf 828755801064947750) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1138699) (lf 85767678558219) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292748) (lf 1116987273641623596) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5302214727) (lf 1117015860944044116) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 1103509465343000646) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 125353654517814) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 125351037157428) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 138004682154094) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 7969714092754625363980) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 1117012563684425818) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744801) (lf 1117015860944044086) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 1130494776270176282) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 6125039693076896153626) (lf 3473717) (lf 3473717))) (node (node (lf 12013838499) (lf 10469670940) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 9150503904843137646664) (lf 1646665) (lf 1646665)) (node (lf 61030211084363) (lf 1130500274902138922) (lf 61030211084363) (lf 61030211084363)) (node (lf 3211615) (lf 7010555475006696325162) (lf 3211615) (lf 3211615)))) (node (node (node (lf 95118293082253) (lf 837764092583575559) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 1035922479409578028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297862) (lf 1026943867054456918) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147447) (lf 138004682899566) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856606773254) (lf 12483387450) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576115739) (lf 868404) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224362949183415074970) (lf 1103500665357533196) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260685) (lf 936856484028383244) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 15435874315) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 8043699252721969889338) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 1130493677161185312) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 7969885237237047148570) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565667) (lf 1035913683316555804) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399365) (lf 9150593976835685220424) (lf 14027399365) (lf 14027399365)) (node (lf 893029) (lf 114361021456432) (lf 893029) (lf 893029)) (node (lf 3457383) (lf 936857585955946544) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597579) (lf 3408249) (lf 1044946176573243466) (lf 1597579)) (node (lf 1333122667527847972) (lf 8043618180232095678508) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 120410282221763) (lf 13690912844) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449944113) (lf 134704671424600) (lf 7449944113) (lf 7449944113))) (node (node (lf 1695889) (lf 102263909990452) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 1035933474257109044) (lf 16040452267) (lf 16040452267)) (node (lf 119860928987282) (lf 1035947768177016922) (lf 119860928987282) (lf 119860928987282)) (node (lf 9445854496202495295672) (lf 7305577262904345001996) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 972878685320429716) (lf 1008918473160097803) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1564735) (lf 109958276907062) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1103509461987557396) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 936836693355659284) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843104918) (lf 10469408796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115943859833552900) (lf 126456320278586) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8781695141208057757862) (lf 134702523777060) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244363) (lf 828755800930730020) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 85771235328007) (lf 8560262135479863541828) (lf 10000375941)) (node (lf 837765199746654346) (lf 918828887621337132) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 112713566560397) (lf 123151745466452) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 1130514570298343492) (lf 679987) (lf 679987))) (node (node (lf 1319057) (lf 425995) (lf 1319057) (lf 1319057)) (node (lf 105564995961004) (lf 1117004865827602484) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287348809) (lf 9150621013826612281444) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105533) (lf 7305604284502109274124) (lf 2105533) (lf 2105533))) (node (node (lf 8043492070650799079562) (lf 688139) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015844126878) (lf 123151745466422) (lf 105015844126878) (lf 105015844126878)) (node (lf 9445746397716005191840) (lf 1130514567211335702) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457321) (lf 8191048005539336503318) (lf 3457321) (lf 3457321))) (node (node (lf 106113677893777) (lf 8486367050803601473564) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 1008911876761583680) (lf 56630687899719) (lf 56630687899719)) (node (lf 991337) (lf 101166210834470) (lf 991337) (lf 991337)) (node (lf 3408215) (lf 891813892429758502) (lf 3408215) (lf 3408215)))) (node (node (node (lf 614411) (lf 1026906483658555403) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1116987273641639980) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1117018059967332436) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 1130522267282505802) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 1138742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716796102272647188) (lf 119853881704500) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909905947) (lf 1130488178260787212) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 828753600296828940) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 1035951068926492768) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695665) (lf 15301640246) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731139018789) (lf 138001058578458) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408183) (lf 7305631313796454940698) (lf 3408183) (lf 3408183))) (node (node (lf 15235080355) (lf 1116978477548617756) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 1026930672914825288) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076801099) (lf 1130514568553513002) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408225) (lf 1071971071932874794) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112710479093893) (lf 900814492802809900) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 136350985551916) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 15033172054) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130791) (lf 1103512765085892696) (lf 16712130791) (lf 16712130791))) (node (node (lf 10604437650) (lf 1026926274868150283) (lf 10604437650) (lf 10604437650)) (node (lf 11585104749883086422042) (lf 1035930175722176566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853149) (lf 1130488178797658132) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 8191264172823892541452) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 1138794) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 102261695610938) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 134702523744288) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506497) (lf 8781650062872800903194) (lf 3506497) (lf 3506497))) (node (node (lf 1026915284114751620) (lf 94561624293420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668971721) (lf 125357748158536) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693613) (lf 1130522265537675312) (lf 7315693613) (lf 7315693613)) (node (lf 3457387) (lf 8191327243009885143088) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p32370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa4054819d033210ac6988d2b1a4a34fc6a582470bc6138453146e19a5e35ec6eb8d5b1bca377c05a828500b60344002c46109c2001236cc6ab21e10d4e35b86b30d561bbc1a980610db2348c15086e104e643c60ed82429a471b646d9835321e2375410c8e89006e01542018e768dc31aac88183368db30d4c377826104ce37ac704805d04fe1b640ba819d033206540c78e851aa235cc6cb8e81009602d404b80b51c56348c37046d98db2051c8888d731c56348e08b81111b2e052469150fd82fe03da87cc15722211b6636c90fe8f43171c10046d9a2160a846ea804d01560d4c37782671c1202d487e82611bd609fc02e86ab0d520cdc1a081a50e5a1b6437c80971d0243e21a9c353014244821a9ccfb0dde44641a98d9701620a5c02c911d1bd61e84890819d033206547428d511ae6052c0258e8121fa1b8404b8287041a3752890c6ef22320a5c35591208f431bbc88c82970d561e84890d10306751e8667d86ef22320d4c6cb8021220e35cc0a5911d1bd61adc359827903a63754143804d004a02c487e80590d5202a40ce819908563a146a88e651d02034427087a0a23f20b438d511d99f61bbc88c83531b2e02c487e829700b2091435586a904ba090c6d98021004a00b48838d73029601bc37886d90e32447419d80a9033a06642158e851aa2399406884e102514476377910322331adc35986ab04ee09ec032829d2231446e13d911983aa090a3c5c82b0f151e8609480970e361b9641686fa800b04a438d871f0dba1b9437d87a1012e00142094353831e1aac14b835306751bbe3778e2aa22f1c7c40287a0a22b1cb40d346e181a2012c3705113816a43d60d2809721ea1cb2888c6ab0d52443e0318140a20b0cfc14b836c8ddf1aac88291090dde38241a6833b01360af2884c6ab031e0d3c19d46efa20237ac37782471b6609248848cfaa21b034404b86e18df21bec37e86d90dba1b84396871b0e22069c094850901f1442e355833ea213010403086b70d6a02dc0fd8085004204440b69107832a4342882c6ef220237ac35b86b50d56027405180a7052e382412382491b6633ec0208085066e0d3c0fd8111004243440b647398e26201439c498f8e5e1c1e41687068ddf263c355833f0dde0a8414b8dd51c12085c0fe8db2a2070d3471551018d560194880473b887a109a373c6e70e751fee41987faa1ef1aac35490f6a2030a7411f50ff9b2e43fc71541fd83fa005c10150ff8d560d3c19b50fd82ea1aac354817702f235cc6a890fb80c643da87cc51d1d0943de06c8144a1eb20ac37c50f3807e0212740c6a908ba116444bce5b21723992377d0f11d020a8414b8dd51c12086c7448e2b21ce015408e81090dde225a740c6ab067e263e0ce8195031e38ac6cb8d731d0a1adc35a86b1023a0444740853f1a4605b42908149131d43c635590ef813643b604e833ea1d70a84874c1d30419203631186ed8dda2032873c6b30caa191401d803d0aed43961bb83d0a1c7006401281faa1c300f48454897912e172c53f482f905e1aba44bc6b30d621aa432a864d0c8a15c434b83a5074229ec5328897149610a42068e64a1a31aac3548cd780c605123afc4710a391bbe6a88e8119ae169c53e875f147a171c53c854d0ce61a1c40e86ef0fe616242588a608ebf3a042618a60867311c429d43378672029c19b46e985fa1d843b186ef0dd21d4440e875f05b61a1c10c82ec83bf43443b041dd83ba077c33050c58636141486250df80f2114a86ec81f0ea720cc3a946eb90421bac3be8344a1b719e41df84b4a1b302ac28d50d38d5e149c8698830a1af429401350d58ef21d7641e875ca1a720cc3ef50d1907a1d42853c2dd0eab1abc85387548d1319943444817902e1902867c7270f6b208c3da47b18f621f2e41e87caa19b070c2a247bd907a1ef2865c6ab06160c3416b823ca193208c3aa50c78a0a01e40e0816ea18b06fc03c816ea1870c6c36650c1853608f23f0c5230923208441187e0890f121c04f8490a17f19a425d8495094542f60eb81d5216d42ee18590b700ca075414e823ca173019c235837f08551a7e367869e861f1aac18a830ea16f1aac187476d90561db285ac3190d9942ce3c890b1900a1c4a857c19b01fd42b60528026a15717dc333856721531abc3f590a7904620d2852c1d703b21982851c46b0799428634b867f07a9427e23a80aca13b035c24f509b8a02113a84cc6d10d3d425e33f869ca12b100c02a50938cda1a7a848c533211f119c247508d8d562e82842c0c100a9186e1fe80548a630a6430d452b8a6214ac366451780ce0de484245138a2e02a4289508188ca4202845c0c307ee0152844c1910a66119c28c508788ca0fbc1e750858876118c211508388ca0fbc1e6508187de123a83fc6af068a20c4419877aa0fb141418e86cca0f7141436650798d4a10342f984e520ef1abc3e59075907a20ba11dc1db047541ce33286870ac641c640f87e990661fa2837c25520db1abc3a6880f106d41ae30385010d9941a6352840d09d1419e23e84850159419633285c309961a2a831c6650cee1a22830c6650d1218cc16d505f8bf641761598626a0b71a9c168832105f508560ed829b0429416635285090932139258dc5f908692c5e58d8b1709962cfa58dc4c109862c6a82bc2b30bf60952342c6650d09) (ReplayFast.packedGroup 6 0x4bc0b689fb230e33fa097c6e9211a45f46868b65131a018c35886b722da45bc18f81a106d21aa4192897d0e7e463c05380a9032e352c0978d2d04261b646af820d0af634bc695802503922bdc0f6842b046234fc3a084590c3220b44018d50825f263439f918f0136029c03186b10d6e45b48b7831f03420da435a86a90d560824664812f028605cc67e803722fd33f635886b722da45bc18f81a106d2337613382c0825f026c4c68cfd00c60054097917f13f6053c66e82670109463e4c6873f00c61ac435b916d22de0c7c0d083690d6a1aa4355814121a205cc010801501764634696820919921de48bfcd2b15ee07c410c8cc51a9e171c02a473f8d621adc8b6916f063e06841b4836705ce0bac39f90d1004245fc8c6c295041945fe0d086b70d6a018c35486ab028205cc32286550d421acc66782f115ee1de46668d9903da07c453e8cc5010615cc61d85a70bf235de3438d078d5e207c41988308e7f0b9c03181a10d6e1ad435486ab014e1cfc0b989fb028600841068d07029e339a39fc1970152026c05382e7131a018c35486ab0e7e27ec0a18021041a461c683473f85ce1adc8b6916f0d620c7c0d083670e7e04748bf473f85ce0b4435886b722da45bc18f81a106d20aa41b386450caa1acc1098d5f15ee19ac6bb8a7d03da0b6c3ab82f1199a203c39f821f0b4e16ec2b98cc49aef19ac6af82e705a20aa40418d77198a07c42dc82db043e462e3ab9189901e1cfa6bbc6450caa1acc2b985c70b2e122c6488e6f0966393a686d17d0dd242348b6916f063e1adc35a86a90d621aac5b28325194a25fc4be8d0d06d2354c4c68d2705ce35e414a82130db2357c106857b1af635dc010802503922bdc0f68143028a29f411881730152020c3a0842b0c3230ec4168d891b2e102c401c8030c2134368be86e922da45bc35b86b3231233fc4c6818b21a243e467e802119b60b9c6888d0706ba083414d8d0d1a1209dc1248a7ca3131ba48b6916f037627ec8c3caf7230b03946355183802a00dc8c0c173028545fe35886b50a7e34b46bc8dcf1b9a12bc2908c7aa2fb1ba418f916d22de45ee35b86b1021a04441b341058d6e1ac4082810106cd37c614c915e9abf0a54874449189221492374d08d0dd22d923bcc0630d521aac0a281410d6e1ad4010801501a61de40fd47cd8a4212bc283853f18f51de613381728ec320cc3e646e985a21a843b08ccd0cca19dc3748af68ec30b4457b866b0ef22f3c35086ab05fa1d8441e875105e238346af8195067e0a8414b8af71b8237c410b82da8ef31a848bd82d10ef145ee3508a91059a1de617e8761107a1de48bcc2b7068920864118820a2ef1c0404b51759ac2263469b47b390661eca8b9c66b059a0b728b8c2431bb545b61a0916d211945be3558b6f22db2d941908bcea2d70b3416d51699c62116c71d516780c61aac120823f0042029c868516581a605128b1c18b21f126360c9898ca2c3018c35486ab01a6056c0a14d238172348a8afc4690c3145766ad85e31acd456e24b9074a2b311d430c515788d202b28aac195067d454e05b9124a2a30a9430c514fa29e454466d814919bd45460a7814b19fd453e6808d53029a33820efc66b03bd453635582f1066d452e0548618a29336240bc8d3e83bf0b340ef513f81ee03440668cfe99cb44fc6728ce8a28f02a4055833ea28b067428e51438d52377c85c8ddca28307442c3820a8e6f206c39b513f849e09246cd513d842e35da89dc0b5022e35e289cc04b012e442c07e41df85b6077c17e5137907a1d8272cc5810b0e396289ac66b05b643743434ce5848e3392725cdc70b0e392a379c82d0de541d632086af20ea204a899ce4f225639ba898c041010944be4168740a25b070c1b6512b88e23672894c1770296025c03891278df220ac378512580c200dc04251238d6e1ad40839121820605b288ec6b70d6a00dc01c81708e77118c39d511988b6117c72551098dfa025a880c81b0f1d43de026804f1b891cee03086a90e7543c61ba84b307913676354851c931b018c87b46dda1723952002c353000a1b7487846ef80764252370c06708c602b236ed11922020a8435b86b50d561aa4884833f041a02840548175033a065401281c903a605bc21586ef0dba35f46ae8ceb1b3a375c7008df502961384125898c8dbb012c879911d0dc21b74123824919c91b861428d8919e6359c73080b502961184370511d8d6e1ad40b786a919d2366c6ad8d7b1bbe3794127814b09c22632377c199014244043778d2e800b0a848748004a1e31adc35886ab21e2063c1b68336a22f442c04b5103a206025a886c81b0e21442e388881b0df9440e37f90b101ed43fe1f7859aa1e7016c02e8d5a9a4701840b090f28e1b20ac38646e180964432002c005082f0a8410640058d6e1acc15080610db209cc1a986b50d52005c0108025220e43c404d80a902ea06740c78089010a10ac0b6842d028e00140cc86e0800b008488381c90d6e1acc15086d904e601741458d230096001487f8d5d1c0237d4068846109c2178c20b911702511c7e402871ea1ff091c36e81111c291b76145805d0d52116c2f18a6304621d0436e86fb012e02d46a984e11b2500166ce8d551aee36bc6d280d1016a0012878c2a12215348e35b86b305421b6413986ab067e1bbe0109107004a)) (q (ReplayFast.packedGroup 6 0x38c46c191f309be178c71983ef22460fac4f2814b19e10b8e89583b722ba43cc92391fb1b8e362436e804d1d02342472e82e307de025c1f580b119e5491e89583b7112e342291ec1070c9a19542d286b70d6a1aac9238e311b8638bc26f923d0b0e178c5ce8123224227da923c2f9240e1aa428e823385f21aac11982e91d0944ce899923382123852899c64d0fb21954082920d2256169423385070d5644cc6e18e2f09be161c2f18c9f173a048c89189f6a2670be49059132a41b48341db84651cba48cc71b91fb1d0948ce270924aa41b483471882f9240d48369198e371d0a0be42f1920ca46713846848c9f0bc6137a873c4030b9e439c02a47d9820e49ac8d442e985f213849204105820e377c9378deb08b636d402680c11ab6495487986b70d6a1aa432a864d1af6491c0828097016233a46f08061006e0fac20183ef0b3a39641748de50a3211fc890808687d700dc84241058d52147437f88050fb21bec416871b1bd6116c0608db51bca13840828129246600341f552478caa19346f0924708ce119492d8de50b4a0ba2937cdf11bc1495692a8289050e370a92ad2551bb549ae935926ea4e73854938c4e11c4d49be04f8299058949b6117800b03a204b46e384e11b9d49ae35886b702120d9a385c8050e1549a614b833ea4cf0d0c0d2525fa4be35428efcdf51bae178c70451c3a386477c6eb52658bc63782931c05d227149866b484651ac949663268655076e169492d9258a4bf178c697525da4ae34fa92dcdeb0b0e36d292ccdb51a5e495e1738b62a4ab0a346da5253828a35be010918c831306140c48d4b131a35ba64fcdc309be1aa432a864d0b4a38bc2c38c9ea3a3447c3c651cfa3a2473a928c343239d1b7635486dca49f10b4245524d8f2a0f02925d2471a12492671984651c5d491e6f084651bb9491623a84691cdd10661ba8418a4871aa463a52418d521aac5c8523f8302060c71b523d89be370c919c6a90caa19341db9232a477032491a52398f1a48de416879ca46b019414980ac884f019c2134ce79b6a38ec67352338b4a161c650523199e238ec6ed510b812e442c07c522f8d5238cc8448d82a45b1aa4215c067085548ae2f18b00a4530a54056520b9cba39dc2f183b70caa1934355920b1b9116661518598a44b489428e5227852a1862912c47108ea396a911c09f01560b02910c475243f0a8c30c521d88ea46a290dc0ab0a394866233851ca42f119c2968518a42b0a0c1468db8a4271aa4908c4750a39483e2bf8b9ca41b373c74286550c9a1aac72a920b8b4a46ae2c38b9c9c770a4c8d54cd38cfa41d22ecc57b0421137e1a98e3a85c713846e386ab05f22e842f085d919a6137c0c186a10dfe20143b982e3065d482604f82c4a40f399432a864d0d5616947258b9ea40b09248f052038d56019414f8243004a1aa4237842aa40311a48ffc29f0c3147be74284b31aa1450e3548e371a6e38ec7198cf109661cec8f78c709bc737946748de109c21cec6ef450d9a7a377471780d105f204b21f5c6ff100a1f6437d882d0f3a37748a18d7b1bca104c216850d0a3e14846f08de307d61222684c6a90d560be45c841058d5235ec6848de50a1a068c0828bbca3fb1c0c04b51fb85f247e63558232a3ef352c2708d3e912f3a142708896a3eb354422d8d3ea3db206c36f51bfa37e47b244bc6a9112d47ce3548e2f1c6e42e42708e30a3e3450c2708de4a3df178c71851ed9bb60a2c71d4d099af6052468451eb8136029c160515d825e45746b944198bc610628f4c3210349479e35484e113cd46fe14491be8823475471b818f1b2508ce2f18ba0801f0a2417c800d001e04b4208823285d70be45b842e585d60b9483a5119a232396c22b8e64a3cb38dc0cd8d36a3c71be404b51e186860be450e51dfa3860a0c6ed51dd8d52116422e8e31217238ba8edd1db051e0a446e151db9baa0a3471d46dd8dba39828ecc4e117790ba63548ddf09c23282171c2e905c641d28ebc2f9160547560c8819d1b05205641988150c81474e6b781911aa5474635486ab237a0c845c851cf8d522ef28e6c377075d472e17c8328a39302a48e3c0a70c3145c605380a10d5607240e89170a38b017402c805f19d2377c39d8de0a3870a2413f8df2a38302a4053845708b6395474285998b3218728dfc2911bd53a062308e80a37b1aa45a751bb88b2025a8dccdf305ce34c28dbd10d0e3946d68b68b6e8dcb004404b86e50db51c06380822f23671f6c3a251b1a36235ca8d0c1d5234146c617c8dea8f13206c3c451af83aa09da3cac7770f2946b61a682c4a3570184355825f047d46a614c8618a24f449c04b51a783aa07ea8d2c6fb012d44fe35486ab227e03dc03180cb0285468e6eb82f91be51b6603286d8a3431aac032825d0481467e06880f6a33b0be4117519b8932142427351998a1232ba8cbc297067545f6053917ca32b4624412414180c61adc35a86a90d560a5415e809b017605048c9d0d101a605ca8c8c2ad0695463e35b86b30d5609ec13c91878526090a36cc6ab0db11d8e4198762a2ff4434398517d81360b12898c6b50d521ac4289851d08fa15123e6c6b50d621f32686c0c5058933fe2328377079933f614a82c49007018405d826722611cfe0dd816c8dd307142a246d983b60a6c121412f8d6e34340d086b522fa) (ReplayFast.packedGroup 6 0x41405380a10caa193435582330486009457e86ab020a029c050823304861ad471d864d16c22d2407a86550d66113c91e859d248908ce08286dd03222d845a480f5013608cc1f787d9112d26862f191b4912f1adc35a86ab02de225c17c89a10bc645b44dc8b6f22f6453a4d0c6ab1baa365c67d8d5105ce052c4d048979b6a33a46978d7b05ce052c4d9423393c608ca36ec64d16c22d2407a83b7020a029c05086550d561b7471d8243004a225c57ed23d0b3a421a44bc6550c9a48f42ce92468dbb1b7417c8d09112d1b766da8d2f05ce1b7244bc6a90d562c0457e85e3112d2d86082818d0136029c35b86b102120d9c1624b49a392041257fc11d15f7151428949e38322026c35a86a90d6200dc2898055082313542a242338d6a1acc2278de105f2483435486ab16022bf42068afa81eb016c0828175015243dc8d4911923b608cc7188dc309be38bc8b883750b0e03d469b80d113c6178c6ed92312342368401680110db620b437d878d012e43c4058841093c719346e180a92352137c71785870caa169435b86b50d56327c5ce84e1024638dc4fb8e0d03220fae088816c81eb370c05491a909be38bc2c3864d0caa169435b86b50d5203d40c691e51b06138464f85e31bb648c471d814b02de278a119c64d020a02a48d486550b4a08cc6e38e651c96497405491a91cca392c32686550b4a1adc35a86a9031a481c65082f90246377c4fc8e3b02dd08ce5b08105015246a432686550b4a43dc02d809b014e028435b86b50d562e3c8d581911cb60fac11391a11c7608fc121816f048a072457f8b491b8a34b46bc8ce71b320dd4068814b005a02c4008823300dd2d261738d2b21ce08646a74aff95fe2d246e2857f21ce374a5a4caff21ce396257fc6a90d562bfc5a48123135d0fae32686550b4a1aac1f590e7226637146da8dd305f2178c9074e5b8c9a19542d286b70d6a1aa43558dd51aa2396c87382e71d12160c57f8b492362048c71d816f135d46ae3268b8f16c2041405491a90caa169404d819f21ce46f48f881b5239d2e3e08286b70d6206340cd810906ce49c48e74b619cba041405491a90c9a19542d28b8f16c201a471d8e7707d644cc8fd8ce6a2670b9c8d582f91a5d0fae35583eb22470be49154b618c9a19542d28e771b921acc35a844f226647b45b04b8f820a1adc358818d033604241b382f7a39e13847374105820a019414982f7018202b45c783b724c12e3e17b8b8f1ae6355c6b086550c9a16946b285872246495c69242f7820a019414982f7018202b490e83b724914876082822705ee48c48d08da1005a370c0268b8f22d2137c718805b23b61aac03282930486072471783750b0e448c69b80d102fe004436d882d0df61e3404b90f1016248bc71b42f7971e1aac08280650526090c00b8e3b05ee47bc0609123015a487472e92478d661ad422792459a8639dc1718b61248318345b2523d8182005c912c3f300a9487606083cb00a947be064846501590bde5c7810500ca0a4c89182f72256397435986b51c76113c32686550b4a39dc8f7920da26637228f7cb6123da37225b0c6a916c22d228f6c5871c9d2d865b0840d164d0bde3269123171e19542d282f71b8e34fc7328e4b24ad0bde355810500ca0a4c1218b8f0182193432a85a5015a11dc8739123002e191435486a10d6246f48f8805508f21004920869705ee32946508c75184e329c62886730a9a17cc332849520e946f632686550b4a1aa48de8dd51b8a373c6e984e10afe2d228dec6a9237a2d2459e8e5923de396a8dec4e11d0a39645b1512b8192449e23380aca2471aac0828065052604941214b8f9be235a46f88e331be2041403282930d56090c0928e5d243a37c46a18e6f09c21d7e8de82e385ce3722119d1ed0de9049601080fe80e7449c03941058caa19343558105046645740c0923f1c62370c6ed84df2256178c2d28e2f193e161c0928b9c846708cc6b0921d031108ce90e923e820b1aa408282e322ba1d7c1198b8f1c62137c06085e31c1a045c891851d23e70edc35491f31c660fbc02a8039006e44748a789e4a24711c49064b8f8d560be45c78dc71a7e0b9c5814b8f85f20edc35486ab2246489491e8b8f24be178c1738dd4a47b0edc89186a90a3a47c2912c4711a1334248f8c4e123ee0b9c6e7512385f21aa43558afd160213842f192251d0908ce3af82e322ba193432a86ab0b4a08cc7188dc31c5e137c06085870bc6327c5ce84e1024638dc70689f7223a015408e8117226108ce32682e30caa16943af915d020a1aac17c82331b8e34fc7328e4b05ce2bfa119c75f05c6457408282331b3a119c89151ab8d560b9c69e8d5124be46aa891c2f90d521aac8918b8f15fa178c8998dd4a2470be4891913323f63752899c2e71a85448e04f864d0caa169435a86b30d562c0457f85e3081a375472d8afb0b06113c2248e89006e186a3afc2e322ba04143548ddb1b6a34bc17383eb076e1d7c36e47d9806e015236ec6a923e22d3a1f5c6550c9a37742d2925b16c50b8e6f88d69020a0b8c6f88e33235237c417c92411cba138492242e39be20a6435a86a90d66376c6ef8db51a5e030417382e308e602b403088d911a6113c20688ca85c734bc354921d1bba379425984e11679041608381050fb24574899923d22560edc92a86a905c6))) (q (q (ReplayFast.packedGroup 6 0x449230ec4df1be6177e30f8e388257030c35b86b30d56100c3778055002e00dc13d8240820b370c095810489c70a7c30e42e580760152095c475238e3672082c6b10d6e0da471b84e11c6648046f982b71bb6030c6f986b70d521acc3558b6b177608b4514827304361bbc71c40f58d5203d40959089020a387215ac6ab05f2268211fc4e320e904ae07a822f025603d45b081171c4d04ae35880730d6e0d94082c11701eb03d403992150d6e1ac41b4812b020a371c6fa8d89009a0d0c05a87011cc2066c50f8d3e820b04ac05380a10d621adc039836901ea1aac082850703361dbc11f840b04c20ad46bc913d1af90ad68e784e30d421dcc1a1916f056a177c2eb88e1199e34b41728b1291c3085c58982e71a550ad615a8dd48ee7473c27186ab1b7233448dc8b1322da41e458191cf024626cc0418b2c8edf1ac435b8369242a1aac3b787731af235ec6cb8d2705ce448a3b9d1cf0302016c1a180b522de103c92f804b012e1bfc402877311c2178c6da8a1f85ce2c4a470c1811baa37ac17391ca8edf1aac8ef91a32369041635886b700e60da40828b7684671aa43558b6b16de13842f18e8482571ac435b807306d203d490a86a90466371c6fa8d89009a0d0c05a812b0e0239844708d890d6e1ad4679816f0db91c066c4818100b61aa43558e81012e2ef45b886f9024620ac39681a4846701cc119876f020a1c043548a1f0a3a119c6e44a1f8d52238628e80650d5602ac233823f04c2085c6d442f78a3e06aa15ac2171b65041635886b700e60da407a810505ee0ad45b08dce85ef1ac435b836916c2364a15ac0b7006e1ac435b836911c21ac435b836916c20d0c50f82b505ed287e32a864d0b4a39542c38bca91c33a142709250820b1ac435b83690d6a05bc47086b70d6a05bc6c984e123ce0414088914e91c30d0c5b086dd19f10bde35886b706d20bda3b7c6b10d6e0da43548b611c0214742338df88e031aa490d840b80ca1adc35986ab223608fa119c07301ea0a9c119840b00c202dc056846708e2378417c876e881708cc354921900e603d435886b706d2102c35a816f0e0208cc354851d05f211c43b7d20b1c9d1c066bd8ce906861b760a589c0846701cc119440b8d56477c8d18ba081eb102c07a86dd045d03d607a829f22951b7635986b700e603d4032829f0d5608fc12181d504f6102c05c80ad08ea045c9388104881703d4355829f00ca090c0ea80730816371c6fa82171b49102e03980f5053e452c35986b700ca0a7c355823f0486075413d840b08ea02dc056440b881602dc05684691b921ac435b8369239e138410b8dae881702dc05684691bf103d68e480f4856b0fbc02a42339692373c2708b8c81eb01cc07a812b045f045c70a412b9bbe0be46fa86b70d620da46c483430d562dc207ac0730d5203d447090890dba08bc119812b045e0be406386a9211248540c0805b09c2373c0268701105a1bec3b7840b012e0ad435490890302472c08391f093c71adc3588877822e0d92205c1190d52422473d86ab081e102c5bc8443021a391c68e84a116fd1c0602d871b0e82278c936423385f201cc90a818100b61adc35486b30d5609dc11982490166287c43b8a2109c2103c6e7809703a21c02117c6a9211208bc70046dd8d52422436e48e181ea11a403992150302016c35b86a90d621aac1b48b9d1b6a36e46bc82f9068602d44708b6f16d6103c27080971b9e1be428c882b0a3e1cb40d54b9d81ea11a4354851d16912e3e37f80969693013435886b700e60da490a818100b61aac4de8b4905f22ddc5c684e11b260d0c05a8b6f081e025c37f88050ee6472c8f881091c4d2e3635886b706d2473a5bbce0116c313848e74b4980d21ac435b83691bae35ec6f19250937b1adc35a86b30d5609dc0b789bd05f22d245b084e11b26481467c4b618d521aac5b58a1f068609246704b498d521aac6be8ceb1c02052c27089b6937b1aa46eb8ce91af637940a5834309c226f207ac0f51692045c6e04b4981ea36d417c80731b721adc35486b10d560da46bc834316d613849088dce81eb01cc07a9213045e39ba4f1c245224a348c0a38d1d019e049a36ec22f1bc908ce67c822f89c204ae08b81058d6e1ac41b291ce81eb01cc90a86a901ea484405b804d0302016c6f082f903a2063437d882d0e361d041178245224a04140a3812b024e03448fb418d9bf2363473780b52375041605b86b70d6a448489240f58d621adc03983690d6a1aa4359844f02de484435b86b304ee1ad435486b10d5615046f082f91cde13844db8b77171a2dac50f806d03463382039c6ab020a0284053817501ea35846b38d5700be013414691c922ba35cc8d08e3b047e090c22d8d5519be091400b802d046601cc05891d31aa6063408c8d251ad60b9c2578b46846710bc6b1908b1ad103d608280a701421aac07a82331b861b746ed91a10486368491e82191c711b761198b4922d2137c8ed81051b8645c471880f502ea026c2f186dd13c647545b083ef0fb2013402d8cf10162025c37d882d0e820154118803b049636825b0c2331c652bf61bb83e9079d278e0cf8897822e383236ec09b031a066c8f9423381ea041405380a10caa19343558b490466371c36e8d3f05ce225c6ef8243004a48f42ce90871cb9225e35591d68dbb48cc119cb4901ea) (ReplayFast.packedGroup 6 0x1aac1c48e3b0526090c010814302e604447064389824204bc6ed85e307d6137a095c12b239d080e6ec85e31c5501ce00780c100c61adc35a86a90d5601cc71d8293048600840a1817322f60b12039c00f131a196406083b300aa01cc8ed8121025e018c35b86550d62195c10183670a1a07942ef908b07de100408f838901a6009a286c0c10a190ece01c83b28bbf03044c686b70d660b1c13c9161006e047c02a84d90c39143603186a90d560b142ef80a722c9080e06086450c9a1ac4088811d0a1a0ecc02a84030d2e080c17943b380c61adc35a86a90d56460a196d2591bb9080e1a086550cb2143410181e5022203044c68105024204bc03186570d4200dc02a908b07de0e2401380cb0766371c69f82e706590ece082925f07660cb60c280f70e22206c3b8832c8d431adc35a86b304f205cc16080a72221080e08880c10c8a1954359803b0dde422c2b882028b33473c92f840d07662cb2101c0630d6e1ad435486ab0402080c01082672301143608e811101822634090812f0d6a191432686b10d661664286803700aa1a84179869707fa112436ece5d239e497c2068e77165a178c1738db48d430bc430e450d8d6e1ad40b9850d2221187601b861d0d42371c6d282191cc51a8635085e31ced1a866da8d9b043237a230ec0c100aa191432a864d0d6648941fe85a50aee17322efc6b70d6a0b1416380a704ce05cc8884599822203043bc80a719ba14360ba8121025e263403186b70d6a1aa4355870102e6050c065850d1b8e362469f8d1719e60b9c0a789b28a1b041402f925f05d2025c37e881b0e2203dc1d9c2e71b6a178c6ea40739be20a64007898d024204bc03186b70d6a1aa435986ab00e638ec121844f0042050c0b9917b0222473c70a812b881a34d41718b2c80e7003c039812a85d7103459642e385ce3702095cdf11cba030414c812b058237c414c8121025e263430c80a92222020c6a182e3081a1d7a171c2e3165908be0f890728257030414c86b70d661872039c073001d0416025804d1a5901ce3bc80a92351003e03986d9001e457408282a321d235741518d550c2a08742c88d70820b003c03986d922ba37c46b4400f820a383408b800e820b041400780730256045c175822f1c550bae15191cf22b249ca095c00f0256278a15ac3f10b3508ce0e9818d85460832095c00f0256041408b8e2b031a08be15a8e14831b003c08b8e1500e6003c36c81050d6e357c359818d04f200dc08380c5231a072414a821300aa01840dd81b5010e48a42168455079608ca0c6c0c5052a0b02095c00f045e01cc07a8df1001e031414a86a1020a063401b8107025610b48c681c9058a08ce00781170512060403986d921e61aa40e281bb0a264494122919d0e8a1f6c39087a324e214341ba8412831b031414a86d90d6e1acc6af861c82571954322812b0d66357c2b980f51be2031402a8119231a101c01283b282570a542c88614820b01cc00786d9022e3762007c0730db21adc359812b001e38c46f98ddb020a137c2f1818d018608cc02a8039007600dc88e827319ca453c4c9423389be37cc20185de831b003c71941058546457c719400f8d621adc095836900e61b64355800f1bea36246ef834305d5003e039812b0d621adc1b4800f031a166417c81050dba018417c810501861b6435b86450d521954359908b00aa100c2b882330df609cc044847f0a251bee0e9820084670be4119908d23be178c1a18d968dbb1adc36c86b304ee0be406186450caa422c02a84030ae21b748fc86b70d6609dc3558e091b2e33948f046dd83a607fa2ccc0c30d621adc1b486d92386375c6f58d7b068616641f787d91af61adc35a816f0dba33a22ccc6d91bae35ec1a185991bca02d422d818121e61aa46ee804f012e1be4415872d05ee144a2ccc6a923b10ba622d8e76831b01cc09586b10d6e0da436c800f1bc20be4082818d05d21aa404d809f0a390ba636c86b10d6e0da40c686b50d52015457d86a909aa144a0c6cde105d20be47008d93068608ca007c0730546457c00741058d6a1aa435986ab007200dc88e803d229e11444db89b9081a26d2007c07301ea0a8c09586b10d6e0da40c086d9238643cc90f809f08ea26f46f08105006e063437d86fd105a206c38d87410f1e003c30a80f5020a15ec2cc83d700a9166635083c31c9d04ae3b7812b00e61dcc06082950db21adc35982c11abe166413c477381820a5435b86b50d521ac41628aff06cd1dbe0958073052a4562380cd8d016233d2350c4571c9d04ae03986d921e61aa491f812b1c62376c6c18e370182116427083eb09be46fc2f1895123e638bc20c879d105a1bec04b80b12286042c71a84ad24850fae6f88e32825704ac1f58e5d00e61b646ef8d890d6e1ad435985991abe33cc0b782791b4a052c125899687d737c472e412b80e60fac06082950db21adc3598d5f0256166430ec2790581166606082950caa193401b805508060fbc2cd821287d701cc6f886d9025739bc1748de0820b013c72740f588e61662039c07301ea355c6ae8d690186085c10d8d550dde35c207ac0f5112e03d40398e3100b6360c0bb810522d218747068df31b0602d46e1804d0502025c37d882d0e82137c71980c308060fac02a8ddb002604aa1f5c2810d6e1ad40e885e3046209141248cf107d6)) (q (ReplayFast.packedGroup 6 0x1bbe335916a8dbb1a948cd46a180ca430234fc66d0d3d1a7633690968d3719b484c46998186420234bc0c72121108e033842281170184045408980c202222b9c66f0ae5109603384248853019c214424380ca090a11ec065047908ee032823a84830194120430b8d560c2a322c66d0d2d13ce35484f289eb1aa427a44f78d5213da278c6a909e1021e0308086810b018404245718cde15c22bcc66f0af115d633785748aef19bc2bb461d8cda1a622ccc66d0d391436336869a86231aac188430d8d560c32184c6ab061104fe031813e827b018c09e414380c6050a27cc6a909f10ece1bf90a2871300ec842436b81861bba1b1c2a522ad0cb630186cc85d7016c0678149024d0ba63ab816b901e1d320b4c16b0d9605a2171c60704e50ad615a814b02923a8215aced5029a3c72101c6d3063241aa0c4c74310361c440a2c181009a0b9c8cf412f8322146a095c7db0ee9041635e86cb06c903de1b586bf06c503d609786a9194a423409189fa812f1ddc3d2407390561c62007c2e91c2a003c1748e0c801f003c17480f50316048409780730db21aa43558063028a008410682a3040501ce00781210c9a2634174812f0d6201cc35b8365239e103c07a86a90d56018c0c581450196444487c805f0d6a1914359810505c64854175844f08a2422408c83f703121a6c0de8d3501ee1c4c40286ff012e04ac0598cee825738046ff84af162e2d1207ac00f00e60ba4090898d025e1ac435b8365065a383409580f50db2470a07ac00f00e60ba419683b30242263409786b10d6e0d9403186b50d521acc35591cf081e04ac36c82b521a2050c053809b032e08340e98273011205cc08980f50712360215ac3b3131a1954326802101a60834108811f013a0a8c02a840505690cb600783b305d2263435a86b30a1a026c02a859922c20cb408f45998d6a1acc227908b08a1143600783b305d2263403186b70d6a1aa435986ab222205140698173023e02dc02a832d88020fec22442e9822e01cc00781210a1a1b648e1832d22ea38c46c18df3009605e4088805f016a344c066811d1c6a0ba40cb8e370dba1872174c00f024245d46c180731be602d4718805f076605e402586d92386018c35b86b5222205cc05b8e3300aa422c1f783d705d238b4717809706e612c49268702865b1ac435b807306d2003c4c686b5065a37d46c48d3f022202d41a1811d1cbe16640cb8e610a7e12bc2908bb08b33397c4c68d3f1a2e033402583b31b12452435b86b52222051c0b981a5016e1cc402a881b0e2203e425791311cc10cb6039850d0db2470c00783b30222047407a804b030a0cb4053809b032e01541eb86dd071234046c88d93019a12bc2cc43898d621ad429f8185071202d41a186a08dbb11648e046a18096017c03186a90d56177c0a1814721e90e266ff83891c01177e010820c865b003c03986b70db2470c07a818500960ecc03186b50d521aac888814502e6032c05b805507ae0ba419685df0b3303e438988050dfe1e442cc908b07de36146c383730781177e6c884af2262364a174c455015a0a8c17483ef22310cb60079111028e01cc36c91c301ea0614025805f065a02d41a190f4865b003c1d986b70d6a44440b980b700aa1aa43558063028a008403986d91bfe06348ef87cd2262380207ac05f00e61b648e186b10d6e0da4007898d1a4e34c41a185df065a115c8fa80f51a79177e36c804f120234f407a925e8a1b01cc007898d0242041428691751c62370c6c18df302f20ecc088805f016a0a0468980cd023a38d42ef9111032e38dc8ee861d895e442a2efc6b51c6a344c6e186b70caa19340b980b700aa38cc845840307de38b471c8e2f0b4212842c184b118851436007898d0d621adc03983690a1a371c6fa8d891a7e0ecc08882e70686345c08e8e5f1612128471f908b1cb91436007898d0d621adc0398369239e4854090812f020a017c207811d065a0614286809b015e177c04b450d801e01cc32686b10d6e0da48e78121025e103c088811d0766191402a850d08061a5c179450d931a041490a805f065a06142cc86fd10361c442ef81970c3a051c28680cd1a3118760c2898d020a018c35486ab028644fc06582e701f237342578dce8bbf263408280630d521aac8888145028e032c286459980be025c6fc80b51b1914360c286f90dfa20ac40d872d0e2203dc1738db91af244ec933432d931a349c698817b016a0d0c04b86f910561cb40d581a51a8e14840a38d4b032e44420a0c0cd01ed01ce039800f00c61aa435581410316494a0a0c073052a1b6400786b70d621acc19683670282357c13c83eb81760b12196c073052a003c32a864d231a084c00b8021004a434404d8055065a420c6f884030b350cb60078073231a00848688197131a0484097811d01521ad43588541065a362469f8e5f1cc20e2629084af18fd0cb636c922724ca39da039c00f00c61aa4355807303160514010832d0d56461a196c00f00e6225c35486ab00c6062c0a280150042444406290f9024204bc4c686b50c8a195432686b3022e01540dd82e307120fac845840307de15c4228859d065a08042cc918f1b4a39946798e4b0496285a1f5c6b50d66113c36e4389824204bc35a86b31be2113c72e82eb85d6473a171c2e31a6901ce00780731c62018c35b86b50d52) (q (ReplayFast.packedGroup 6 0x39662fc87009c1b1d6c7064e5580c2018c7ad8ebb029e3c32727c38906d9392e41390629c8f17d446c4e3f891e113a71dc2cd214d38e600d801301e538de49084c7122d38d649c84c712c138ce0dd83669c63233426388d49c5f018403185031c5b06f40b74e2b814602641604e27898e125c695cd2b0df538566aa84a29c1b20a43434e099e1e053c75e4e018292052c74d4dff829a3b5a6f8c2951be137e6021808885f717d4116882f226e0bea0f0c1e103c619826fac66103c642da6f9c05d04fe45da6f8c1d3041d37ae6b5831d010d37a604d848c9bcb01340e586d69bc703141ae82bc9bc303446da40bb8176097c0444ddd88e60f4a6edc465091536262fb8d889bb3125c27345658a9615926ebcd0720c53756159907e9ba7188c6e7c6ed1049373627084129b93178c20a4dc78e3e1bdc0384dc58ef21c023f5c0330fd5370e032829d015936e606680d11d19036e06d8cd69b6b012c8854db382fe049c8db80f8811715dc3018605011536be13f81cd048e08c26d4c45f0afe0f0a6d2c0ab013e083c00b80549b43064c06c80fe9b3b05e488b80fa84d709ac163c0bb01110afe163809d057d1df6864877c9b37141404181729b3314fc2a084d50915365e2df85b915dd364e6c6836c9b23135c34f4d8d907a15126c4c5490ac5361e24a84b90949361626b85030a7d360e36886cc9b030a7419e4d7d817a12326bdc2f10a1935e62b0879b0ff90ed633586fc875b0eb400c83b49ae31bf437686269ad702f40444d69808610fc6b1c379075d3586322864f0ae53576165875b05b535563ba87009aa717c466e4d518f661fa42b0863b0945353e24a87b30945337e2fc8cde9a9704e40b84d478f6a128a6a1c6fd0ee217aa1bdc65b0ae615c4024837b075d34fe25e8d2d094934f60e183669a6f13fc6984d358fbe148a698c13909e534be2ab80269a5b1dd441386889a571ed42524d27903e1a22692c821094a18c43444d238bf210da68ec5570aaa009a68cc4c7094a03840b98d17834214a2689c05900ba0abc12b4d09862a1b32680c1c1036602b267dc2b304ad054e072815299f312f43444cf5897a3342678c11502d933be357862d0d1133ae41782cd226e0bfa673cd070d0933963af87d099c30b3417f4cdf80be016421b4cdd80be01746674cd19a0e1a220a8c05b00b2068c0a84ccf8a9617aa64fc49709d1310e14e830522a92eee02f845b0f0d2ec628290c5063602b4030816e973b13f427b4b8d86ee0f9c1e64b778086021a470c0c711c12dc602584b30f5a42cc07e41418056012c0588b6f02821c343784b6f829e01ba5b5c66f04012d862818172969300dc0434617853211a430b4b178c0e11422a1c4d50a7b150c35e853c961301bc41a81a695ff030430dc03d0c352bee01d840500a928a604d82c0943f137428a4a1788ce146a4f1c297069a26da1bec37d075d26f623283ce9373119c200848e84eb09ac13a49b781920b124dac3590d99268686a8344931b1c3488a495185320af2480c0c90915238629981c6912f0ccc056483d852e0674895483b833a20c241cc37107810d8e0cc8362906f069c03888358de61cba419c47107a920c6152909e905b1c2437a482b86ee208e23883cc90370b3417d48198186425240bcefb0b063c02409c0250401203e23283cc900f0b6c3a9877b0689201607c87ffa16200423fcc465091109b6137826d0d991fde89b882e8fe712cc07e47ed8f0e44523f5c4a101d51f9685e81fa8e171c2c008433585ea0cd23f1c6e30ea109d6223808884e309d436482708fb717dc37f47d982c602123e9c6af0f020d1a1bec37d06f619823e6c2a506791f2638087790a451f1e3b987008f8b125c1c784a28f8302c489447b980ba467220cc05f08311ebe02791408f5b116487847a98cda42823d2c6ab217505060bc814083bf1a9c0ef45eb8d4617aa2f4c6a30bd1179e35185e689cb1a9427245658cce1592093c05b024d01d602c807484630174118412980b604a2096c05b02590f1602783c48787013c1e1406f80b201ba20ac05f08290f0602783c08793013c1e443c7809e0f1a105c04d041503f602580fc81f3012c07c40fb809603ea209c05f082501c602c807085bf19ac16f42dd8cd60b72170c66b05c1129e33484a6895719a425544a98cd212a2252c66909490b6e33582da8d0f199434342fb8d4e0bea274c6a509d1139e35284e685ff1a9c17f42fd8d4e0bf2345c6650d15128e33484a28acf199c2b345618cce15822b1c6670ac51e8e41188168f3b208c3e0479b90461faa37fc8330dfd1e6641987a88e9320cc3a4472590661c9236fc81b0dbd1e3e40d87c48e13206c38447879056478a36bc82b0dad1e0e415879a8f031e0c3c0476b8f061daa3adc7830eb51d3e3c1874e8e571e0c39547798fca1f8a3bbc7e50fa51dd63f287b88ee71f943d747298fca1ca23b8c80f0ffd1dbe40787f68ebf203c3d6474d901e1e623a2c80f0fd91b8e41e86e28e8320f43fc4733907a1fca38dc7770f911c663ed88068e2720143e34711900a1cca36dc82d0db51c0e41687868d5f20ec357470190721aba37fc8310d5d1bf641b86ae8df720d4357464190321902371c8130c81004637180108dbf1b7c00846db8db6004236bc6d700210ca617c818105120ca237cc0d1009643f2175c17705d5) (ReplayFast.packedGroup 6 0x1c043ba88d110e2361c28384f509fe2124072889c90e31a9c72386690e021dd403080630972125443281a1094a03840b4884902923952432cdc50a49211e42388490636235443a8e470d4e018403188cd0cd22344432817101c235546c3486591aa234428488cd092e19a428288cb20f22362423c12311aa137443a8e470d4e029405080630a2a234436e85090eee35b438045db80d6237415a88471a4a212409185db10e9211e36882b500ce018c46984fb0fef13dc328864189ae1432035c06b11bd176e03280631ed208b446c434f838a047a193c1c506d901ae1a7806b056a0c9c7ac897f128208b42fa82d100c201943fb85db1dc6052c0e28f868bb717d433286a70dfe207c33b8cf9128d149e23f8544864f349419388d485f71904126c775094501ae1a7806b05f6093428f832684a31414227424d856a0bec33b86650d4e01840328855098e211c344881f0ea61bfc3778251049a3b8a193c2d10cca1a9c05280a301420184031831b037605bc0b48bb109fe038445582dd0eb61abc192c60111610bee28f86650d4e01840318e4710920c6c71888cd0e021dd40dd816f02d213fc0708ed480d7176c466834f056a39ec33b86650d4e019c030805700ca018c2fd87010dfe1de440f868909822524168822d05f63da47a38ee31fb20c9c192806b0296378422c85268bb70d3c33286a7098e237c33b8689103e17ec37f434f856a21d4442834f10860b4433b86a700c2006c00980630bb6223443880f301ca07142eecf171e1a052c74c45db8cca019c03284c70d12207c37f88b71102219440a88930bb617747ec486580ce018c2498497173a222a1a7c6770636349444684c70d12207c41387b30ef2345c46142b59cf60bc44c1834f056a219443a88eb05a219dc4428843123a12f4443491d90e20394478c2dd0eb620a434448eb90ea19dc18d8d25111a22142638689103e1ecc0dd88c380c2018c0b7816909fe038476b888a916f17cc449489f81c22472432c8df0cee227c051801d041a0d741a6806100c622dc0b4835b10c922de45b8e3890cb1a9c43285ef1c6d22de33b86a7014a028c05080631762396c71b435b9cc2380417c835a913f0c64030806504ee09c43028e5e90f7158c425c7450ead0ad61788983118619dc15a881f1c4d0ad61a7887b116e39ec17889831186227c42583190cee028c0308065003a018c3f4820d0b7e389c41291890dda0ad40f388eb04ee0aa41a6835d043e38041ad82e71da205240a68eae91d717b430288f11c1223ba15ac89f10960c64033806100ca09c413c82a9069a0d742f68e6106b623c415a85bf0bc6188a45bc2f11306230c1a7887b113e38e245ac2cb05b9227e6928e8111d6079c45a80e1113e0b2c16f875b105222da45ac31900c20194031816902e20d743638276869f0bc44c1834f116a230a692c31b00c2018c69248e981c205c245bd063098223a245ac677113e22be0f682cb1e860b6a1a7c2f1130639ec457834f003a091400981fb116a09147c0806300ca3d8c051801d041a0d346f18ed8916b07b408b81111cc2211a1a7c0a3048a0264160834e86b701840318e6f1c010d3e116835b0d961af41788983069e0da418f88b511b219dc1688f1905f922d6457822d0d4e199446c89530cee13ec27e8e3512521804668434f848a0184009801d069e22dc17c88b503f63b6a45bc24500260074742435b9cf60bc44c18f011e1622bc0e2835a916b092c1238eee86b70d6c1b0834f06ba028c00e820d1eba3ac445b88b49d631a9c3328e47113a07b43aac7550ddd22d61228013003a07ec03080651e0a22d433786cd0c063cf40368edd1d620b9c7724f8180ca0abc7ce4ed99e0a3b6442448b7845a3e040f688b69f03236433b8e350d1222dc7b2c81f0ea61bba742cf6503f63a127b2c06100c6092c1238eb89ebb0914009801d03f6028c106806100ca212442381ed1d0a3c1417c8edb9db609247d24f0b85e2260c4578f0b10923d66423867703da1bbc7a1c75b1052389a785c2f1130622bc71c8f0a916b07b40f788b49e7b07b44534f1d8cee38da78cc7651e2b20847134f0f8a96158a785ce611d9b08b44bf4e6180ca3984766814b029a3c52766ce6100c2019474a81491d993b6603080651db2052c7c04f0181460284033833f001d38de3328d071c4f16fc343495392a62192692c503038605ba48ec665098e1c0437d87751a4922c62fa8928915f0c6c05280a30142018403181bb1c5e05a40b78bb101c213fc45591730eb21d6c3ba88af1c6e245c76b891c915f1a9c3328f0091571a9c33288b1114e22ac45786011c4d3c167d08f4305ce3e5a781c5b90ac53c0630086ae9df710342724ed7892e129276ac4a5092e234a768cf031d16052c7824ebd894a3ace16e8e898eb61eea742c06100ca018c7598f6304923d92740c31b00c20194031827104f20d74363816e9cdf39bc1738f031e7a053c7564e7b8142006c07f4e778a0e139a737c06100c63d5c784814f1d69356637e86ed0c411fde353806500c60bfc6ac87f69ccb2dac13c480d901a1bf2731c6fd0e8a1582730c06100ca018c75b8f59029e3c2a704c54b1c11397e009801d0401397637e86ed0c49396e2f785f91251254e09189529c1316d42b142fb8d4e0bea700c06100c638247008f19029a3b42704ce091eb9))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c4be489183ea09623a5c5ed0e961a8c335805f00b21bf43af84368e971d2c301892e84af41b412b474b92e217b43a588910c0e3374493474b8bda017402c81f504b21d2c864874f0cd60b6c31c86ae912317b44488cdd99ba152c3fe879b1e0707c47814f738c4e0684154836c9ed320043a782569ec70a541094f61894203b27afc021002a08023ecc0b90fb13d760e982109eb317dc2b04f498c4e373c3454f4786e20f12271c46f09c523360e888cc9e8701140794f3f872a159279ec5ef0bf217dc6174ec38bf629526ffcec31bfe3d8278cc5b70b6216f465f4f17980a18346034c0381820b125fdc5c10b7e2ff22d7c5a90b6e16d460144eb97fa16bc5fd40dd81ba13aa418c0b710613c3601b840311952d2605b8b4883ff07540ff4991867e0cf418990b6921f163c48746a183b61a824c2c46d09da146230ac615130a07c44c8461583da07bc4ce46138c2602ac30a4f0b8bfa1582782c2cb20e93bde28281729d9b053c7664ef182ae021a777c49709453bae3d987df0a5120de01588369b8b37142944a1f8a5a287a773c4ed027d3b962478ed98a6e3b62771c179016a36d276ec1fb0aed3b6e33684da9db314e43664ec3829e0524761477f869614a43bc877e9dab061c769c4b301f13b4621d83ae9d9b093c037416382c61b32758c14f016201c2757c7090e3920de0a788369d0b10bc038482d805602c44164e818aa615c24dac35f136939be18b813e9ccb1d6c1704e618cea1a2272dc68721ba0b7272ac2e11c8f212c2b3435986b226da71cc63305b938d640f8753116938c63c891012162442400380f89c13152c2f885629c03154c2b947c18baa174c2a985768b47016c3e0459f8b46193c2cf482d829e20b26f1cde31ebe05347694de3829e052475f4d9d85ce0a346ce4de18c0e020c2294d9b86ea104a6c4c17f1bc135b640f8d478ea60b6a68bc1f50bfe159a416c071105a03aa490c317124133e624a90da92c31814366495f892a128a403c2cb100d254e3bd8947856e0d2a4a1cd891283212c16d493984161ce407e49378c32168a49ac31d1b35248627f813902d9247627f86cc923718142bc48818aa616823eec8811a691ef629187bd0fb9245e3628e6492270dc41ec83c0921f11cc1e744eb89d6335a0eec1dd041923ae042808911b30c5c83d48d589c204b2469c17f01a203f2468c3870cc12336143820a919702dc02a48c39a02224a45dc7710fa1156e33387510eb61b8c414855b0d0922de107801d015922c635583130d9922ae36990b4914f0e4c452c54b0ac1227631886331d79224e2818540911b16d444687450ac618bc31e868721ba0b7a446c757104a0b7c31986869117063c6e1488786a60a9430a48858bee07c416f87570eb21d143ba85630c761292440c5f7098a16dc1c98d5090ff202c31348758d921b1c0b7816d007e0222423c553108d21c62b985710092358a3e3c7c71635179e306854d0bcd21a618e8607010609da42ec3a10752009a3aac66b0ea921667db8fc10bc63f2a42ac5b312e9212633f87f78da21872192c6fb21920b6a15ac6ff0c6e1292035c8f7064a01ac44d8d2510da0ad43fb81231d9a01940318f688fef0ad4369895d09f6019c03187f680d701ac4c1432580d60c944c148478b8e15c22edc67b0a9a41d21ffc8bb01ca21a21fcc24f1dc50c962ed832510b2211c19282b507f202940508063128614541ff43f9856a1b44030801f0026213c44389350c3a1434438890f07f2246c036838f075e3bc21fcc4fd07f1211e19282b5014a02640338061003e004c0318507108e213c27a8843110e216449a84fd10e20ebc244891b121e01b41c78ef6908f0c9415a88471292250c443806500c608b442c81231ed1211e18d86d1056a028c0508099067e0b041b2484380ce018c27f84f4864b0c942edc31b056a1b4405180a1067e38ca1ffc1231ee50c9615a85db064a0ffc42180a501421454423884912cd214e1c58d46909314244ae48479cf621244238fc6909301940318f3f1e9208b44a9484781460284173833f2015210e05187bf803a08321ffc0a501421454031888d1086222c09185091ee50c9636885db0d4e0ad40338063109e187428684b7109213d427b850709260fe4192888d110a220433488b70f910c96368861d0a1a0fe4052809900c201944388489064a215448b806d10a63baa192c3f9064a1a9c42387be87f3019c030885d07fe0fe4225485d814a02640338061003e004c43a80a50132019c03086031c7d1efe33484b70cfa0b4435384d91226217443f895f21b61efc40a854d12c121fe052809900ce018400f80130b8a21d624783b10895217648986690d4e0c94490838f1c29212615a884f00c2007c009806509fa21c41d788491226223442e893712420e3c0368ee7045a2582438c6d109b21432424c4fd056a1b44427850d096e1a9c4248885110219a424a88b70e021dd4251838f09b221fa424c4fd056a1b44427850d0d4e018403283251092211c42a893900da08b477148478cd23554423484989fa0c9435389170cd21c043ba88491b0d214e1168938909f0294050806700c6194428d84f8909313f442980e5114d211e24a84b91b0e128c26c884701ca214c1c7884e908f229c1c788a48bb71a9c15a806700c621d472385db11aa211c46988cd0cd2) (ReplayFast.packedGroup 6 0x13fc1208fa0886f49542048cb91dd629246358a7d13f630ec072843724ca1eaa21bc06d086d3bae92884fd0c0632e492a86ab24ba33348e08eeaa4cb1ed46c38c90a4c30acc312525f81ca22d45aa52458cd6491292ecc6b24b746ac4fd525983ce154c92bc5a70ae94956928925389fe3e84120860323b5494665c924b249149362fd8a7aa49319ac924524b8bf629f2924c409248b4914652521da43a05b2524c5f90bf62922923c67716c9491635287010eee416464850738cea466a6a3d073103e18f46a352438c6625028dcc1f5237148fe53e85ff198948f682c8c92a46707d490c52318d461bea917d0b706160a7411e522b8cca375c5af52278cca3342912c6730cea3232673c66519cd487e18f830ca43b038445a521b83da29ba90cc66b237148563358c6123e22962375c6eb0d0d484e15491c6a4231264623520fa0b22b0a906c6730cea3222452c8a5049b09343f7520b892a31ca86fc50521bd057e0af8278a15342a44525207965a43cc61b51f58eb647d2902c5fd24070e5470a5201898a0e4c25148d98d5623628fdc5f50e0147e624b8e149a4f0b2c40a8d26a3ef43248fac63305b547ce25e8c7ea3e307d48c351ed8c86191c2cd51e7844e333a759ceb30955479610b8e92a3c7005c8c6424b8d46092a8f0c733103934be2bc8573075634ba8efd14918a5477642582e0a3b70c5c27e841d02723e84279865b0cbe1e941858577087e05bc8e5888aa3b319743d251d783ce15ca8ead0a11b0d474e24a9129a25222d25f4c4bd09922fa270ac6691c29473e0fa8d6d9ada418a8e5c079037205ba8e3c1a10695470e0fa8de185960b6a21cc4a10ac9092e1ca85f30cd21c0437d900b0ee61e6c21c824b1bc13e8627f83171f4123461c288d09ccb399435751c18626360a8dfc4bd098e31da8ded1ab195d46ee0fa82e0a36317c48d84a038bea17cc50142419a62019c1208317027205bc05580a9219606ec19e51b99aba1aba8dbca7d16ca07d48a751b5a36a17fc2fe8a48a36b29c43008c2ea36317d42f98a44a357131c8d4c0e52255468e1548272a343118c2a0512b913a44aa8cfc4bd15a9437686e8684a33b1d643ad87750d5e18dc254503da07a12a28cdc66b19a135566aa84aaa2834504656518f86fe11ac21251878d46152c2f89183a152158a6b6c2cb1ad934263558d08a303118c247517b8cfe16928bbc09f085545d6215846308a545c6054833ca2df008c215516d8632360a3e0c7c10af145ae1498242a2d300840118243015610aa89fc0a7015244fa69ac7611a6945960618054a2c303848b94ce182423382891c5f722453c5678a87fca2bb12543d151558b8218828a7c2cb05bd120624080aca29719b436786cca293130462051438cea321a667c5f1199d450625c8c849fb306bc0564e3b826205ba68cc505103e209c3d987791a3122ee353866b1c7518ae3ba87ee8c533f64314862b0bd622ec2744fd9905e350c3e58fd883c7078c0ea8572a27f090c012842a97db12f42648beca27b12f463d513b874a211a899c38b0ae144c60c980d9027d44ae344906b903e1d4c3d9906aa2533a24252512583ce0e2c2bb40c7818e123a891c5b51f1d448640f868a9c731bfc37d881f219238e4343511b8b8a154c88a511981ca0b82740c5c51d01445e6aa84a89dd72f3c4fd8c6b1dd6324288ac67f0b35444686482e0836b06d41788366a21713042658bda8efb03943be47b1892e327c3d884a2a1fb354440f477d834622d43be834a845f16ec11750b5892a42d287cc019040134fe24a8d3ea1ef131c255488d83e2223287ac2bb04f5360e3368d82a1e70b2c2ed50f18c1a319a2c4c3bf0b11439e2f78d70a1ab0e4c85f50c18b4a16742e483cc9dd712e407281a31dd6361a85dc47f09a614ea85ac0e51a7f19d469f50a38092114a71ace3520c542863dd875b1169427e1d581f90aed42663328669159d0bfe31e82fea12f0eac2294d438d46350a84ac2b71ae1424614982c4a11b207c342508b87f6047a844c6672015229e2db88a6a103076c14d8242a0f70fb42d285cc97df131426384b917dd402e35185f1201541ae252903d8c7e0b72675c6a719d5402e2a58d429f4b17dc6614f8f9a0e1a2a781cf03207a14847c74f61898e12e456c4f3f898a131c5584f358d462bda781c4a11e6a148478f4ee78bee17bc57649438b52250a475c6ab11d52c260588b089d9b00cc7b04eb1816a3b3241bc0b1106d245e3608916911b17dc4464b71830e2dc26f5c5f71e0537862f88f3e9063018441848d583062352453c5f1114d36160de8d849b6703446d94b6f80562dba3dcc2890f71106622b84188f5f0a2c3d747ad809e1eb26b9c4ff1f4926160cb89849acf065c7734d6580563ac26adc5051bc115962f885648bcf17bc2f34d57817a37aa470c19111c109d605e827499bb030491246d980b61aa402f8d672172359402e8d5b0db2355c9018d730caa193466e4f878d521aac0a18023221e02a42158195001d03760cb80dc919700dc465423b853608ea780c6ab1e0134c67c3900b011109062138425004a0e146988240a017005c00c823d015610927ecc63b09d13e9609c84f49f4304e47cec4f30cbe42da7cbc05b00ba33827c3c09d013e08f401284249f0311d414f80ac99bb161c2d28976971b11c45c6474b917e)) (q (ReplayFast.packedGroup 6 0x341c9428a5b0cd61a9468387010eee125c834805b0df64324417875d028e0bd46d98b3f059641d416d90a705de15440f9804d0e3d341e33a8cf4948719ac69a86a514852c9669a913d2505290e37d90c9148649745924c17862e48bc00b866b0df6208434390a70b4e03847da8d5497df12f460b4ab1947e1a943358a5916762a2e16586fb219249e2543c6dd18891c7e35290790f4641a40c1854f019e1c7a0f1c07917de280c0f18a87157e2ac45678ae115ea125c20690f6950f2fbc03c8a0303c62b7484c8a871a0e375c5454d0794062b7484c8d071c96375c5414e4b892e0e3c87b8eef081a1dd47258a90a0c7125c87b840d15ed341e5018a859bae2a12543cbef00f2280c0f18add2132341c8318a8697df01e45f7510b898a43de1c790bd894610d484ec75f0f6d425e0f39256a05317b484e8677217934b633b8d2c97df40a45f790971496329c61e8c091e7f131479f50979492425a84ed09d0c0217cc50c50bd892e19ac1658689103e1d4c3d9881505b63bbc2a39124a13b2ca42fa8a14a12f131c6689255169e131c92a91f9165a0e3c5904befa05234d45f74d2d9a5a3bba5f7cbef19751c7e093871f002140a662c8a3f20511f863f08688a05331b48858cd124aa2cea51fca3f0c0217cc52a4a3f981e17d451f4fff86a21e949178577002e3ed63638edc9407280c94c8a0a9e7f0e3c8fc4edd82da05c405c80889d87125c8344e3f802e00941d74d698d4a1a8c64b4d5586a21e942b94cd18d4649225f7cbf919322fbc26491f88c6733bc3ad82db0c7218cc6684d359a6a17cc2fa8a429a6b30a43008a6a98af18e416d4bef98560e3c5fc4bdd8aae155494a4bb1862e0d4430185710ae60e8c85e9294955317bc76149b58d4a1a8c62645958a0a180c03f90968b271414301801900fe0eac8ba458da34e07ec16b8308894f0b2c33b82ec86a319742ab922e83c7078c558928915d1078e0f18f3f09962a920f1caa909922b1a03cc31700f204e41a885690a0a180c28d80a5083a11c423a84a7173a0e8c1d283ab0ca2196c32f849d004e42dc35081e30b4a174a2b4c0a124e9129e233841d08910d4630191db1ae50c0e03080670132029471f41e5892a385203ccedd03ca4aac03c81bb0606018c05080a3014a2ec2181c3ab074a0e8c3019293252a008469792a522ee0b920f2c5131dba0e941b084db07560e8c93985050c060c5c33786ab0ade079436a8aeb253a3ed48148351136a11dc9568fff042e3f3a0f2c5a71dba0e941b083ab074649cc18b92ab00f242740dd81e506a211dc95786530ce20c2c090830288ef018c94b436197ba2fbc88592a8860701e4070866b1dba0e2c1818361249a328c6aa8c4f1a6a311a1b0c689103e1ecc87b8c6b0bde3d241578a58860701e40708edd071632ec344881f0f663164253863f11e107961d583a3062e079418192a725290c0e16c90ad08ee0cc41998303176107962b7856907560e9416b92810d0216540f2836108ef2bfc07b43618a0a0c5c18291cb00a901e63018edd07460eac18b8505252201e41b092ab24e611dc1a883090cba0b5c0fd857288ef141418b8c5686c3078c94a4079862e141494892ab0a263b741d583a5074649cc2b4856f25620d841a8816d02e64ab409880791ad2110c95786530d0216342c9847717d24a52958cedd062e14149558c57874a136c62b52afa52a008424f9280a55b1a845fbd29306112fa60f2823901592f765ee8be917ed315e0dd816d1b42047a5eecc3f18ae130c5ee52ab8daa49ca953c063003a48ba952c5050c060c5c3d2815b21c2113a5fbcbf7097631f276ed2a50c063b7489d86810a0a180c8ba92a700c201fc9409294a553311c25f8be2a54f0c5c32d865f093e15dc09a87a4a54b180c9528edd804a00642aa8edca54b180c28288cb22e94a2625f8ad89a6b1b742848d3495132a44545928915112b7635286a315bd2a6e33b86751511281e5038adf15362b74159860d1ff94a8e33b8ce6a543142456c529f88da146a94ecae30a122b6a94dc317245e05b40b88017037e02227c7c6651f1d4a663008abca52f0c2c186806525254a5618b9293004e04d4917529385ae0b64013529180c601840b84b0b8cee19d458550a78cd6429a947c6a31ba94a361598a7a99471a943518ca2a517142483c5289881a49fa677c82919dd4a1e31c8633233545d68ba8450847b0a4c11e52858cea19dc59f498f81d6263c0d352838cd6325c5aa86a51bad4a0633786ab05ae155c330524b8bde492a93fc5091a6a4162926c5ef2499292e93f85f30bea292a93fca7b0c0230e293ec5c50b3129262f78a48a4f717ec50c51d98ae247642bc527983da0b6a93bc5a10b3a11cc1e65275814e0674865513b8c0644ea939c66f0c062362938c1e71bc22d1a90fc227243d429685281faa4df0484274526d863e06841a4526b8eae1d146f552498d4a3292474c66b0df61bf4864816b05be096403488e8a48b0b2c16e91b786961eee07081a102d91eae65c87bb0f560e1469b92488f77141465c843718d60c5c92281391f421074279865f0616472c445816d01c232446c387bb198a1d6c8db5245881210dc91f924519711cfe070873ea4cb136434e5249886e48fc924525d83da378292ac677233547e635291f8a4a316c46b84eeb8dfe1dec1a547ab8852) (ReplayFast.packedGroup 6 0x41641c592710ae918965968bab149a0acc38f81210c49227e2be8cd111e219ac44f8a490dfe20bc405874114b62a143358a490e021ddc357875b0dfe1dec18b8497149630dc53c8bcb16c63b0c159812106a21c7a525c66b105e1d0454582cb14952a2e41787410bb6292e5258b2c95130d4491787a5002e00941d78574950b32845338bbd0c1a498244fc57d11e20ac430185930756018c54583ab0bde018c668866b0f9a0e2c44f8bf31942299c5de82b324a1227e33586ff1016227c24b91f9098a2c848798c04913f319c5d78a59150a2f923e6c5930c062a22312c6dd183e3b0c624457d99a223c4335857d0b1a2924357875b14fa49745b2458d80f219fc2a983170c0614142c9913b075615cc2b8830302620e8c94a858d03a61f342ce457d99a219ac44f8a490dfe202c6358bcf14fa33246528b65056619ec24b86270c4a15f4782489f8c06164c1d5924b00c6227c545c3a515132f742b8489f99a21bfc4058c07199216c444f4a858b62417a536c9670cbe4a7c27b4a5b982631446338a4b881a179a4b3d0b71b020c2a478c0790b96169c2e288f10bde1a8c33586ff1016292c51e896714f1292e351866b0dfe202c82f8ba51796259e306915491e301e415f85cb0b4e19ac4b38a49090e23c45e78a7d056637da4b3c079057e172c158866b24e61a3c3488c6b1496259c2fd8a2f1476131415b8fea94972f3c53e8c07056613146fe49678b4e23c637f880b113f29f482f8bce90cb19ac5454809823633c2158c66b00f20ac436892731a6a32e45ac86a30d5e1d6c165921b05b51246399880885630c5c24883510cd6219469a8bc3197229bc35186ff0d5e1dec405875b05660ac45ac871f859637841a582dd03ce068407085730d8e05b2158c5a720bd0aae15882ab171d0dee1a8871f06f52196248866b00f232e435185ef0dfe202c5e18a6f07560acc2d385c50c461f9e3068cb487571414301831723b20e941d583031761124603c8121027235a424886d124e634d465c87e7024219ac380877710c91f9e33587010eee1f9a248c1391ad2048433584911a6a1c043bb8cb90fce21966158ec319311f9e6258c0b20d2126461f4491827235a4335807918b232e42f786ff0d5e1c04405874f0eee04e42c986030242018c5e18a6f19320acc5ee8c9f092218342f18cb520ae17148eb44918bf6189203cc07903c6292415a909909222b3c5748af50d463d8421b449189220c5c0f1813900f20ad484c84ff10e2141c79a8a4915a21f9c79a8ad1098e21923ddc3170ad221d439fc09f0a35124603c82b515ce1a8c56390991492296a15ac07903c60ad465d8ac50cd6292463684370972324a15ac1e3056a21c4283807909220c5c09c866b149213fc3dd84c70e7e1a8c43287e78342227c0b6473f898e0c5c09c84ff248e2d94165873f11e11eee3358c6b0d461bec86490d31676068490e4491862e078c09c807914923164335835119721a8c37f86fb103e43245ac8967059619dc92a8c170d0e0b6c26482d705b2169c0f38bf910ba15d215ac66b00f2078c18b813909fe12445258a6d15120ad45e68bb70d4612e421b42b580f20c5c0f181390922292c53684ff0cd62a2415a86a30dfe1dec21b84b914be2d1415982cb06961eec85344378dfe1f7c09c84ff062e371429181a10a0e05bc7ce8d3109e90ad603c831703c604e42488a4b14da13fc3358a89251a323c25c84370a0e148c15a8a850fcd10de21b84f49513292c3358c6914ae2eb45448b3895a70cf48654ac58d46333215ac5230fbe1ecc15a4a6d892201e4525866b03c604e427f831714da32dc5e082b30d461bfc37d877b219249145ab4ab188da1092544c6a305960acc37f90a70ef646da542c0e10f02471c0b64a65871e42fa248c31703c604e41a884ff00f219bc35588710a0e1b543668a6514922a1418f8491149219ac52c8c6b251e2eba542c317027215a4186806521b2432a532c317027219ac69a8967178632e453786a305661bfc83f877b063e0d2c86581a1013a21d2248c4c70cd64a1c8958cef01c21d6c76e817102da010c0d084911b6521c609c84ff24a613d21bdc87106f613da0f1c07903c642645018a6515c22b1456e8d0715a529960f18a65159e01e455f8ae92132125c57a92a120f1299603c81e32132299456e8ab1164a2a1456e8a03098e375c5444a85898e280c56e8a84964b280c55a840d0e021ddc9074ab194062b7456684c71bae2a42532cac714062b7452dcd0715a91c7e6aa91d905ae0b6442e41e380f2078c525871f0cd6328c53286fb219249745a64a438596429a38fc66b1946292c3808777199a32ec61e840d2479078e03c81e314921c7c52184c714b61a8c92a919b0cea2cf252dca490cd62d2c53182cb19de1d6c93c4a518d7615e2521ca490cd626d452886fb21924974598471f9ad2312c3358d0718dd078e03c81e30e3e2ac2463c6d70f0a0e6a38fc71f098e125c352866b07ae0c5c52d87010df649548fc87750eee4324410838b094a038407180e7118e2c94090835114860b246d9c68b212e0b6a592c4c7092e41a4344868b20c2496490648c98aa615d2463c38b098e0c5c2ac8a15118e04841a89061212e1a2a463c8c71192131c64f837307361e1436b81e920c1296e352902894870c5c7ff471f964a34d4352866b1486))) (q (q (ReplayFast.packedGroup 6 0x7cc1258c9d186633146438af1093214243359078849701e40f9849f0482334419186670496293453e887514c1092e33386af0eb60d2c1258af703ea37845b2424b8cce20bc3e5840d20b2092c624434b958207d46f08b2c864701e412081f3093e0c8c53341f380f22af40f943498cce1abc3a790570bc615b2191c66719a22b8c0fa86af1aba2d3a0f9c32300f2090466881f30242321c64e86dd0eee1c043358af08647199c0f98121048233441918a6114b6299a191c66719a21bec41790c90f960c8c57186dd15b50c8e0fa8de1169e1b745a341f380f22af403c8241069210b46688bc715e2331453a896f190e32743358509093220bc3e584e709ca103c5af866b0dfe1dec37d90c9056619f47828de11baa0d2c2f281f30646168c12b434980f22bd433383170a0a0904668834910e20c7c185830d0592089c54c81f511d12a663338cd11436298453384990cfa3c142a58a7c90e30c5c2828cd110e22cc43bd8347034205b40708a989663199c37f4add84b601a40b74a99953207d45218a1a9533199c73248718cce33445898bbd177221c45e7434999a20c5c57b8aa1141e2b6c15987cd0dfe1dd43bd8a8902e205b403481a104ae487c1a44a8981c2361c5684a418a9617a23d5c1f1151109660fa825915ba3c3a120c7ab0481222e3558df5245d1eae09c83171532197c598831702722a6432f84ff23960c2c85b82270926290403c84f5083a222c0b680e10f5617bc5a28b3d18c2131425c8bea968b13fc09c84f50812422259ec6a315e219ac6958c608f571eac57b4a419482090609c8317164a197c85b8241166315a44b3424189fe04e412084f4964b13fc09c83171a6e13dc2b4929e948301e45208abd8bde48fa520cabd00f229d45208a99062e04e432f896702720c5c54c865f216e089c953866b09fe49d427a84090f56350c351863d03da23a2591c65f152d2bd62f8923e957b0c5c09c8a990cbe2af44b34ae78d4642a2570c1f51a2e096456ec74f0fe12af609c83171532197c85b8227254e290433584ff24ea13d4204900b0f552906520807915e12abe078807f02e1290603c831709fe136477386671e6a04e454c86510cb6197c24d90b70616259c11386a1053a02a40d7861902de43040348ad11482283c12bc2b304ad2a5e27f8139062e4a9c4b381af24ea2a5a54cc139062e2e7469b841d0ad2146a54bc4f5151711040b74a899bc2212c7874a878d4a1a8c5314a85859607d4540c9411e1d29b635286a31935296e83b86dc9497153433d860d0b1708242c54a4183fa2a045008a9f15322a7410481ef09723e6a51fc7770f991206236851488f311e42404435881a10d2503cb1f147646e45574a03872647e2478c39315451dc620683951dde1ec43db81210ee2479c85b41e5872a079243ac499251521c62a582cb0932334a24fd1b123690eae355922f216e0084012849f03c10dee333918683c718ac2b341dd8546077208dc571009207ea03cc07902362b4203cc11b15d6078c09c811b00f221c493986d10756171434785cb06f521c60f18317027213fc438856914da21c403c84ff0d560c5c6c181390ad2146c04f81bb10e91f3635191fa8e3f19cc78a85e68afb16fc15b8f488563373c31341e383c6046c57b41e383c6046c57141e383c6046c57541e3856215f41d285930c06078c18b85cb23b215c40318bdc8afb046c568811b0cd2125c560929d20f110de35d913285630ac40f1435188c6109a15ac7070f190ac608d8351056a171408d82b124e61a3c5758ad106f70afc3098af7141e2acc5508af3098a0acc306900285630ad42e285a702362bac2438a49057e184c50382b1152e2ad455e866906f50ad608d8aeb02362b4415a86030a0a0c0c3e6838b023610dc571456d8566397221bc437098a492c8fc443782362aca15ac2b502362b0215ac11b15d62b8c158cad1085a280c15a82b1155d0d46368927315d62b045018ae315662b4415ac4c520c50ac6206849722162aca08dc317056a046c21b86d124e60ac409c8351113e2a221a8c6530af90ac62b682b5023610dc158871f113e3344368927311e20484524835091e3334433588f1147e313441787cb150d23c66528a491e7e301a38fccd10ada0ac433585f3105e1abc3e5875b0e3e103482c8a6124ba2d1a2b6c2b5023610dc36892730ada30ea44fc4d905e21a6a2b6c6d124e615b4312c67f0afb0bc43fb456d99a2292433586af0eb6304c2be866b092e481a21bc07902361b4493982b10cd60c5c35585a70b961714243862509fe360c2b6889f149223c435186ff101610dc878862091e329244788e43180e0e3c63548f1886e35c41578a54913f19ac5248c3b0d46304c21bc6ff101610dc31084c51e2d189636892730b9617142d38317149219ac66886ff1016189431386210c1a1eee1578a788c4b19ac66886ff10161b4463586211e2e131417886ff10163dcc6e243518cd61abc3ad831706a22a2416490a705b603840f385730aea1b1c76e858d808605c22beca4124ba2c8a1bdc6a32129046e03c831711e215f427f813910e215a41d589670cbe194c27b806706f61aec3dd861d023619122beccd111e20ac4335857d113e163452486af0eb6189438fcb4f24ba299a312c5530cd6334452487010eee1abc3ad86ff0ef60c5c312840d0f8e) (ReplayFast.packedGroup 6 0x139618b81310ad10d26666834900f21b4c0e1896f0a06324c636849516962a246044349999a324c636849514fe2f44562896f0cce01e428182b309ca329c3e686ff0eea1ddc3bd84a501c2296c09084e9069207d457c44e580f2140c18b8139061642dc113829d15ea14440d98d7302de10240348f69199d0b0e5338bbd05661b3c28184d32176149c0c881c10a3a02ac23a82c32006183465083ab8cfe2cf2123c07909ca137412381c3075604c4273c6cf0a06361426b851d08f615121d5c07903861b3c18b85030d56452c0b7844709ae1512123c4e5157a091c03c8c6b0756280c6034247957a091c27243ab892e13743678503062e11fc85d85270a0e06444b3851d0242055c23684e70896214c3e74247952e125c352807916960eac33f8503048e28f4452c1bd0a4d091e3338247180a2f2c29382b3110b068477543ab952e125c26e866d00f2140c18b83ab024204c44428497169628fc51e48858d9e140c269847f2176149c322851d02ae169c2368885114928fe24b8b4b0d9e199c5a290bb0a0e28fa5a5c3930b6e22925a2c4970d4a199c5d287cd0eee13a41a481f515652cf636784d3166317243224a978d4a2a5c33f8a59048e319a54bc4dd0cda0c5c1d581210d4a199c52c8baf18921f3424c877709d207bc1a444e589ca0ccc54b8ca48a4f1b3c2698526952f2a5c5334b258d9e135c6bd4a978cce16e48f88ae286670c5c09c830b06620ccc57a44e580f20c5c28186ab22962a5c55e8ca50a9601e435583170a06452c54b8cd10cce2b8c27286fa95eb0c5c95380790272431c056841d0a1e35ca3f1c6670fc52bb61c98bd6822b04542a24add98d2480c61c4a3f947e139a0f2cc7303ca309254cc31700f2140c355860922952a2623f841094b70c5c185926d02d9092e24b9210848f16a4306824683e7120c23d80ac80f32a24125807914b607cc65691bf18a52a26125807914b632ac3518a690bea07cc6568ae520e631da52dc24b03e601e452d8cc3151213046414a8980f207cc1258a5b198629c45ae8aed03da35b252dc0790496296c54486a3157a48aa544d1bf2291298e5a591cf14c525063338cef0eb60b6c0fa8a87128110e692185628497092c21c8cb88ab719dc2ad443984962a2452d85f10d46199c62c8a6f0df643243cd84389513092c5754941a4aa28622b2c9410ac91f8e0fa82cb0fc5092e52d807915122bd41258cd1153229f4557cb6524662bda54cccd1098e19942a58a990b7647c49518a929533299c24b8aae849701e457a8a5b1512131c332824b14f729ec53e424b964a124c03c8af514b6131c351854b1532092c557c665141e21c450d424b8cca47c40f78a9b04952a662dd8a5a9513296c03c8c6b15a216ec90a4a7b914e2bda52dc1f300f2331c0f98a7f03e625bc3338ac50d5e1d6c520caf923862d9a4b7c5ff0be229ea21cc6670bfe07d48dd84390c6523a62ff86670dfe202c2da905c917b131c33386330dfe47e42af9120914f07d431948858716112a3c1c7830de1091e2ff86670dfe20bc8c3880b0e82188c1238a408ab7199c16586e305f6156c40e82db0abe1a1243ac2cb22b521c633b8d26900347dc37d47f78cce448a125c68520e23c3a0f9c24b03e601e45a88c53049607cc03c8a69195617d435186690df6432492e8ae4864b199c192424b83e632e4125854b0d4607cc3fb47fda4d60b6a3fbc667193229bc5ac8c7f15d607d416584990fc719f43f18de08d4301fc77b456d80ce02b21a5c4ff02720c5c20f8aaf2525092e27f81390a9617c4351866703e619b403c831704961b444588b250c12124c32d865f218a4a9c18590b706660cc411386a1015a10746b9847508e245ec3f38a4116b231fc57585e50ff9092e09c8317164a197c953830b216e0a745698139062e2c9432f90b7044e4a9c27f824b03e617c40d7927502de13d40348409199e20043a7889114dd092e57581f380f2092c0f98cd1190e32746628a7515e214242fa866b0fba31820f9c24b03e61b443368079062e04e427f8b251162124c32d865f157a1824953830b0f4a42dc91790c506661a845f4841d1ae611d4238917b198a2bc45af8cc10d4619ac879424b869607cc03c824b062e33443338abd0ada32946488c6b0f4714243ee456d8cce1bf40b5882f0f961bec368854b0ada139417881bb06da0aa43d184971bb241e409087dd14c2307c0fa850515b91f7637f87df0972148a3d1cc49167612642f2c2cb0cfa1e8a2b6c54b0cce1bf437d874509ca14245308c4923e2229c2d3889f17e1139663a8b4f18a20b2c33e915c84970d2c0f98079164a124c328865b0cbe0c5c09c90b70d420c2c19987a50cda1b4427f88b10bda199c30490c51b8610746b9850708ea11c48bd84e514fa32445b28c6b199207d4165867d0972092c2a49075180e13646d644e58cce1a8c33686d1116217b418b86fb0f6a0bc40dd850d0fee05b425b85a701c2129490a434b8cce07cc18b8f3515b62bdc54985f106962b8c94e8499105e1bec83c87cb0f6a2b0436e850503762a24207c12102d90d2e56d867d15ee152c2f888bf117a3cd4333831709ba04e459284930cbe42dc9178ad1044e072425c8e15211220bc83a8395071a0e5c3a082d514821b7c22d879f08250c8e2dc8884849713143ee424183e2283a0f9c24100f2)) (q (ReplayFast.packedGroup 6 0x31be235837f07a914c614c92090a6131a61bc8ab0989f118429142ef809601341774c4b8546084a61cc31309e613dc236837903664a5a21ccc390c5e10e261ccd470d0d21c63358870984b1aec74047d78cb613cc27b83871561142e2858129223e1f5a60bc049112d302e21e8d7c963712e458d909d12bd2fb62c385812031059611a807882c705940b14be986e600d40084bdd8d3e123a5edc3d5004a08425ebc187095e21d25e6c45d12252f06387870701d92ec6061819d224d2eb622b8375078120ae1f2882a973b033c0bb8128972303646b34b6f810e006421247f3830e1fca5a6c37107b212841cc4b4b8802030c296848896732ce43bd4b4583e2250a59ec45f078e03340c28791216203e23e3c5f90f8d202627f8139062e202259cc76316452c9607288b496470b3417e44b5892a12d258ccfbf09663f1a58ac6a7059a1b8a176c2d106420bb257acd4f103d06d636881b495db00ac75844e78106139a56fc607213d20c60ce883095bb1b3c6c24ad381622dba23dc4ff08f5285e3028a1690a71aac42945db8d46176a566c04d1b392abe0259102889b012c718444b889a1b1c2254a9982f221d254bc03b21ad2a4615d82b901590ac61588e269517232c1384a858bde17e461c4a8380ee43d253dc06100ce1142531c06300ce13da530cc91197214246524a5b8ca2194c06f4477862e0284051833d08ed290605b8088947f0c6c0e18b60946f10a40074a178aae07dc2b947cd8f9a2f4212ac22d04a9284e35386a31741282e35286a71721281e0318065216d280e35f817287f33f541fc8f9e912f019c44b496f833a0c2a4a0ca1709e923ae1908a9288f704dc23d48e98d9a464c0b748a78a3613d208dc65d03ae046a452c19519ad225e1bc802690eb033407c429d853a090a118c5e30461214e01280210d52335c88380a90fef48b400744718cd642621e7c471079d1f8e2598d888f9b2e8c1908b66893f13fc24e8137093e2ac427b449f89fe127c2798425026e42b2125c24b2416313a099c13309e51dc6300825a8c1307b410f45e583da1bba244c4670911162609981af02d915b60b98171035e335a2b4c11302d1150e04182508a4f19ac67540d78a06452a06ac0d501ae1982274c4d90c8906e60dc8fd889cf141458b449f89fe13c2241c07702dd11ee24e84f2888317e46b84349a44a1a1a199c66519e909662fc8e3684af067419e41f5856e20320d9c331112d045608a84b7036601e428186d3038614fc272854508f6120c18b851d0272095c0b7864b00fe111c47541b383ea045455e8259036629f433386a30a9629645078a1b14ce19dc43a41b3896e01e40de81b284b307d408a8abd096e01e40de81b304b23344557425986660d242da84c915662a1459041b380f2140c18b86ab027205bc0d98447087a09646b986490a550cce03c8683096e11fc0d98332869316ec24f433380f2140c0de8a890d7611fc2a184e5062e38bc28e80ab08da2b4c84d84491b42056c179908a864b2fb45f084c3188907d655e8333064906ce03c8503062e04e40d989670cbe07d20d9c079062e15a40d9853c866701e436783170a061aac8a58d85037a13942738b2308810b2672382da84b304e427b424788de15b208acabd069201e412386d30386045428183170d56179492385b50d0a207c3d987610592197c32586cd0c1211043b88497094a038412c42c9a48e16d412b8cd119cd096636981c30a0605b40b981211cee13a212bc1390666095a123c11504b20d241648abd048e1dc44a086a50b12282a123c64b00f2140c18b86ab048e182429386cc86930d2408a4777852e0cf22c4c6670bfe375c2c4477194c62b7a2f2cacd14aa473c59b425984b2045466887f68b13229c54843498d461fda12cc317022a04e485b8227069201a455e82590b12199c53d45898b6a1a8c4748a610cea339a12ccbcf0b6a2a8412c8a3286971a8c63541e5872a2bb208ac11503ca0d2a293c0790da6197c2818317027234dc27b85110a1e14d4033842502de2b4c00c809d011113a628186cd088e224a220c31702722a2c27b434b92de0c9656286670df643245208a7e848f197c03c850303eb04e427b80670695079654c81e500f20c5c28186ab229617b41618c6b09d233446528497048d079603c8653164a01e418b85030d56452c2f682c90a4e11040f282c30b1217940fa86a305920c92161c5031149079657182c314ce07d40f281f50d46486458c45e5892e152c351866723f21bec1c98a370bca284a2c4c4970a961a8c3338a03154e334c541452780f20c5c28186ab229617b432984e914b2314456886cf093e169c32284d30b6e149a2b2c60d0b11149e2a586a317b62c5424c87e289d301e4220c3170a061aac8a5865f027213dc2208e2c893f2b445428b3a869301e428183171c59091e3338e150726281a0f2c3930ac904561238a99069204546668317194e1dc461e411580f2091c24f8a9903ca1b4c0e183170a0604e408a4349848e127c54c81e5158a199c6238c691822152c12b81210272313c12590690f9e2ce42f28ace84af01e436981c30a060c5c08ad22f216e4a6c0b78017017635ac08a836c83cb2b1418b8c6d04ae07941258ac5187a1dc456e4257862e04e485b8227158a199c03c8503037a05bc0348a7f04ae2f42123c2470691) (q (ReplayFast.packedGroup 6 0x13f427a47a3821e24f4087897b0d4621b44b18669129a213c3d144f992f6029400f83d5125a17cc3518963014a0264033801f00c612343df895709f213d41e6894d09261b1c25c8e1507160e54423896c8f7f019c20690490a1225323d4c10f12f624f443685070d46258c334884f0fba25321adc0a50142019c03188a6821f01ac052801f021e0f5219dc06100ca1aec35f8278821f029400f806b079a169c44f87a90cfe21b405280a30142026403380610036018c2d384d90c8a1664697833b0a361af435f8e7b09ea1efc2ce8553021e15b40e385b906b5043e030801b0026018c079810f02dd1ea6697806b0b4e226c052801f0d7e13643d4489b8cfe0294051801f00ca007403190b70cba0834860486d80d6029400f8983079a0eac1ea48618c0e41f242ac6530cba166a427c5ef12f513a62fd8dd48607180c18183a514f5048e0a68eca80d7169c477806b01460264009805502460b1219ec7531bc1048e2d3889f10a901ae2d3812300d5077e6f18d468247028c05080990026015419e889f130501ae43088dd0b4e01ac47988f70132018403288df0642235c44d860504e209dc46081e705ca0c74274886d03be213c091895c91af0c844bf806511ad23de03080650d761afc13b88df113625fc19088d78566235a479c5a711ee0194031830d1c1a1b2435f88f280d701ac48448f38132004c00e805509b207ec6b048dd80d62374481406b80c201946ec806b0c0a0c6413b48dd91ba19bc2d3834112ea23cc190893692eb0284052809901461efc780806500c60c4470682f30cbe194c67e8d72926f0d0405080a50132028c3df85a711de25d41798d8091df026405080a501461efc30c859e91af08b47eb4861926e36521adc06100c605a446b886106b623ba4b9ce910abe3a7249bc0a50146028404c87bf12f2169c49b8972909f019c0318651109e13ec27b49798cfe25ce4bc85a912e524de05280a3126d3ac60a581a69cbb0294050851a9bb301940318dd89c1b0194031831506193766189830c8f5b1eb48e888d49b2b16e44b64d2f814a028c30c4c478c0634ba61fc6030ae12d3635185f30dfd1eae2f887aa95df16ec6ec4ad5862a2b5411b8bf695ab009c09d9296957f19bc72e4aa784be454a3ffc7ff159d281e32586c50d8201940308a0704ee01aa478c8f115711ffe1ca8abe845f08bc33687ff15aa2b0a3ffcb4d0ffe1284337866d154e32140f8866f0cda394c6424aa7845e131c61f47ff8cde19b43ff8c4693bf48a42ce49c583e2317a3ffcc410ffe10e2117c22f037a277c0e28aa7169a19b417989c51b2a2cba56cc6771c1a37824e2c22f037a277c5538b4d094213240728aef13892a9e11781c5169a19b41798ac315b212842648aa715df383c1fe8e2895ab3d8456a4ae595de07bc5064a0995ca07bc50448138092204c1d84a6983e207b45344e7783e2394a72ec26703f9393631e82da9b2b19dc343881f0ea61ffc6f0422f969a08bc2508d951c9243847394d95845e12846c583fd080639026c5c66f0cda175266ec14f0c2908be11787ff8cde31040f88ac2845f2d346c5822f1b62367c0848d29019a2a6438787070ffe232c671802b029e03aa3ffc4031b4d08be5a68d4107ae1ffc71481091a9a033454c870f0e2e1c0c38387951ce643841f78e491cae0dc411783c48fff3504337803b040207540e481fd06d633743ff4d418cde00ec10081d503fa1b1436088cb071209da3ffc3fd0ffe042470c49318f161f0a3ffc931126639047268d4100660dc406687ff1af9362e6ca8d7506d6362a66ec6c50d820fcc66e88cb04ed314e3378c5303e22b1a729c5f70ace1fc43ad8c57215510e62fb84389c97070c29f4e478de635925bbcd8b0a4239b2221c44316ed35760c28874987f19bc3368663187e31f463b84a10bee357463d49df8cda277a573c5f115cd277e56c866d188e03944ef43ff81c21b0c362866d25220ffc49e4b4d8cde19b42df85b9190908be33684a100660dc41ce8b4d1d9a311c2a485fd0ce608ba721c033169919ee25884af1ca5162e33d858a8c13462c30447338e661d42718c0d31acd38be190905b068a089c8d14e2d86421a9c83f4d519aa242326fbc40d085240ea6fac237061d37660f884389baf1a9437d4dcf8c0a15ca4b7c19712dd15962d885649b8b1b1c364816e9b67009400e8017062e2fda4c7c0cd02f2263a520c037148136b60208d6a9b3b1fdc1bc800e9a5b131c6964d858cee389a69ac47522a1345e6c28d171a69362630185789b0b053c69a4d83829e052475a4d81a00a160c7dd4d7d89622a62176c67b04120bb26bdc46507a535ce6b98fb11fda085c7e44d739ae6087410c8fb89ae73e8c10d8f989abb16d45734d479a8e3a7a6a1cd431d2535564078d4f803201526a3cf1b02963c426a1cf0902963c4a69acecf02923aea693c02301fd270e1ec84a11385345e0a68f5a997f16fc65f4d0783da07bc5774cfd8076429265fc5b90b6632fa67ac5fb1ae120d6058814f1aca20d40d647bf8f7e02b2678c0d101f1083e18d816e83b7076c2c8820e99df137409f4ceb85ce03ea17ec09b0152122a168c2d105f9339e870854499a700ec10081fb199f18142b84cc38186100c24788cb090e118c2284cb78d9e1512651c5530b8a15ca647c1db05360832639c0c119f9) (ReplayFast.packedGroup 6 0x17402f8e951d4211bc121813b08550ab622e87e2825b0ab474d801b0f5a3a5c09680070e6a0cd47558121004600548ff833e855b1eb474b88d51d2624f474582e705591eb619a8eab0036001c14c8735015a03247514735866a2574755433f867e4a4c4c842ad825a351c557801b000e11544c1412d9a8e0cd475588d51d2624f4745817f0e423a7c065802301560a9414f8e9b1d2a0b9c17c82ad155e04b422b89e2866b23547498203066a02ac3908e9f11aa3a4c2c3893d1d1605fc065800705260a5c74a8e9b03a234a417c82e711a612c43d78ea71d4a1cd488f8ea3143e04b219ac7211d3e23547498587127a3a2c065801b000e33640578d4716e202b47518e9705ce119c2318e9b1d323a9c750834d066a1eb266cc8d51d26080c49e8e8b11aa3a4c66c8e9905ce174c74d4cd98e423a7c22f8aae96e31c8474f893d1d16032c00d8007015e02b4751846708c63a9c5b88ea091ab23545f5c0210421235601084171d362fac754859111a92abe49e8e8b00b605fc065828f155d23563908e9f1d56117c49e8e8b02fe016c025828f0196008c01080071ade3a5c6a3820d191e46940558e95223e0be409684dd08563a8446a851d1d4d2fae49e87210242169c5f582a30bbd2fae52d88550b36196c06f4acd927a3a2c00d8007107a032474d922905ce3a4a390c7210e7311947514721804634541e643298e722332156c721025646cc0e882e70f720ab419449e389ba10ac750498399d602b24b9c01b000e02bc056895d88d23a8a147c27d004208347498ea3051e3aac003846917d5234e14784b30b0e234a487c2991959174e06091ac86b3100c06480071a2e08c4755805500320d6474985d3101e3a7a2e9c9791d1e06d4753817d127a3a2c25989e286b30324201897484630a648ab420b842e086c748836b1d51080e4b18e9683970a2c11841b592ba030c2338007036a3aa403580ad0406082c15181ca84173a5c754861f1d55080e23380c3000e3aa40359229039705d474941b58186119c0da8e9f12f23a3c00381cb1d2e345c0569229107a0a647498e9b1d5605ec49e8e8b0962278a0e5d0e106d6030c23381b51d3e001c74e837107b2072c7508067015a3a640ed89791d1e02d474881091d1605e4258820308be3aac15191e4840711341e041cb836a3a7c74e83d903b625e474780b500be115c74c81091d1605e4258889e836b3a8c41180c31a9d05d610c821b1d220e2474b40fb8dce2332003cea312e63a4c04d89791d1e001c75482191d323a4408e82e502123a941f781751d163a7c3c890b112e63a4c07d89831a9105d60038ea912e63a4c1eb840107de0fdc7528e9f1d3a160c7a384ad0962082c753414584363a4a003c9791d1e25cc7498cdb19b2051474b8281016a001a0a2c4030152026c05382c1136e123c10182fc800f100c4b98e93028a3a9c0e5817500b6001c7468193032a3a2c74d8d9505ce06d20a2c1450417066c7454145832e3a340ce8e9b12e63a4c1738145036b1ce40da41cb88ba243c74f41b592e63a4c1b58e910396100c053820b042e15ec74c8e9706b226dc0da85d282eb25cc749804d02ea2e3c858893d1d162b34753819d032e3a6c0a28e8c959b25e474789731d2636546dc81951d3636045664d9582ea03e46c0c4af12b9243e23084591d563a841bf890e83c307841214d4985ce3a6a6a3c0b51a7725e4747498382ea06640ca819d1d1636e47698ea692e725cc4c143c78e2e1e541e34973814e083400b809b00aa25cc68ac3ef1d4525ce74f80a7041a005c04d805503a6084c68a8ea91d32047475284b11d4643844b988c9190d34be12e82c092af066407f493987de353c843471984323a42308c57b1d460a6c74a82951d2e0a8c755804b04fa02ac04e8df318a61c6488086110c3e178c7548ea10b2e3a7c1e383c907ae0dc44ab848a8e6f061402582e70012442489c87370016082a004c007001224e2694c27d052a0a5c7498e9b03a20b9c469c20b0e72234a675c0c31d45278e8708e9d018601541728d291d223a7c10b89371d323a5c3c889e3216233ac74d4d298032420c7514d17802602640358ea900aa34562018ea2995b03040564c5380ba0a248844beb85020a1c74b923b1d292e2e1bf9082930724f474541db84fa09fc14082851d2a3a4c0ed8eaa92ff3a4410e8e9692f70f3404f805492f3045c74c4975a3c601524b6c36b0c3e3aa24b1c21b042e3aa4748836b1d452576752811d1d31255e21d8e9c929b0c5c77b493d82123a6249bc58706e2117c1e445dd9a2e1772496cbcb173e0c845b1490996be2f1c1908b9a826713fc09949039b5634a46d188f31a0523de1b88da881f705e425880fa91e712c411748ef808e03ca46fc22f114f19b446f88a70972130456748a791be19b44538c5291bf19bc33688df18a612f40f88cac91bf19bc33684b90982271246ec4b1095a352246bc4af045d19ee69d8e511a2a19ec11748c1897a2faa453c4bd15d1227e6da844d113700341e0486d89ae191228cc51906b602b2427c55f17bd1f7659d8b8306422eba37ccb8b168e0c845dc412781a21bd437886f7221a01cc38886f923d2049a3dfc0c10f5300f402a47a3802e00941d843338cea0cca27cc495097a1292087c0e5214d01ae2df810f10da01ac0338063127a1ea427c87a312ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11de0a48b9c803f007c23b4443832643ea05ec0bd0885345e83d85d485f719a417d46298d4a18a2540c5f1150118ce3358632917b1a9445e4d158cd2467224fc015093d2b862ff8ae0912317fc4484477802611da544c5011511162627f858899ff0ecc67f844e817302e47784cf181623ac247bc17f19e10f6e1ed88f699d71404301847f074a112266dc2a1042533661ca84c71aa132b687e868a98a7125468c477f83461dfa5f5c2a90c4d174e2a4833f0b5218ac2e94ba580f22dc630388d8959b199437f42338cfe446c44082331c012abe2e488488a37423c233809b0a352aae2fc86209547154c44092210b35115636985030636364c22a4a4b9ba61a1a50fc5032199103e070840e9407140c72547c589921f124f1c6071a11260e2fd86fa92c319bc4b0497f8b9249924bccccb0c1a33324b9c4fd0c06107c1d1845092db11a42474963975e03944e0495d80da41b412d493d991e084c1508308927316cc525493783e247746f542f99f6e0be47dd49318cd234aa487c67711ab19946bb456383e219ac37e86af0e8a1d6c726856291a71304730433f89720cfa466c3fb075922de0bc81a685930b3416448b18d46439a2d5c5911895116e1d28d88828716ac3399134827b04f40a1819709e1082e22d820a8fe72aac3f1caa3072a2a923e1c45309fa10ac22547af8da622c23c7c4cd0f861e3c3c587310782025404881a68f5b117429084ad078224c4266479386422e9239cc4591b991cde0548de88e6b05bc01f816c8e4301140208170831307440c487b88ac31bec31a85608e3315c42aa91748dcf17f42f98cc48c23034c09f45df807e021a101cf190405032e321864d0195052e01780b10296371c09445d98cd641fa110c5bf1c4e465411045d3872a3c2a2d7c31d02d9167e2fb8aee8b2f39bc184454388c610f4213452f8d761b241b245158bee32ba275c6cb06cd1156369831b1a791136303848a883334d41a9425384a60b6e17482da878718142bb4383897a0cfa1acc0ef12690cfe24a839509450cd60ce851a8653181c03c429b8c0e150a0dac0b503690a3e18d836884631af4501420b86e63722101c5af09d5076e21f8df882eb027410641458a5a423a065c607115500266478d5f04f1001e00381751d2d001e67580091d56032c754806b000e3a8c234814482eb002475580cb1d5201ac003801b1d45051605682a3028900260658ea9001215ec2bf8e9f1d4604ee06189388013032c75480091d261c64751813b1d3e117c0658ea921c23a741ed837107861e4c37380091d2605d44b68e97127a3a6474582e71d360a5c2e941758186032c75488cd0436086474a8e971d220a4c69740098012032c7548f631eba25fa004c13b1d3e117c0658ea91d46438474e83db06e20f0c880804f0c1625e47478009000e167c0ba80ff1d16357c64790eb02f23a5c74a8e9b1a8e314a0bac60b019604ec2cf8c8f02e906d6142910882eb032c7548ea321c23a4409d8e9f08be3a741ed837107861e3489780c300d6001c74a897f039a48a414a84631d420b0412281ca82771ce40658ea900d6002409d8e97043608747498e910076074c01383770706334a09dc0cb1d5201ac00380c124523a4c68a8174825b0fcc2cb80fd9b4a0f4a065cea301960d6474b40cb8196100c0618d548197076c6a385a701963aac201893d1d1625e474781b51d4e11840bc8e9f103212cc00b803d089a3a7449b83711d2617641e440fb88de243a065c0c301963a5c7548469000e03ec1058e9281f70a8c2c888b681970d6475440af89161404247401b819208c2004c0230e423a7c0968e8d0012115422e845706523a9a004cd3b01f6006c755813b00123a9c0578335127a3a2c14780cb02f236d200dc0091d4e03ec0578335127a3a2c14780cb0036001c07e8e9704063a3c0bc8cad08da3a8402f8db4840703ec0048ea701fa3a5c19a893d1d160a6c74980af051e1c8474f8587067d03f614d89631d2503ee19a829b1d261c8474f893d1d160a3c07d84191d56161c39b8e9b052e080a07dc0ab066a0a6c74980091d4e1c8474f893d1d16032c0468d471d463a5c5668299052603f47558e950e2a161c07d4419866a0a6c749893d1d160a3c06582a5053e3a6c74a818505ce498a19ac93d1d163a643908e9f0962047475242f788da0bda194cea105ef13b4215429b80123a9c3908e9f127a3a2c025828f000e177c055829b05420a541518e951d363a5c755805d030a351c8fe809706520bdc7478335096214542978ea4866b2fac49e8e8b0bbe0a5474b8d4705423a6c0c2861085ef177c0048ea705363a541518eab00ba0a3c14a8e971a8e24f4745804b05423a6c0c291fd012e0ca43c3872d0156001c1a1818505ee1452194c12d1d1a1c8474f84dd09da106475040af8036001c05780ad08ce3a8a004c02100123a4c20b8e9b00123a4c6b78e971a8e24f474581870e423a7c2598021042218441064009927a3a2c00482e70e6a3a6a004c9631d2e1c8474f83351d56161c194893d1d16061c259828f01962dc400491388e6b258c74b87211d3e0cd475585870652174c74c43298e423a7c49e8e8b01960a4c14b8e951d360b9c19487f2867f1cdc74d8e99069a343219ac9631d2e24f474581870e423a7c259828f01960a644b98db5027704b474680230042) (ReplayFast.packedGroup 6 0x10402281729103154c440837724ed291e2fd85f9148d363628186d3218533ae30288aa94ef17bc2fd8a76986b17bc2fc8c3497df1a8c6644aa3874a11fc67590b9080d0fd61b38d8d0a7d0f9646483e507ea380436386bb119215145f7854087cb380436386bb1192151429f83e515453ac604e80ab09192fbe5c68aa29707131c5f74b7d8d4e2e0a5bdcb7b09822df2755c3e901b22202624cc590982312208dc65d023615ca0e3c09f0152071a654d1611735320627d86cc98b732046548d8718b52e5e3538b969cdf047c01c91648e7f026c39f4043808605ca214c4f10d8619821d3c429074e02048ba4dcd84e639bc13b495d802a01f46e646018c022572754c5f91bad3a9e3518cc4972f1a8c5cb42df892a039416f84a497ef06cc5fb4bdf81c222d457b48c191822f7a752c5010a893a8e18e8ea1810614140b74e958b3e2aca147c6d303860a3a193c6d3064d11560e18d2508aa280a5b4c5051d291e4e7508b051d421e4c5b44ea196ea0c845904e638cce398a74fc549126d3a76779901d085e403a74dccd7041d3a666f088b503ce038449a92131d193a4618e8e909d2f19d446a47f58ff61fd24a3c1a3128d221637d90c91bc222d40f380e11d1a24d415488849187278c08a437b83ce0dea17ec0a905fa230a1a2c345044e0aa443446319c2a18c4913462f8c0e45b2126c39510aa18bc318824d1e153a5618e808309ce05c4204926e9d2717dc5f18d9a9d23181c041827897fb131c7c74be789c22f9a5f1c6a3180d07965f181e517f9352e18b8d4a9ba316cc1048dd09a6f3e8469b8237078d031606290908acb15342b241ada02e3f142c3902c83531b4c18d912c811b06b404681a89d1f0e4c2a490d50c5718ac7ac42fb892a0bea726c60d15ed1fa63f487531c9a37aa746c31d0106181c13d4cd9863a181406b48558bfa3362310c67f0a19120e2f7860d0c4106fe0df84828b1b011c2c641dd8cba194c32c865f0b42077442a4d2f9f461a547d34cf1874a30fa528cd1505ba18e431f91168c4724e424886228aeb172c52885cb0c8a193c2ba4c5d8aae074c2b94ab99dee1414364845294d300e402a49f193e246a462e4a0994d228223f9c7f315920e3c55c4cd3a53a2baa5fdcb3d1c512ede77980b31fd125ee77a814f1f1905d64bd801702e92cf62dc8bfa82eb083405583cc81b3074c01d80d902e92c2e02c805f1d810c461888cd694b7017402d8f6c913f0c5418447a18b7230c2156c67519e1088602d82ac81b33d7411080d88ad712843d6422184423d721cec4a100660e72110c03b04410f1e24e83c687f706f428185ae878f126c01340d981b2074c01d82010aa6334a110c1d30f4103667ae81d31d160fa40e983fd041a0a8c110806b0ad621742cd83c707fa03640888b0a81b30ff406c8a5a878f0ff411083fb21c2074c08390eb02120f1c6af820d01ee0a8c44f8d2f200e0d0c7f4489f8b7e2f421e3c69d1eb90bde258901481b30f5c87082f701b23c1c1f48f3107f63ccc25881d3191e357c10690eb1e463c9413e82a31e5a017479c818508be227c05a8f1f022e3c9a17bc22105ee43841e381171617074c11090e11abe083415190270c3e3fa21e3c1d31abe08341518d2e85ef036411083fb07d243841eb81d3191e357c1068f5d04fa0a8c2bd83c70c3e3d547ef904f208a033402e84b11dc6117422b905320960de417b43c79e963fe47fb8ffd1afa12c41e340d9844201ac0e9803b01b10886870822116163d4a06cc0d91d192c2e87081092049088611083fb07d243841eb81d3161608348758f5d05462cf47c9811720312cf62bd8f37209a40dc82a84b116790f1e22f83c6961705e411083fb07d243840e98f37209a410c06684b1191e357c1068fdd1ff609f4151805d016a36d422f905484433a3c08683fb07d243840f382051abe43ac7ae8103022203dc4bf8f53203240dc7fd8221096240aa110c343176e2c2c1104e8f821a04447c64e8d90ba0802745c03b04013a264db80ab1b9139ee2a281910a75106620c800e91df3d0c47785769cdf01041004e4b8d4e2e8a0efc3bf03bd165e33580e51cc90c462cb83109c7301947c04d3b813602a424749bb9a7626ea6fccf650d0937ce18983089bd305f40c38f4082eb05d402a424183de09026f1c0ef02d12fb68198bed1f91376656d84bd15a1375627d850f09e9374e19b90069b9b05a40b984ff11493726064848e9b8f34a491c8bac9b73462c1124da9832e11b48688023245936962fb8d9a859307c42dc82c89b4717e4417434782420d1a6cdc5b90ac536560598db49b273a2476b49a1864226841764ae78cce2b9a6c4c6651c71330e8708cc29b03171c7004d779f5e3fac10b8fc49673154c1e1434796720d1a6b7c2f3023d0ce636586bf08ca0ce26a8c5ef15ed351e6a387309a9f2a544dd80e5170535264d980e51675351e88688f69a7734ec4e048eb91d62a5269ec2b717a10b4619082d09a770c844d94d2f9f12187c7ca4a81859a07c45404c0f8bde303a146c28d05123eda16fce8905bd34ae63091bd13e933c633b8b46893f05dc67842558bea0952010c021093d2a0e18d8a82822b156408a4d2988ae366a68cc0c912d9280e3698a02819714040654975818225d207dc06701f5254606489509817118c6054bcd88de47fa5cec4ad1799)) (q (ReplayFast.packedGroup 6 0x17e431346eb8dd62bda319c5c7119117d652486650d16207c2fa863314322d3450a45f593fe17d457b4c558cee437492e463383da18ca627c4c90696243c59d4c4d91962bfc1384c318d9609ea617c197015917a67d58fbb042e3f8a2c5cb69181e17a459b858b18c530a65cb8a1a98231b4c5144b958bde49ea277c9b709de0a6a5c4c11719cd28c615b8a30970b17ec5c24b81972a2e0425c8b8897bf16e462f42c780820b1a5e0c497102919ce7c7867311a91fd620687f494630abc5184b998b722e624b5c1ef12d51fd62f387f512712e5e6c291e112712e4e15c835d20ce15125c3d14118bd2e161578a4a970717bc7d241e594da07925bfcc8b18ca12e46594b7b992212f46354b3596f612f42638b848ce719cc33b8b3493ab0c240ca90b6937712ec4ea433986720f4a0e3c6cb0d92114c2288d3b01861b82063c1c7018d1e4e8c0845083bf26ec3c986f903be24b2530c0ab22e122f645e860d14c12476354891c96d343c463548bd917a32d2536ca6d18be0e3c1c98c3094db0e441c98c1094531aa4640496b8cce460a4a4c979206124a68cc8c9c924b183466048bd9942142464648719976329c2848c928c631ad435486b3001e36743184771a4463722173cf4d200e0b9c7e1406d80da1dc242ac0cd178221d21d8c023076118863688620905320a42c08583203520a67df857f1f951c2e00c83d08d5b463420b83688c63114c213457da28e34ec876848e8abb1714424453d9a6a457c29e455b821a393a292c39303c64352260c36d06ce49a414b8a28894f1aa427f8960872f04dc013438d8bf22ca2199c5fb11a903fe19980ff16c90e0e2f784c91f1d0cce2df86a30bde3c12192c2af04a90bb6156868685a33b747c740ff9d762bdc2df8ad903da3aec57b82cb0b7e19dc07f8e5b05a2264c0728a5485a33aec57b80ff05a219dc2df82ed0d0e207c40e87530eba129c33b85bf0596396c07081bd12423344925890e85db28bc169c677115d0b461688ebb01fe2bdc33b85bf0d0e207c3a9881d0eba129c92e8a2e85a33aec07f8af70cee16fc343881f0ea601e492e8a6b132646ac52a40ff81fe3aec33b85bf15ee0b2c72d918513f50936465827a81ff3aec33b85bf16d21a1c40f88290ea61e0407f8e9915ed03fe75d8c3b0bf2093475d8b690cee16fc343881f0ea62f7c1fd86770b7e1a1c40f876302420b4475d875317be1ecc41086830cca03fc1928dd705a618c4487838f17c50b4e5bf81391899093675d8b690cee16fc343881f0ea62f7c4138779098209341698c2912522e0c17686a50d4e0e0c61142d38bf20b4a176c6050cee16fc343881f0ea62f7c4148781104e1de43d98763063a131c57b8ad903ce38bc43882ed170e31c44a4852485db1254385895e85a7130412686050cee2da42df8687103a1d7440f87b31d760b4c63d8a65097a257c5fa838b108e2bdc6588ad924aa0bb40f38d69172615dc27f81390fad0b4e30286770b7e1a1c40f87b31d761a0c2638af715b2495431881e707160e3c2bc8be305e61014710424d898219dc2df8687103e1ecc0a38ebb0cca0ccc4938c2f183a2e0c492849512be0e5c1c6824d0d5a15742ad8d4305a62052126c6770b7e1a1c40f87b31852361c0708af7185224a461786770b7e1a1c413877924aa22f4353824d070714945bc4333898219dc2df8687104e1de440f87b31d760e0c263885512d6320c6c380e10afa3cf4199438398f60e0c655457d972e149453644c196d23aec62a8c450982303c2be4aab8bf22aac29485230c4e313c142817d22252da675d8bce90e3131c24b8d2d0e1721c41c585470aed0b5676b8eef01c22da2169c2d505a61c2a6a1c7b30cee199424a84f9102a0b540744acb95862a941df8aca9883232c57f827a958f350c56184c1158d230662088c08beb1a8c2fa4a218bde1bfa07fc503037a13546b78da102da05a435f8a890a7e15140cd8d57002a03fa253c5bf094e49745104c9b83e23782375c5ef1935129e33b8de10dd6085c2534a27855e289a784ce8d018a3a4275dc5ef1c1b1a8c78e4df784f245ac13d4d379ab6225c14d4c9b8d463e3a500c1f103de28025f5cbeb1d1909362df8c971936093461145f58bea1bfa17ec0a705f92d363358b4c962b19ac58a4843908634da126c4c70499230e28288c2837f0c640df4c479872311a50fc6d3143d352e27f8d4a8043008c0104c398aaa3aea585c05b161515b688e80151f0e1adc35a86ab0d5200dc01c856c8ac3199c2b04a6389ba37da436ca6318710606367886c824f0604093450b8306142a119c5c504651c66301871897d3017c5f447558d4e1d5256ace0d15a9159633c856496bb17dc2f78b5c94430c8451040818032020402391749e0f34040b64f05855a2352780c1c30a0628fc069820e96d30e2c5b4452589fe24846a581a100fa14942838d369df71aec35f8272858f099c16346e989aa1b4c374455b897a12542ad4ef18da607145444d43898e467a564cad709f22b22624cc49098e47ca0eec64b03b9048e6a18d8302463d5a773d1bf23bd2d4e24b8efa966b2d4c2638b349dbb2d642638b3a97ef0c4c5fb4ed38d462d92766c0ab041918c676686309d9f17bc2fd8a3a9d9b18dc2514c41898613246204ecb8d4e1a8c5104ec1863a258275dc3a3187d303e2fc8c0e808b) (ReplayFast.packedGroup 6 0x645cbc6ab1196015404f80c321de18c2400c665100238da5c2c19d1b851906367864096f319fc93e41f3846a08dc2c981f31a6d28ae35791f511a928a633f8a288547154c2e2867f24ee43a405582a3079a446a304c5b3055e0824304925c83eb16cc0fa42e9855e0ba231ec5bf1709179631e8dea85d307b412ac25505d2179230dc2b7055e28aa05fc0bf0c352d360fc81f7004d2c8e027805f08ae4422500ca01153a07b45154b1584f209ec577c29318051f5e3eb884695d31afc35d82bf22fa48d413c4ad58b8a373a227c06100ce113a494c8710b3e24a46434ab58b82189a546c5f91a292a1e1d98d7b21ca1122399c66b1cc909be49c8733116901060208d571b5a09bc2954a6384ba07f22c7c58f1bb9226e386878b0966117444d8ed4944f0adc5134a5b815648221d8c0150761295614b889e9293184c28988711291292e7df845d1f8d28a62e2861c943326dc4344a1584f2031413d435998720d6450a48e9863a181c041850511d1155e71f855683a3144c309897910e2296c8208f3b1efe3f847e98033019e01340e888c6942b285c01381f9188d155e302855703ee15da4f2c6a909fa18ba4e7c60d1ab126d62f78cc48f931a9428487c8935f38147018d70892316c424849ab8a0a180c474432d8a0a0cb24d4c9f515e20394630499594ae03944ca452583e2149231dce150c76398a3c9c793090d269e1c98ab4934b13ec28791a11ba9207618d81bb1039124624884828c570ecc67f84508acb18d431b8be3240216dc3154491892215924cccae91ec22b3a4c9cc3d072a31b2275c6bd09d5261e2638ad092d708dc6d9444b8d32112a4b1cf5f1e852576031806500c2371413c48af8ea61d8c207407f8a0a01fc851489d826a42da436d16f19ad217688283669087030c86f481d81e21a822ffc02521f1103e8b9840f16450bf60cb82fc8be307f425345b58bfe25aa2cfc5b50b3d0b7e16582de8b3f167c40e85f115dd20762cf85f10d4620722cfc59f15ed20864c985f514a91f6e33387da902b0e5425443518d621ad435485130a8a11fc1a8800f08fa45123e4c5f90f9120262818f06874f00641d347fb885a298a3ebc3fd1d551d7618e895c88531aa421446e78b6e3a3a164c5f70591052e0bb814a887307c421c45fd855e1802253c4a70b3e06a42e3cc330dce3a9c8a18e368b17310c6e244a783522bc42dd8ac115a20e542fe8dd919590f960728e5485a72bc45af82d314e90f1e157825a87530c6c48e43a1863a129a1b0c33b097a303a021c0f100850d6e3518c90867717bc2fc8c1c85df125458a42d192c62a8206ac0d511dd09ae0e185031e023a6a0d4c1a9071a09ac2df8ed305a109ae17780ff0cde140c135860511562a0c1d0426b949206a417780ff03863b4c2df826b11aa19c491285c707c909ae7c78c4f164109662f7835a83532864165867705de19bc0d4860504d603fc54182591c4e207c1d08d8d06760f0c2a38553078e19dc33284c71ad22f043ae433b84d619dc1e3826b05de03fc0d486050cde286454183a11b1a09641658683098e0cec6c08360867703fc6b486771c4e207c3028a830cca1d7424b88150a8e0cea12cc1a904b20f0c2a985470b7e19dc34288250ede207c3fd826b0c0a0bbc18e8cd10752303c2c58b69044e468c52543a98b7e19dc342881f0cca286416581a904b20f0c2a388150aa609ac24b83a918462e5c610475d992e2e5c64a425984d619dc12c83c7981e26d471b4259871609ac2df86770d0a207c3d9895f1dde30541c585bf0cee1a1440f87b3094618dc12c43a98cee09621d0c65507860cee30d8dce84d706a417786770b7e1a0c3328687104209ac07f833b14261bec2f785f918750d6e2fc8b78867713fc3028a83063a129c19d813906b61f0471f858d078e21b2135c2ef09fe1aa4302866f115603fa0d4ca190cee22bc0d48ecb14923c720d4c2ef00f203fc0d484b7143e280c6928a490cee16fc15882a9051e0cc45d841a98cde0bbc07f80790d5636340d48a49143216fc62a8a8724a906a603c81c30a060c6c09c8dc50e6a09ac6b581a91012287a1adc4ff00420d6c09c87d707860ea41d0885d10862b549498237033a0cc44c8471f8412319a2fac0e5113a41ac34242ef8b7e0bbc1c685f51da61c7c46a8675165d1c7e769838d0e3e16fc3ae881d953623523aec0e51b111c7e769838d0b7e19944d88999134e1c7c4c386fb11aa07b48fb471f81fe19bc18c8605182226a424b840d0eba1c7c4d7475d8c0a154c6c083c3134a0e2c26490bc8beb0bbc1c685bf0bea2cdc35182d0871b17bc1c645f58bea0bbc2df875d151a3cd45fe475d81ca46ac6c486a316a917d617780ff0b7e26c44d585ef098e1a2c2fa8f49104a0c6430282a90dda09342418d81135d0bbe2df86650cee1a1c41082ef181e0d2c37d42ef8b7e19dc343881f0ea62864592875d143216fc33b8687103e1d4c59280ff05de1b4c41082cb0cde199493c8e0d13260c643028a291bae2792177c5bf0cee0bbc607834b11a90bbe2df86770d0e207c3a98a19164a0bbc3aec5ef0bf2273a177ca190b7e19dc343881f0ea62c944e88a190b7e19dc343881f0ea62c94165881d0eba0bbc4138779104a1bb441080ff0682199491889eb10c6285250ccaf70bde16fc33b8f3511a928562638aaa93ff))) (q (q (ReplayFast.packedGroup 6 0x44c7e2804f01223b7c0b08f8502b63d9c0bb805b02ce00fc0a3800103e636f46e08089008209d413380bb0a563e647db8fc7006a07345ce878d044e1b6a020c51f03e636f46e08fb9016a069c3989101173a3f1c02084670916100c6b94155a1c23f0a048cfc3012203e67de81f307ee1ea2048c0910162091a048c09102263f12048c1f9012212c47df8001005e051c28f80f900e21bdc38888b7037a3e1207cc42f1f862e2c7e04091800212dc22a802f028e03e43c886f7012201c47df8fc3085a11940f983ef091503e60a380010a3e42c438888f7116e3d9c0aa8f8481230dc41ec802f0a3e2e741e283c1175a3f0c7e3857b012a117c7e085331f963e14584824512a23ee412484e31f6d000615383d71f860b8c7de800101f2051c14d842d087a3b7c017811307de040c7e28fbf1e8a12c404880710dea1bc4886889b11ee3f1c4c28f6681230a9c7e180f90536000421e8edf05c63ef41f78fbf02263f140818f450962024405889131f0a1e440aa90b104f10a6e7e1829b000106de563899881f307cc0868f85054e3f0c1f78fbf02263f140818f450962100c7e4800108c60b8c24685bf01f216e42d98c8522762dfa07cc97f0d3616643278c3f01f216cc63c81a313b503e65da85ad1765000608181131f8a3d147e182a7000212c41f78fbe80033d147e082e31f7a3f0c15383d707de3efc5d6878d0f221bcc85888f71ece00040a3815502b63e1476f802f01623a12000c2a707ae3f0c1f78fbf175a1e4485888f71ece0b8c7de810d1f0a05e407c8001036e10b42178b491dbd06de15383d7175a1e44389878d0e060b8c7de83731b8e0e6c26e859f0c2213440cb81b685c73f0c1fb82a6801b1e2c38683c1001a03e2153c1f314d10a6e0f98463091909e647b8f6684ef12c45f84247821a3e12079c03901e5089e06881f982063d120f9c0c31f8507860a7898d153107460858f44836f14847e3419f860a3eda0c6cc5d0319063e6908d1f0d9904de337832c81eb05c41138ce081df0c841a240df83fa0afc7d4409b8cfe1912045c4bb19f1001632a8adf0c0a00142b883a511961adc02a87bf013a01ee2058276800b1ad4302800500f615bc13080ee80f71adc32c86550c9a195c30287d3171d001632a8adf0d6e036c302800504f2022c57f82e2800b1ad4302856f01de0dac00280db10061adc03d88cb022e44ec4438365031d01ee002809b01b2182c35486b50ade181422490b900f6036c40186550d6e193435585a501ea037c08b88cb15f6172c5b4833712f20c9c3f384c71c45037e35a86050892182c03d80db100629ec7c386590cae0a9c056841b169a041c08680de800b1adc06d88030c0a026c03d836b000a0da409b818f8d56232c89d85cb01fe184c3e684de826f036409b40058d6a15bc2248803031e001409b8352831f0a9412341378d521ad42b7844921721954326860b0b4a03d44658afb0b962a245b489790fce131c735409b8c0a1ad42b786a90152026c011842b06d6112204dc6050d6a15bc53d85a70caa036c35b86a9169a04dc401818f06d6026c1b4819d1762150489d85cb110e25e44778b6901ea489434387e7104e3c0c3bc88bd0a45026e401818f06de3e1c354809b033e15bc21685591196040c06c83d72276172c07f81d0833f3e1c0db86ab066e067a0dbc6a90a25026e04d8afb1d49063e0c781b70d52045c07f8bb12276172c4a4418f831e1adc43b41378ade1ad430280ef86d6114a06dc66f063a020c14d80ef126a3a8406980db16e221841d089ab114a214c05380a90c62090c50c40db81de24d418e8ea101a6018c06d8e9103f207dc5a68d3706d630e206dc1370d6203bc49a831d1d42034c03180830cde07845a683a312e6139c4688307227e036a0f0c0ef126a0c7475080d300c60a6c74681e10b2634741e183a3004e08dc0f941e19d1a0a4c18e80ef1d4204dc358829b0cde04e427781e0826f03bc49a831d1d42034c031864f026e3a346238aff078507ce8be8cd6826f04dc0778935063a3a84069806301062d341d1897309ce07cc89f8cd683e703bc49a831d1d42034c0318b4d18721a340418973026e0a6c09881f30da904de3278adf0ca603bc49a831d1d42034c031829b01063a4443481f7169a45f469b8973136e295466b40ef8536020c282831d0c0a06bc18185951ab6094422783a301de05c478481f7169a04d409b835922d202ac686886881df18141818d5b0746141422780ef072d0c0e40e81bd0106141418e810d02e21414181829b010618147848cc321c22d3409b8718903b30e41d1855506d60f0a1cbc29b169a3c221acc86d12e60e5a14dc29b06b215bc1b58d5a90371aac89f90d085370d6414d831d0c0a06ec49a8ea101a6207468e85770fa70e94620435986b20a6e0338099014a349414d84e7074a123a1acc1bb06b1103e11b8114868f19ac35385f91b461f4c35791370342103a1a2c34701c245cc3a88753226e1dec1a2881a868f1414041831d126a05c40d0834694a319a4528440f8eb6103a23cc47905350f1e2fd925d03da1d5c0b583c6971f19bc2bb86b30cc110c62f785f917a90aae2ea8bfa84531bdc218845900be02c45698b8f034a07a411482ab20dd2f063c18070941b13842854995932a2832572c1fd1b6229ce5728d0714e52b960f88ae49763) (ReplayFast.packedGroup 6 0x2e00081a1023d000e7e180f900063f2c0948fc500160f5c1ec83df1f7e163c7e4400b80063f2c0a28fbb02523f1c0d0800103e605840b3800b051a034c71c416782523f1c7e1804f1f7e3f140008f2110560fbc7de84a1121905867e381290342000405880b51f863b7c7dc80610036034e0cd811e80173f1c0018fcb08ea05147dd817b02523f140398fc100be000479081f3221246943c387890de61cb40058edf00c200dc06981470292021c7b3842d032e02b414c8fb9068606ac28f80551f861a641fb8fbf1c863ef2069c17b00e63f0402f91a50de61e1c396800b1dbe44243c487ed01a6147c7dc8fc31a323c341fb8fc902c23ef2005c17b00023c840a78fc315a6034c0d282451f720d044a84003800605547de400382523f140398fc100023c84250800b0006013c7df81831dbe059c7e183ef1219060e217882c801701cc7e0805f028a3eec0bd829100023c8400581671dbe02c42178e472349059e1eb88ca801704a47e281451f76000479084a10716002c05880b51f863b7c7dc80371e1a09d47e481610f0a1e2c1ed8fbf07de0e247cc8579109d05860398fc106e6000479084a100660e741cc855f085a0b1c7cc400b80e63f0402f817b05220dcc0008f21094200cc88491a517761c243c4912f0e5a0e64216842f1dbe00dc5a48a41028e091406987eb1f72002c05d81cb1f6d05160008f2102523f140aa8fbd09423f1c0398fc103e605147e5883110763b7c031842f105a033c7b3414580023c840aa8fbd00663f1c0ce81f31f86119c6e18fb7034201cc7e0828b028a20f403180611ece05a42ee8edf107e10bc2d1414580e63f047db85e31f7a07cc7dc814508060dac7cc8daf0e8e025c927820a828b3ee430f8fc882533f0c7e3812903e605120adc0b10297232c76f412988023f0a039c1291f0a3f0c039814b03f104a608c807281e73b5425980958e2e1e5441c4073812a3b7c01b816100e63ef421f83e91ac501ce0da814702c20dfc23580f31ece056c7e3818300023c8406780951dbe3f143f5870500e604a426e8167084506d604a8edf006e07cc0da4161812a3b7c01b81f302c206d60b3808682c3056c7e38fc51f7e000479080f31ece033c0a3809102c1056e0ad80951dbe059e21e8fc282b7056c00c8ab082b731a47de846d00023c840798f67019e025476f8fc503e6021c0a387eb0e0a01cc0ad8f85084e1374094817f0285056e0008f211f8a03cc7b380cf0fd61c247e181670336056a079cfc3012a3b7c0f98463087a03cc0a38b6e81e707cc04a8edf087a118c5b780951dbe03cc7e3843d08c63f140ab8f85084a14840008f2106de0de41bf8fbd1f7e12841ec84ad0f1d03ce2768542812b3f140008f2103e601a401580951f0a02c40a780f31f863f1c0da8f6709da065c28b86e11f7a12840f08f45131e147c4c241e189da2e440f08443062e2d8475841b5812a3e140798fc700023c840a78fc31f8a056c0cd81670e1206d20b3c73102cd025604a837f21063f0a04ac09502c33ef40b08fc2812b3efc7e28095020e3d140008f21044e3f0c114c6971f8d02567e283d71f8605842018fbd1f9202540a1c1071e8902567df837100023c84250804f034200ac02c81f31b7636fc06684b1044e3f1c0c8822912263d1c04a882910ea21544028e390e1e1c5c1678fb70e061c6c0e6839d0286133a114c4a100561e343c887030e260e64266843321a5089e5eb90b3173903ce0008f211f8a02c40be814f0a423f0c0d381610e623ef48808b9d01e50786898894d088505de0f987f909122c62008c17900023c84066804b029e02c4015805f03e636ec6df8a9903c21c3c88690b10a3e1bcc38387311aca03a4216842f1f7a00f41fb83af09120dbc7e382290021052e2168409087610f40bb8fbd1dbe1bd437b86f300b202c4886871102963d9c5c582268297000479084b7019e127c0a5927f11ee0742113c227032e13b490b424795323d12113cfbf009e000479081f31f8e292c0be803f234a21d413e8f4503261b820fcc46303e6100424541b580023c840a480cf1f8a1fac0b08fbc82ef0004790842d087a359476f416783e61b8423180011e421c7417581671f7248d414b82f882cf000479080cf02ee1c7409484dd03e61b840b38fcb036a42e47df41b582ee016c027845f0369059e14c82a51f72034c7dd416186f200f41fb8ed082b7068400084b7023d03ce5c58fbe81a702d49334091973a0ad43f54041819a3b5201fc4ad096607447e240019f8600fc011800121063efa01fc03f01e5000604881131f8a05547de83d900023f0c23f8103008102460fc80911f82115c0f9803f0bbe3b7c0aa8fbd085e00bc1b881131f8a0f64000851f096220e43c687910e061c4c1cd859f09a102460f9803f0bbe3b7c7e183b702263f14000851f02063d142588091149614cc7c280d31c623d9a069cd47093d024601f81131f8a05547de83d90002147c25888390f2242c438988f709a23d9c25380d31e85010613b8f44807f3f0c0488edf02b63d9c0b38147000207cc0898fc5007e11941f781031e8a122c068851f1b7a370421e84471f8214ac7e384e1095e1164285403f82263f140aa8fbd01223b7c0ad8f6702ce00042818dbd1b823efc1ec803f087a11fc2238fc10a563f1c27a84ad17cd00fe0aa8fbd06e2)) (q (ReplayFast.packedGroup 6 0x6163688e3282ff19ac442417d94b624020bbcdb90ddd059e49b86351b4905862d98fec82b717e455a41579e4e1a54799415583e20adc11287e90e79052e3a98c9a829317dc2924145885a129a04dc5c50135050e28089e2827b06cc07f412b81ca2942094c38f17e103e674b8bf081eb15542bb40f390522fb2076c24114ea07b457840eb8c2a28240d18a0081d319bc67540d3862608d4198830c817b180c354866f01b601e46c680fe8173082400040b381662af42fb8a8f16662d0485a84bd1a7e26b473080e1063a020c6298935037a2d42059c0ff0cee2af42fb8319017202cc2828083037605cc34480e1103e38d43d98ac8816717dc05980b991823bc477340b39aa217bc2fb89f0812f125c16a40938a0a0c7404180f51d2102469208b62811f255c08f40878ede24e2024c6051d02328c1198049239902162fd886480eb16fc74b40738bee07c46cd86391285013e30682b70c4500fe0f78a04806300c42cf803f0baa186c15f840305e63fa201fc61b007e0afc1798fec807f16fc018c2bf146207f453982f31f45006e2dc89f280232bd4469400d8bde17ec535400b8e3e2cea001c09d0532277a000cfc300063e1408c90e100063e140a18fc51f7a002c1f781f305ca3e640a580011e42033402580731f820dcc01980031f0a017c00886db0e1e0032008c0731f820dcc21780011e421284019801b073e03340018f8503d603b400887048037000479080031f0a1e14008c70d001b2f5c114400b80063e140838fbf00063e147a2800b001a00047908f45019a01cc7e08fbf06ea115c02780031f0a017c00d8bad00221c3c91b86f31a52105426e80311f8e13847b3803f028e055c76f802b00e202cc03a86db1f7209140e4822b047a3eda01fc0031f0a062c0c380011e4203340398fc108ae017c88781191f8a089c1ee8fbd1f863f2457f80bd01a63ee46ca8ede80633efc0398fc106ea115c7a2800d00360f24018857b0c2500c67df80731f820dd422b8f45001a006c1e480110e1e48dc20a854d1a521c540958bad07ae000479080cd009e017c0f98dbb1b7e3f2c42c860f0b0a175c1728f9900621b6c0e7803f047e3d9a01fc04f00e63f0402f80011e4203341ba80310db607240018f85032248dc69484dd00463eec0c2803f010a23847e1408580023c8401887070de6000c7c2814702ae03a476f81e900e900fe1a0832b05ea06ec8874023860a0a72008c0731f823efc7a2800d00362eb41eb837508ae000479080cd009e017c0f98ed511ee35747e38f671f760b947cc8031002210543cf86df039a310c7db401183e6018c41d80730021006e0008f21019a01cc7e0837508ae07cc3c68791246e42c420a8ed511ee35747e38f671f76018c41d801198862162006cf4500e63f047df842d02aa3ef42178edf00023c8406680731f82115c0018f85006e2d2405c8119028e3d9c7e2817f07b212c43f5800d0e09002e25881191f89000e7e1800b0802002c8708fbd000605f40398fc100023c8400d80111dbe10bc6b280f30dea14248868a9903a100460058011000605f40398fc100023c840118fbf02b600fc5914023810e008c005401b810e006c005801100e63f048708fbd06e60004790800308b205f40428edf00463efc0ad8b230122440491b8413071e023c5d6402380e607cc6de8dc1004502161b9842f1aca1e0c2094023901e0e0400c802308ca024c6ed84451dca1afc0ae813d1a120212049c447089a35aa048c01100e63f04001845902fa017c027815b2349021e00580731f8243847de8373000600047908f6709c211dc38e8723221a025c39c842d085e3b7c0858b4914823d141fd817711ed006e0008f2121c23ef4019800300e63f040438f67019e0524270801b01d5021e00590e11f7a000c0be80731f8200047908dbd1b82024c28f80f31dbe021c05a8fb9006e09d476c82690121021e005808703a103ce2178836810f002c04985370a72147c00880011e4243847de803300e63f04001845902fa017c0f98dbd019a263c0c18db5028e3b7c2598fbf101e008c00c8381027a021c4f180848127002c00880731f820004790800308b205f402f81f3091e11947df804f02b6442401fd10d021600fc123409182ba454a005cfc521c23ef40398fc100023c8400180911ece36840054091819e052427087eb00373abc23b4011800607cc008801b011e35547df408f807e000a00dc3ef08023efc2568fc4802301cc7e090e11f7a0dcc00180011e4200441eb83ef08023efc2b58fc4802300447a280f31f7209f48708fbd00023c8400d80cf1ece018c0c991ef1f7e2fc41ec8128803700447a280f31f720e247cc8093011e43847de800302fa01cc7e080011e4207cc00d8fb7051a0a2c0e68fbb1f962fa41b18d190e22018c030851f1b06069a00dc0111e8a03cc7dc827d21c23ef400180011e42019400d8fcb05223eec0cc91ef1f7e03e4048812982163f1207cc0011e42051c0a78aa71dbd006e0398fc1000611640008f21003634640c9851f1ece052450640f383e60a0c13f82851f763edc7e5806506c500460398fc121c23ef400180111dbe232c0008f21019a01cc7e0845907ae0fbc0798fbe81a7018c0f9827d015a11a47e582910516067c7dd40039f8e04a40398fc10006115c7df8fc307de002c0cd8d27101d) (q (ReplayFast.packedGroup 6 0x5ac0f041298252260411fc4d7011d08a68b4823e836b3e1c36c41378e96035a094c05b00be016411489650252255449d8c9f0f9e1f5486487b50e5622e446d815310ce497444a813701c2361c4a541378452259409481bb00be016c4aa893b193e1f443af8059126a348c495412992b6023c3a584d905e212dc368866d00b6017c02c82b50faa1cac3b582cf1f2e0b54289813712661ec40a9812911b2215a09bc93f0a12126417886d1011e136415a87d50ed63e5c16a872b0f9e1e743da84b700b6017c02c87b102a60e2c09b897721b6245209bc66d1d020b8c4268137036a242a171d20114ca217c5d28922859f0ad43e7879d0f6a22b445188a909321424900808b059e22ca16ac2b50f9e1e743da88e511ce238c24b85092402022c47682cf945225da15ac05b00be327c82c89328453016c02c89810cda1b4404782b5059e2bac26c8945122231643a58229075213f442d891f02a6433c53242cf856a1b4433682cf0e960ea443542cf8e9608a427e88bf127e023c25b805b00b203940a987270f6a12ac6c384d9025304a448c42b591ea1b44336893f0e960ea445f805b00b201747cb87670ed21d7c394815319be149c2fd82b4858f017c02c88171dc10ad642889e510810a6e06c8000851b020c3c98d5a848346bc13d41e3804e4a4c6fa41d197062a1406d924c8333343c68886cc811f0bc404741938fb61cf208fc1b3061504166478f6304e5032e0f881ed148900fe065803f15ad032e0f8828c817f09ec2c58270817715b45cb408f811e2a4c04780bb0da2424c2d380bf0b962bc42a480cb06260c6454a8a0f0d4e16d2065c0bb04121b443108198817f023c05d811f15b5023e05d808f0da2424c310824103c602fc0658193019602fc0828c7f09763162082c0cb048202ec31084bf098a04120c9cbf117f212e45f240cb8482064c05d40bf81961b4484981c503a21b2c05f42418da2424c5a382b50b962c8414d80bb0da22d1c84985cb16420efc3108240856b2d7c05d808f1d3d032e05d808f0da2424c2d380cb168e0ad45af85490bee0b1c59081f11bd61fbc3ba82cf16b2361c59d42cf88aa26cc59d83e5072a3bc459642c78dce2cea15ac0cb0da22d1c05d86212126172c59083bf04820a6e25d8b3a8483405c6ee80912059032e05d808f0da2424c31080cb03c7172c16582090c1200040c2831904de2d1453840cb8da2143432790930c4202ec10485cf0002336c7ae8f630a5e15da05dc6d12126188404780cb0176172c6468cb5180a12fc8108f290072206205dc62116c6032c05d808f0da2424c2d3862103c607c48a787570e8a382465880bb03c61b4484985a703e2023c8a787570e8a38243ac87750c4209046c38c668483188464441e38176032c04786212142316a065c0bb011e188436890930a1a19b40f185ed0bf217ec2fb80cb053630b45938c1b148e172c18c8bd3182212ec1208c20819730340658a5283c702ec04786d1212618840f185cb054f32345b18c67180a125425d912883c702ec04786d12126169c3108c8d18ce330424a829b186e07c40f1429b838a14040e8406d855e01b20f1c39503c6205205dc62115e5023e05d862115e602ec0708621011e08b64fc80e518cd02fe57f80bf06d904163688ac3041218240008a4f0632061205dc29b028e041405d86d10a1a194c31082090002085466d8f5d04223d8c0c28df3002e03dc18c8d4f0fb229641fc822d18d50a760c280b885370384047810513ad0666000818599b63d8c1b2410581760384310810501ca0a6c0c281988537023c4f04199820a039407081990972023c4f741998176064e3688621212608240008211002e048e40c9020820b0384082808f133d04163688adb212604142e5811f9566124457b41058da2143407081230176082456d8aeb09721934310909315e2173c2e98ac107fa01442018193023e000466d821304223d8c05580250a5e04141b287c322da1f620c9c6d11b42051c31081071bfe454c18c89e506ce144c6698cdb1f9d048e07080bb0c421154091899e830b07140e884eb0412064a091c34f1b42071410481d10a0213ac5a48cdb024502ee5498d4901c2023e18d86d10a1a194c0c281bb06da047c0478297018236840cc80151bc60b0475180bb1321023e368808f06cd0a4641d836880eb01d41ad8291094e079c1b085bf0cca1bfc40f8687033e2a6a03ac4bd06960a441b0807485232dec14885ef0d4601d2148c5bf0522311435185ef121e2cba148cc4909922fc477880fe851b07b452e428b872a394a0afc31d0d8e057a141c67f166109fe2f789ce84f30adc4ff42778a92326c0f885ad10f509d633282698d462882027c5ef0b66013a024c04919450926024822a848f1aec50a82308483364c45a423f8d52206a0c6c5ab031908f63eb8d808457154c56a42298d564702112c31d12b9082e1af8b9283f30fd41b641f3854a14f20f7c1110ab507ae1fe8c4c83d317cc21a41e18bf633ea0e8c6cf1b22135c65b853f080620647378015215d073e17884d708a9072e2e288c8830b0bc40c241b5885a121c8114137862e1aac461813717fd06ae3548bb1146d069e2f9819f8cca28aa024c5c5054630e402490e2800b1ac4002419b8cd6260c0f691108327336c000418b8bde3c720c3c2f11451025e3d98761012d) (ReplayFast.packedGroup 6 0x1b8c37d854f0aa217cc4634127969e19f406b8ca7017a2fcc080808b193a172c57182cb1bc249740f38a670aea373c1c58cd10a8e0bea080c0d7194e02f426c8bf281e3136404740d795c6035c5a78c5101e235b206bc0d703da299a06bc5bf0872327462880d701b6279c2fa80f1897a31d206bc439193a06a40f38c2719a2069c65240bd969e040464e80f1194e170c05e868b01ae207a080c0f1194e170c05e868b103e1d4c5a7810103ce37845714101969e03c465385c3017a1a2c40f875303522b8c92e8a6718a2036c2fa89e681e3314463a80f10b820404178855d15c6052464e4101977a314415b85c10cd222c465240f198ea32842488ca481af052c57140bd98a212ec63a408b95c6369403fc6350c7207c43fe405f845e343a020c37f070e1692014c02901864092014c00f11963bd402a82e50f5200e47d890131e5600a4817805f2032117402086f50e6201fc815810b02323d3c6f48f8d12f6033425980b115da2b4c0d28db51fda09141a0827d057901fe1b884a107b2089c3d68f4f020e3e3202fc0550032420c812402980aa00640148823203100a617288cb0f52015400a80190072017c0148f2b20263ec4714902500fe40ac08c8b4b0a5a08c40b485050d422e940cb86c919ae13b4228407f89420f6455281ed03e228d448d8bfe80bf3cac8098ef5028e25ec0a68119020e06447ba902b1e9e04fc6b384dd203e10bc411901907b212c46e3402980aa006402f8029079a4062014c05500723cac3d49013005200544658ef506e201fc7c680b101163dd40cb813f1ace137480f8457085e2f04209408b801e232c77a8055002e1ea480980391e56409403f8f8d01620dc402f82e51f6200a4067808b2056042c5a58f4f085a01c437881271bca403420b8000811712dc25083d917ba20b40a289ca80ff04644e1902a80bf119c8124041a20244345ce902b021601047a7405d84823a2a02dc5b917fd016613181fe80af119c61740478386140c369820f05fa09aa011c083147d008633486ae801f003c0108e27001e19dc33a88ce8043207c011800f0b3e25a4010881f00462bdc40f87990e4a016c02f80591a46011c4318153127d011e06d892680471a8c2f78acd001d008602d800f0b3e207c3b087630e4a017c02c8021111e21cc01181a910de220c7cb8153193e21e442080bd1111008e40f875303ce378443740218bf6207c3a48d12801f008409488a1118a003c43e8059078d0086010800f1131008601081ed117d008645f866b0566016402e82530c720782007c021001e016c02f805912b621ac49f8c9f0faa1cac0114021917e04a44838057004225940a88727127e1ed40728d87129d008602388f5062a260400781b50041015e007886a808f003c3538047108a19ac7cb876b0d5e003c2f78862808f016c02c893f02b21da4394802382a622fa010c4fb0e96452a007c9810252003c01080790042016402e8907113223d415a88be8043017c011805901ae008402b807f1dfd008e011805901ae017402b8eed004201fa011c0470042008c02b802101ae016c02c8ec500ff253c4b2850912b5015e0108512808f008406b808b00ae01fc240804680ff04c40d78ea2808f035c010808b063a015c282805b00b2011c7628ea302e242e475f81011d5a12cc4a740478116011c182877710d1011e4b5813501ae0084045805701b614141948047013a05947488c1704020e9c1464047826a035c045831d0cda2e9419480f11ab634dc03f8047048d03c602b83290876210c370405781b6015c02f805900ba139c7748b0b071608d4098847912fa24544b885ef1aa6152c2db8d78811704dc010c0d7063a015c02d805900ba13fc04581391a962c2c0b78eb7046e08d40ae8021037203c421090ac82bb13fc18e813902de10740dc408b8116036c02f805d12e242244be408b811624ba0accf97117d035e04180d7026f04dc4b240d781ae020c27f8159063a19b402d805f00ba3de47b5826504be2f3448e8f6f1efa187c7b886911ef505666058737128104de497805b00be01644ad894f1a46339436e40d78106016c02f805d125e035c4ad897d0bf218a206bc92f0272022e4be805f00b2348c3d38741226e17e402d805d0bd60bfc47a400f8116003c18e8136804744fc8b48cd6801f017c02c805d0d561aa436c800f19d208a4679400f8db2214c35486ab010647140118243001e02ac213408b8d9e017c02c805d01161b648b38ce91bbe458c39d8da91125022e094874b0586022c1d5897709a6140c367805f00b2017406b8317038211f40ac853f02c605740cb840307de14742768ee921020b1a0b1c317075629044bb805b00b2017475b8b0b0476138c75a8ec90b0e160475f83ed1d8d056623e805701ae1b3c336805b00b201740b181591a023adc1498eb911320acc48341c181ae0c5c4bb85030d9e19b402d805900ba32dc29d8e7b0382058c0ac8eb7161638e411d8ec91d6a161c6378ebe85870b0c045c8bf09ae04dc367805900ba0c5c44c808b11ca238c47384bb059e19fc04d864511da169c1c98ae081172b7428386cf00b201747cb87650ece1e740b5889105aa23f447f88f911f6022c04d897685ab016402e82b4859f0c5c47188e700b601644bb8339077e3bf40ae8f7683c3016402e81e10bf641b215acf970ece))))) (q (q (q (ReplayFast.packedGroup 6 0xc0098065003a018448b8e2a8007000c01882050012169c1548c8f1abe017c05980f91e6a064c11140f98552192c33681f11b3e087c1a6873d1be61d4c3778ba28167017c337866d198d017e0188d5f01660ab403a866f0b3e3a9c913403180620024001866f026d00c6004805f00061b0c323864300620fcc20185a50dd21b1435c836702a6191c321864b0c92065471280fb08520a32018c0030062002402f86c30cde191c32186b90cda03e426a86e90a7e456468b40f980060fcc004834d0006169c3258109080610140888e67012604fc48180f91be504fe154866d012606dc11b8177170103167738b8680630024001866f0c8e190c14a8299018a04da004c13f052a19b433786c50d8200c41f58008816719bc05984a6827f300c14c86430c8e000c337866d0b9a03161f985a480bf017c68682970c961b1433682f31c160314184813381fe1f3202fc35d0006041c1f98405021a34cc7088e1f0962017a049c66f0cda06dc45381f11dce3212001c0c1000500462d08cbe800704cc0088093000609ac15c813f057a18648f6413f802209ac15c80930d8619b4324813f042647b4234846f08ea1ba427888711d0504fe00880930c8e190c2d08264800704cc00880930d8619bc3368649197e47b4001846908de11d437484f110e239b2001c0930cda19bc65f91ed0266004400182b90c3104ce14e80118182024c00880ff09aa0ab433786c30c961b1435c86e91de207140fc847d1b3217c4105851112de3cf411440118cde167c657801107160ab4337859f1dce1a244138779103e1d4c32386430c96192412582930fc214a4283828d034210a4231819d15ae2d048d4925d13b22974099813f01fd0676156866f0b3e3b9c344881f0f66067427c4293880e04742df8e28833b0384156866f0b3e3b9c34488270ef21b0c32386430c961b1432487e10a52141c14681a1085226a40b98abf087a129a008c24b0cde167c77382ad0d12207c3d9819d0022321a125c66f0b3e31820cec66f18b2257c63b41958d861b1435c864906ce06740ca82c31c49024e04980750b7e0fc473e4093856a1b0c125809307de1ba2125c66f0cda0f2c1494093856a030400182b9057a024c160401b8cde19b400d40938cde19b45ef8d97057a000c15c80ad1706191c321864b0d8a1864562859d21d2323c4ea8b99059a1d5445d810f01c2237c00d86630cda2b143378b831b2e1abc3b58bdf0d8a024c2c482a7198e092c90242c18c8e190c30c859d05823a1a161c4f305190b063368cd50cde2e0c3318c8f1bce1bec3cd8ccd0bc22be46f58cc6857b19bc3368292800719bc32386430cda47ac91182c104d6000c65f42b581820a72153c66f0cda1e8214eca5b22fa19bc32386430cda02b40018293997e0992146c66f0cda24a2145c59f05a509ae337866d15c90996336861312f23a1a07cc66f14c5035e3068cc4810f249465e405b8a06035a024c087180a016c07c804917fe3a4c55942558ef6251a0e0c57b0539021e5598c070bde2c845f180870769035e35581c080b72acc02d80d71d262ffc36486bb0d661b1c4b08b05144a17b45f1886481af1b1c36486b31d262ffc35d8961147a07b459086c70d921acc7498bff0d76258451e82b30c062f64603866b17c609543008de116ea273486480d71d52061e09c808a80b7016c302826b17fd016e02d86bb01f209941358bff163e28ec3048187180109ae749826595ee016e02d82f5156609943028bff0b722a0202dc26b051616cc5b98293051a181402d42938c06016a146ca39163a2ab492e875702d603e40478bd300da271c26b8078851709ac07c85a70c4909ae13586c90d761acc36389610bda2f8c5598a3d0cd60abc6b8426b97fe2acc3d58b2084cb301c5598b7505d228f207ccc0917c616fc13580f9121e2d9207ccc0904ca3a5407c8bff086209f60d280fe84cb302413280f98b7e2f8c76780f884cb09945ff8c0904d62fd458f85bf17c6243c21880db1392094c5f0426b8b7e2f8c2f780f884cb3a54604426381ca059a107c54d041d097e15f8fa284b3497c4f542538b7e131c8d586ea832313240c84247823a00a2121cd510dde096211dc5f921a508de1548683036e05dc59a400d801a131c55442319aa217bc0f688208453282c71b42279ebe129a09fc13f152108966a88d6d1729083e33c82ee83ff2bcc0f0c22d054d070618b914a8373197c4b341b58b8a19fc0c0414b9bd6212c0a541afa14e18fc49841a78ade22020d2c501000a03a20cfca0f064a2a520cbc19f0c5a18e489a40d58cde03520c8c4cb18b1003e007880482d3003c5554165801e1b920b1c00f1dc5057600786d682b3003c36f405f80be387a0a9c47506690546807856f1f59053615782b71465052e6d281f118ad05267ae810481af0b2c1598807243e035a0a2c2a1052a03da09fce5f044904de2e680f10b9d04d63f18391134d04c62e583a5187e193c2cc406d83da01b2094c2af19e9049e51486bb194504061d6900e81c707c414540d785b6415a05ec04f15ed022e57180d7194e04045a782cb0cd602f45f98c51011632742e580e307562a8c6508c75184e12542fc85db1949038e6288ae3169e326463a84b923aa038c0738127001e12545a7867d017a022c57182cb0cd625643a8875921921dd44af8cd1194a) (ReplayFast.packedGroup 6 0x2d7c16586771352396a02bc59f15e1014e25990148073056c02440078b72001c15b887e806316c4024401d8b72055200dc2b71fd1006618b81b11c75004e1c98048802317bc0d740098006050a003c1f10fd1000e0098009000612dc00386c30cde191c32186b90cda004408b81110032151400d83f30b9a169404980d91205006e00881170d86000c25b86b9022200642a2866f0cda39cc2dc80c48033004c0048003000e1b0c33786c50d7219b4360840307de47b465f8e571a9a23cc0c740138012004c08480f88027001c0048003096e19bc32386430cda04240838e2901f632fc87f805e80130024870866f0cda362c59e80650222012400186c30cde1b1435c866d0d8239240c783d90166395c53688cb0c550026337866d1b162cf473940038cde19b400185d50006002420281091c3d000e00380030036004c00c8e7e80271004739800707e2004a00dc009021619bc3368030801319bc336800900360074018cb3d1cf900766c5801b801204dc00480071cfe000c00ccdfb0c3e39f2004c009000e19bc3368019003647b400e8cbf1ce50076061852d1371006e2028d8a8033002400186c30cde1b1433686c107e23b6c5c683b3009214b4224811d064e03fc5368e0e8013006400380030d720024361811d022e044404a8e7f1bf6351473c8d8f0a7e033414284610d32058c259867a8033001c00c80090cde19b400d840107de007473e401b80c2006600480c308060dac00186c30cde1b1436088cb00aa09ec01c801b023a045c04a8dab19ee00646c7401b8d82000c362827b0d8619bc35c8e1f1b3e066467681191afe00660b98cdc801319bc33680191cce002400d80070cde19b41f88e57003b47b465f4019800e0edc00c91ed003a39fc6a28e791cfa12cc2bf8c8c803b047470c401b8d861ae433684db0232150200cc66f0cda399c004c4050ba9001e0088007023a00242018e6700220474088810900d6001c00483f30cf6100c08b86b90d8614fc02b866d16ee237463e4009801201ac00886c10d8a044408e81090d861ae40c78e7d1a9a235c74140098022006433780070c8601ac08b811d0d721b0c29f80d900ae191c33685a700360fbc2d08009003a332a00dc5a70022006433781fd0222000c08b80d9000e015c32386430cda32fc5ef8d970b4211cc1f48053006224d400d80e51a0a086c685405380d6000c360866f003207f4362803b16d60904361844900a62d22035c0110222045c09f800680a7006401d801116d6075436081170d8a19bc0fe81110d8605b40018241016e3d7c72f864b0c9213c48e480ad054a0c42018c01901b2190c323918f0b410066008811d00d6001c02b866f0cda00640a7803107e60fa46d88e4909422714567403180d6053c117805707fe0384003801100061b0c33786c50d7219b436081170212014c4818a73114e09ec139854508fe14fc14f80311691053e00c80071cfa04de2018e668033015c001866f0d8a19b436085a7029e04dc6d58009003229ca09bc14f00d6001c02b801102a60fdc084822f01c2240c09b8e3d096234e20a9c06b029e169c07080070022101c36186b91712024c0848902829f01ac003805707de0fa47338e411b4e04de337866d0942157c62f406b802201ac04a40099b9639f432386430cda39442d08008812b047404a406b800e00440358403022e044402f80931a0501ae00880030d861b1435c86c10222340c685821d031d001e00186c50d82350412688cb0022044408e806b0092015c36186c50cda05cc09b800702a635d46718dab029e26ec117415380ae19bc3368a72800f000c6818d0b049e001a09bc0490cda295c4ca8d1b0976297a035c1170021015e008811700ae01ac0708137027f014c0088109023a000c36286b90cda35bc5038290826f01242e1806b009202cc00880030cde19b408e8dfb1cfa17446a085911b56085c6e540b3898608ba035c0110d8619bc36286b90cda1b040358049022216f42ea818e80d7004408880b300ae000c36286b90cda0424029813700d620ec1b48d6e826f02cc00881111a361b0c36286b90d82063c2018545189102ce08e801080af004409b8057023a04446248d1a812b044468d405781661b0c36280e102e6232c008811d01661b0c36280e102da04dc02b83d701c219bc1f783f70b3e36847738d450cf6363c73c8e4509662a6422e8094816704dc00880b3022204fc201840102a619bc2cf89a882a71b0c33786c50d7219b43608d1b031e16ec062413f8022047409b80579cce2ddc62c805715d619bc336888d018902ce09b801100920644059811d1ccd04de00886c30d72047429f40fb81f238a40018ded1c3e024c10d829b1b3d03e62018e188167030c4b640119c3219bc32386430cda019420183ef1c52004403284031c52000c6f680d9043a367a032c66f0cda0aaa030c66d0cde2fea02fc6c30d72104202bc4bd045d00c623380571012123200ec5a9018900666478272802719bc32386430cda166c65f40098b06332a001c009000625d400186470c86007400992770032421200ec01d000619bc33685d10c2e39ca00ec003009219bc336801d0ba2080c06087bf00aa392400c83d11cae0f6473e811d1c51007600980030c8e190c2ce91ed0182015400c81748027000c6c54009800619bc3368b3c8007)) (q (ReplayFast.packedGroup 6 0x103407f80f5163604220d3c1f70046023406d848703761ab40d380f5022a00b4118c40d0ff640ec0e7846f008107a60c9808d01b6181404a83170d562ce46c08e01071606ec08a81e9055209cc13d836900fa0c0406241e98b4e07a43b988110c4d01ae0ca8187062e0714035808b00ce196c1c2860503c62d342c68576838b061c0ca81c4824304841184241892a12a211dc07502220ba40464237832204dc09984e884633b0c0c3422f80de0394074422996a602320aec15d0de1089e113823f01d208fc07a80e500dd089e0708227147e13544654227947e287c011822708fe2902113c8cb147d089600681f100dd088e018819916b5082e07f8509021101261f08048840b0f8c0244203877601220fcc3bd009107ce1dc804883df0f7402441e587b201220ecc3bf0091075e25f804883a3131402441cf89ba109a045c4f30115071627a808a838713dc04541b7883e022a0d8c50f011506a6288808a833f126c045419d893a022a0cac4ff0115047e189811e80970c5c0ca400f8096003a0ccc5b70091065e54f8bc516da2a045e4419585b22272006c00d198d064e0068cca83230034725418f801a34f20c5c00d12f105de0068ac482eb00345954171801a27b209cc00d16ad04de0068bd0822b003461e4111801a2e8a084c00d192503fe0068cba81eb003463640e9801a27f206ec00d1509035e006811524e6331a04bcb250ea60952034ce590ee60c7409081710b5e01a40d08d2309c208ea04ac00d03a102360068ccc810f00345b34075801a29fa037c00d15f101b630183a301e901ae23d808a80bf035c043405d856e2c4a02ccc8f0422336c6d9405791960e2402e4047855e0adc516400d80b2015c006806d00be1a8c2df80471aa22bac4c38f8e808f0164006806d00be181402381e70b7e17bc0cb405f8c0a011c0f385bf248e2bdc343881f0ea6065c56c82e1166e0e3407280db1361011e6c0806a801b015c2df800d1426017c0238a770ce5011e02f804700ae01642df866501b602341a4881f04d227dc1298cb080bf011c0068a1300ae01642df805f01b602341a4881f00de2bdc92d8cb880df17bc566405fa44a01bc02f8a7c80df284c91285bf0665011e00680590b7e0d2440f8a130cca1d4c03a400da44a01642df800d008e036c0d481e7012a0e3456c8d50808f16fc02b8349103e1d4c046866504d22bdc92d8258801b015c2df8349103e01e42df866500de1bfc0068231008d01be3a9806e80bf017c61440958b7e23540cb8f34811b16fc1a4881f04ea31aa03ac1a903ce090c37f405780ae01b6925866500da207c3a986ff00df18e43518a7d24f23cd2036c5bf05d9015e02b827d00b101961348c6a80af01640d481e70b7e015c5968ad91581015e03284fb00b21aa407f80e90352079c2df806f00ae01d41568685103e1d243a98de1136601b450d405780ca13ec02c86a901fe03a40d481e70b7e015c03a82ad1bf22b64581406f80ca13ec02c86a901fe03a40d481e70cca3cd45078a9315ee17f46c2899f103e015c3a4819e80cb01640d481e719a201942fc806f1e3a2a4a037c5f910010196596818b1875017e306863c80b3017c07f859f0516008c657859f15e203fc18d85bf16be01946c28059010631846298c8680b3167c2e3405789fe04e418b87210fc9011e0068224808b1704024402d871e0122011c1cf008a011c011802d00ae0792016c047008a008c1d686d3039e070c28f82450636051c1a08b3d0baa3e44046872f0de6232c51f8ef9016201bc01681ef1f65011e02286d31a4a140c30280db074204dc4658046808b070c28184d5140601640e780450b7e16e4663404589aa280c28181c3008a01661a880e8808b042426a8a030a061ba4778847d090a070c0e78d25063605d4088859f044e129c2ff80451562009c0ec81d703a601643fb84190c9a07cc06b8d170b3a330202cc31b0a06070c0228d250da6025c04a805917ee371406e80810ce201d45cd8df915e105d60f384a7198e07c43ff41119326331a084c4d508aa140c37481c30a3e051c1a090e10222014408483ef10323cbc7a890391f2240fc6be917f0119056e25d804882ab248404541538cd620ba0a7c6c71861004635180108007000c47441438006363209fc003118504f600189e2826f000c3d74107800633f207dc00310c103e60018a96818b000c1be40b38006222a04bc00311550256001826c8127000c366408180061982035c0570352180c2df868300921f041c5806b01021a8c1c140819676015c02486830352180c3e0838b1d7601ae63585bf248e1a1c412874d09920f8a030c4fd0115015e07f806100ae1a0c59e859f00cb2d7c0768ad880c3019403080570b3e34aa032c06100ae167c0248b5f195e132c832881f0ea601940dd8c61126a3a8c04b80e1011645cc09c8b9a80cb01246579065104e1de440f87b30ea6170c2658677094e30cc0f385291bf2453c0d08b9b01c2248463087c50115008e001850303861b4c18c86070012008c43080831d4630440408853040237da030c05f0b7e1b4c02b859f00922d7c33b8687103e1d4c0308c33001232a401140618b3e2d7c33b85bf0d0e207c3d98cc50bde140c0e18d250da60c6415882a9051e0c7c4578b9b00c2022c09c81bf134a04f2030c7c518c1017e02b859f0b7e) (ReplayFast.packedGroup 6 0x23c25b8011168501c645a80048093003403f80f100f201c4002808f096e011404a87590166361c3db874d03c2076402440b3800a22d459d4095801a01e404784b70eea1de46c385290342002c058800080ff0034038807901e200140f0800d012a01fc18c86d100e207044d94095801a01fc18c8079000a1b4407280b280ff003403c80050da201fc0728095062602ce0c2800b000101fe038800500fe265c30489b2812b00345be80f1008a00140378a5880ff0034078807900e20784002407980fe00340598aaf012a01e400688490aba01c404784b71f5a258c0ab40b3801a2abc04a807901660034424808f096e044c0ab40b3801a00140f8855d00e226a204ac00d0aba01c4002809503e226a4002809503e200342ae8005011e12dc630801119890256002807f02ce003404a8aaf00fe157400282e10eb21dd4630800d000a023c25b86d11b0e3b5c25584a5168200b431b808518322974030813c812b00342ae8071000a023c25b8095047e31645a88c7705be27a204ac07f000a4774006807f000a023c25b8095047e316203fc00d0aba01c400289a900fe00342ae8071000a36944d44079801a023c08c8078816305141094079801a08fc00686d11a7621742be83190ee203da038c1bb001a01c418d86d106da0e24006831b0da20db403c82bb00e20d9c04781131196015405481730eba0c140af4079801a08fc03c800d06361b4426040ad83e2017a054c8cb0ad1001600680f1000a02a4568802d158102a600682f1047e00142438e1b008a385c04784b701522adc2fc86ff0f2e0812054c00d05e202a42ae823f000a121c80790e5202a2b2c70d8e17011e12dc4af81d90eea396455d40a9801a08fc1788005075a02a4243900e8153001409a87f280e303c40064005801a03c4006800500e202a457886031946019c15140a9800a01c457882490019001600680a915a202c400281a50c5e2bac0308adb001a023c25b80ad15e502c60388af0815b142433c81d90f7a12d2054cad1001a0114334807115b60bc457981d915e2283c03385fb055e0f447098d7080e30034078800d047e2bac56885f70026159403840a395ce2bda04ac5e50645024e0088caa811b003433f861d0d761a742a98e8107ce16840c691148113003433f85c514522204612408784260844053812480fb30dc1048b2c80ef075c513406f8cd604a2020ca9315e61fd4560402383ae1dfa00fc1d92029006605390d8801b01bc0bb801f001a19ac04986af0eb6006462c8171164a04e200cc66b012605dc00c401f82ee007c1138093010d00663808775012a0036020809300ee1d5411280db022a007c02080230032064403b80930eaa03d433587010eea079c41780ff0212003425c802d12bd01de02080190221010e37687df02d1010600f80930476010c0208177044e07b4170875b004203d203ad19103da01ae33586af0eb61bbc90c806a80e3074400980a2803f03d400f8093011a1a8c044406b82f61bf40b5873320de096c0738289016201c4197876d0de1007e03a801f00d60234351804300de19ac03b809301ea04546d180870f9606f4070807c80eb01bc054866b046e01d2054c137026604440378077015202b41a28174815b0c7403b834681530c74077834702290296072824081430654760400d867e12e44af800d07160282051c1990c750286319808d041e064a04ccdcd03a63bea045c1c31562022a04ac10901ea08bc6c340938bde0232044c06f01d20394043ca43010d01f618b808d024205b203bc50501ba01f40ca86a508e220bc3e58077045203d203ec5050229012e016804a80ef140c105819480db0114313401f803e1a940208095010e2194037406b8d76006406b4067a1c601b2020c01900e9007e0c386ab032a010403380990142028c052801f038a050c28c404180320c5c020865b0cba193c0594041808601ac3558317032a024c02081c5038614d432f816f061642dc05b8b848083010c03586ab02860c5c0ca8093003201dc04584e50a6a05bc39a807d216e0104949809d036e022203ec3171a62431c0db8dc3252d01de021806b032a006418b865f033e42dc3d2922f084a08e420790c71a0200340b781db0aed01ae3558143062e065405481b10372022a021c07900330234037801900860032025c1d123f1010e3518da48033025430280db011a01bc351866b0032045407a8153081a1f1c3a0838b005a179c423819280830c5c12b830c8033006400f83170d56061c0ca806b12c21b540d481b10a6a1cd40b78077015a08d402590b7061a078c32f86531a6a0a5c15081c30082062c179818f1fdd006618b86ab0046010c0c3819500d6258472e801908da070c32f819f033a0c2c5a681e306ae0d5403e80be803301ac0118195030e034c0df8e5d062e02b408f81b3025e006432f865d05b20b5c186873504c2070c44b83c28087008c06d808d0086090c06d8023018a18144238680818b02340fb8115005a03d2021c0db0496155c06d8023049607a40c981a70c0a0c5c35581bb039e010c0628a8300a9073e243808d022a03d4206802d207608c476681ce818b03148e6856f03b9092e0f481930046036c04686050495069e0d381e9811a036c08a87f5010d069e35e8317032607a401180db011a18140d3824b908e090e1c581f7822a))) (q (q (ReplayFast.packedGroup 6 0x3207ad14d001903c634f800c81df1a7400640eb89b20032074c4d70019039e849800c81bb1a4400640d78d9e0032069c67f0019034600289a2819f00144df40cd800a2c42065c005138103160028b06817f00145d740b9800a2e9a05ac005175102b600289888153001419b40a1800a2a7204fc005154102360028bbe8117171400640898b920032043c005142101de0028b0e80c7001415f40578b960032029c6950019014630e800c809b166400640498a1a0032023c0051465010e0028a2e80830014586403f800a2c4a01ec005178d00d60028bce806700145e54031800a2f0a017c68f001900ae0028a1c804f00145b64007800a001c5d7402580ca274a00fc0051771006e032899a801f0034007801f0b96172400d8fad004a409c056800d004a409c007801f0b9239345794025801a0014007801f0b92006c7d685311fd2085c6258000803f4094002801b1f5a087410c8fe918e6000200dc00d001e007c2e4869d07e20364006800f0b9202342ff8f5f0cfe006c0318e1d0b42196c07c401f80363684006800f003e40942e58f5d00023d342ff84d92042009c8118833202a12c4012402780023d3425780258c26323481382090121007e002801b1b423d74000821b1fd214c48be90270eee16041738b6280370034007897f0036409400f8f5d0002009410d8fe8804b0034002800f12fe136400d801f1eba00042cc8653204a0afc298825d22fa409c18791970b0224b4803401f801a003c00d902512fe3eb410e821900923fa200dc00d000a003c2e5801f1f5a009415f801b14010096006801f001e25fc0128fdb042a00040028fad042e2bbc7f44025800a091400f8fad001e3dc40e680250002013410b8fe907fa0fcc601802b201e405414b803506e2401c0ac87430f7100960068005003e003c26c902112fe009c082831519b608440438213200e00947a680ab0df20f5417b4027801a007c7d6800f0b9613644bf86bb0d8e181c28686130ca2409c108805f004a07c4045804115ed007e002800d001e172c72f8f5f0bfe007c01381d3000201340ea8fdb039207f40f182451ee20ff41f9900f202a0dc4015802f02b21d0c3dc8dd2805f00347b8800f00560a1c12284d9204200bc0198ef31e4e099c081810d1fd23d347c580b5096206241108163200e408c22f8831204d00ae06880cf1e9a040c793401f80a2003e00f809f008600f401f808907a64054000804d0216044c465811900623d347938ef3176e3e2c7f480cd005605e41408047001e07cc1018162808f010c0858f4d02323e2c0898f2711963bcc00f803b007a00040e481fb048a081c0a0400f82ca07e4007403f807a0004026801f0086204c2ff81fd201e0f34122901506e2042c08988cb023200ec7a68f271de63e2c10080cd00662b4c0e4815c807b036400fc01f1fd200c60028057057d007e0068005006200f40938fad043a085c01f90250002011c096801e807f003401e81271f5a0aa410b8001042a2a2a018c00d000a010c01e8127191a00c45dc84d7096e385c70d82b71fd20afc0028bb9056e425413f833b18f6036c3bf89dc807b3eb403b800d000a010c26b810b0226232c08c8f4d1e4e3e2c06680eb015200f4466803f014226141d98053204502868078ef3203a3a740c180cb11e100f655c8ef7007a0ec43d186c9112e094203bcfad00ae3fa44658271191e085c000405780ae232c7794057848a0014021810b022604646018c731e9a3c9c7c5829705ce0502021c00d000a010c33f8b790a1a1aec35f88cb00ae2c54006800500862de433f850d0d761afc02b8fad0c82408415f8a0900ee3fa202bc05703f9010e02180fd000202e40508fac8173010c1e9809f813e0b92050c0a10182085c7f440a180861c2c02a4043a02a40840f781e5000a40948078aff1fd2173c0a8856f042e000410a81eb029900662438019023a387200cc005003212dc2438075008a02845d78bb9154224145d5802d0bf2257c09587b70f66010a050c00d000a011425b82b70efe02e434986951cea3fec7389051057e028403c8ac08173003400284b7056e1dfc0228e1b1c2e408c8128fe90d1e0afc0508adb133e2b045688509063a00b40ca89610201028615b8da50882274460f8c330a12028200cc005090e1cfc00c82c5023a0b9402a8fe91f5a005c10b820d000102de002814d04bd02ce00281fd01da053415f8fa680eb001405880b718b22f0c575866b00ea30ac059807880eb02cc0028bc301b629bc159842d0172051c33586af09d21e0403a40b98bf617e453780db185502de62c8aeb195e004c0cc8e7681632bac4f7806501ca02c428a8caf00262942058c0e5012a294405b838b03ce02c205bc59701671a8c65c40b1801a19ac0e58cb9196a1a8c30685ef0062356204ac5ef1971023e15b802280cb00145688baf00fe31640d18005175e254c335806480ff2b44006800516762ebc03f8c61036a319c0278c6a80ff001400e8bae80f30114038c5f92129001600682f1000901267b18000800b003411f8079000a2cfc03887570dda0252002c00d00f201fc11f8005011e12dc0248c5900222d5203cc00d016201fc11f8079000a023c25b80b9191a01248e98c588163003403c808f023202c204ac00d01e201e4646803109062d0a038c04900fe01c4597800d000a) (ReplayFast.packedGroup 6 0x124018800501b600fc33585b30bf20adc6468a431c5a3bac25c87c901c201845cf40498b66319a007c0190062285c0118211005e19ac02480db00a2003c2208c1280a30014335805109723f44104807d00e200ca028c01f00e2307a018c023000a00c465a804f1971012600c8a1700460844002802f0596056402489ef012a043a024c005007608247e884b900a2278201dcc8d045a4752011c6050266008608580f906ee04b4069823c80330014017866b0076008402480d30aa6026c35d86b10236380407c808103ce0e2c2498de10eb21d6c3ba86af15522924251802300310126024924b10c9008601d8145009207b401040498b6629e2010c1370c9a00ec02280231492008201fc5b3186d00860028de10eb6008403f403b805e00ec06b81370c9e00fc2808001187d00fe09c8063149226ba01dc0630272381c002802f200219ac00c802314921bf443286ed008e09e45264019800a006403a4023800e116c32d864f020d00660e8808514b1001601f800500762d647698da500922d7c0758b47008a008c03780191366036c50d4049809217bc5b24049807e00ec6d28b5f16b219ac024855316c602440fa40498e021dd459d8049008a16cc5b18b47028212e421b895e8093425401f403b81d204dc069864f16c63b4c0248b630b662d1c59d803b165a17e401f866b212900ee3018501000e2a1c0ad803a80c306840aa405d809e331202ac0ed01bd014e0d786370c723af2028c0e500a90136072808e8077076482340019712000201bc0f5000100be08e800080530374000401b80a6000200bc0651315005608b8000801f0adc05f400b8ea61dec06b8501027a01748bc400780ae33c2000c00b002e000407581130232001c061800e800f1ea44658007015603640e38ef6800f123c00740018016044c000801b008a005400380d30242154c04586bb0d62035479540158002006c022800b002a022c123401581c2006c0228007801e005c000801b005e04940638d3b090e35ec30188cb0052330c87080c306d6206436580af00c215dc00a811519de19742f4830b0299000600d8007005e000400585cf006e088c1234037841207fa017c213013a084200dc0eb0015001e00580eb0016005c00d802f000e2bac01d8199048d001e00b80370332001a01bc00b096e00944d4804c8037034c00b800b096e01442d38089006e006c0038025009b0134047c09300aa2d04047807680ab475404b801e809b27644d691d513d1001e2fb800703e2004c729401b8112002c25b8aeb003600ec00984ab0f6e1ed43a280890026169c07f4037802e034c0288089006e2bac00d803b0026169c00584b70bee159431d403b933a02840478ad6806f26a400e811e802f03a4005c0370076005c080804d01e23d8c000805504122d1c5ac84b90015015665a8c8d16c612e438f404d8076015c2d3801702023d8c000812300990126549807316bd00de01b80490b4e03c2024c03b2056015c0808049009b33045b18cc90f562bca024c017007604047b180fd0252058c0d6403b802e013401d80d701e20124327800f019204d403185cf15be015201dc03b002d013604c8017802e034c07780890092035c0604017802e00cc02682b71fd602dc7f3813b001d02de0f2800f21c23f92026c04d0b4e005c579803300ae330415b85f71bde158a026c01701e232d401b8c8d0972319a00bc12f0156005c073804d0d76193c05b85710ae62bf47ae861301e502de00b80e70d7e1aec05b81490261005e0828057002e04c600081238412048a082c105002f084400b8819001d027600b809d00a904be1098001041204bc0028160825f0004104810500ae048e5498b5f003a00fa082c001041204146bb8b4702b6002a082c36b001d02de0fe80ed016d040604480ee8183030406cc487001d030646580370182041406c81010a36003a082c3b30895040646581e503de003c80990111fca030c1b584ad091e050c231814f162d036601b8fe702a60adc00f40c1a1c2003a01bc03701a603bc02486bb0d7a330c007409981a6012409480c10712232c097405f95e636946604037806e00ec02f8e2102022bcc6d28cc102623ac4007403b824a003a01bc05f007608547f587bb01b209c477d80370246039a01dcfeb000235dc10d803b024640aa02fc61302ca405c0d6902d02be40ac08280990bda1aec364804900be194c66d893d0122402413b8156813302cc10a902d013201243298cdb1eba402444f805f1f5e07c40ab410580ae07640ae40998d7e085405981051be202620b2c15f2056058c232902082c70fcc1e9415f82be184c816857f0b02405c5ed800082bf04a47f5861f0c2640b20aec60d1921056603289d682af23ac04f415382b6075c62c415181ae26f41e7853a81ff17dc2b0405d81fe004c0844005800a01720a6c00503bd016e0028196801b016c0064145836a0032098c1310019050e0028a268137026c006414185060032063c005018d04e6002814c826f06040064135800a05f2099c22b001904be0028ae8825b0a8c00640df800a037a094c00514b5049e002917c824b001474441219452003208fc00505a104560028a60822334bc006410d99b20032085c233001904260028908820700144964101800a300a07fc0050fb903f6002853081f33a0400640f79ac2)) (q (ReplayFast.packedGroup 5 0x1e0048021007a00a400b800701b6006400f8ec1004700dc0d5401f8032002400b800701b6007c06280bf0bf2140c0ca804b0081007e01480050036036c3028019063a02fc2bd8209029202ec0868ec1090e06547e681d101721fd40464007800e0024008811f04de00d2003c021000e002403b40078022008c00480bf0032007c05f80e5000d00c6016812a80470344004c0110cd6002400285a7004600e40118009009e27ea011c0290022005c0188605003215ec18e80db0292008c05d810d12c2065435280190412001400d866b00f2121c03a8c1303a23f32011c0110cd60adc00285a700462d9201cc2b7004626c2004c0290022005c0188019000a169c0a3866b056e00ec3bd880b128e00e40118b65134230ec05880091741008e2f78022807700a403280e50cd61d4c3d98269164a0b748b9903d0c7e00b42528b2903a22c040048b548063008402e8b5e802f00ec0188017002200fc05680e5010e09bc021401f82b6007a01fca1b009e29f2018c02900c600842bd80110cd604e401880190076286c02382091342288c9398059149a36dc03c403b802204e400285a70cd618242fd802316c900c653a860916bd00a60148004804301cc008c00500222bc404f808b15e602f45494011800a00840448af30bee00442d3866715ee008e351860d10190086010801315a1008600285a70145006602b800480230adc04f400780220332002c00515262b4404f8669056e2bdc79a85ef009e2bcc069813715d6001c57885b9003200841348eeb0882202c0d18ac117d6267a010c00515ee001c57885b906f5001e002809f15ee2a4c0278af3005e026c35d80211c01001601d8005006200bc003803f00c6285c8c680231ba22fba011c023006100fe15b86a31bfa38142d98bef18d632440a284b9197100ee00386a3006900c6003800f8d4618d40a58cc4800f001c0078da518c1003e6d28031001e001c0028085195e00f453a82b724321df479e803b13e900c600780070062017c00a80050cd603b40f88caf007a0adc3be89f500763cf4619882f0bb2290c03c87cb02120384075814102aa1af466280691d8500ee003803d000a26d40bf4031800e001401881f100ba00f2018c2090b660b2c19e873d043e0adc5a2803c803304e402a400f826e001c00280d31b4a00f402e8cc0800f001401780190c0a003c06b8137028a03dc326864f03ce0434667807f071637843ab875923121dd400380310412087c15b801f014a032a018cc8d014a27e2003c045000e00fc2d9822d1519003e00c8005004600c4007804900a200ea024c5b3006500ee02485b30075014600c8023001e) (q (ReplayFast.packedGroup 4 0x30dc2438e6900f1002e00180050116001c03a8c6703a200cc15b801b020602a47fa81252069000e008800f0006009401080150016051c00880090cd60adc03c801703fa018c0768a751f0617ec03584e8802f038449a8c328007009400a800b002200243358079033629d418e8c33002e000c3038083014e049c03d40259b4a0042010c01100120074630400b8016056200fc0290281000e0148002800300a40004017805203ea009c02924e5002e00b8025001600444fa8c33005a17e4095400b802627d400980250016056c643400b80260094004801101ca014c002801b16ba02cc07282cb1d662c94005804c8027004400e8009805200142d3803d001202fc003801f00260224010813f00b50086002803d017e007c0098089000e004413180ce803f00a4008803d03e200142d385f7001202fc00382c90ace1fc43ad801f0112009c09f9119019d007e008803d001217dc00285a703e2159c3f8875b002a007c0f880bf19360b8407080e5126a034200fc029002a00f42fb80050b4e00440f885670fe21d6c3a782c9001210b405f806303fa0b84072801f005604fc056401f800a02fc157825b02223e0c0e88834802f004c00881f1000a169c7294009807a00142d380bf0012004c73b8010801300142d380bf000e004404480e30169) (ReplayFast.packedGroup 3 0x17800300120044003801d0002000c00f8cc080070064000c003000a022c0038033000600140458007000230d4003800100060014045802300160034086800f002230dc01889f8801b004c0008003000a022c0038a47001a29e2009c003000a022c0038b62801b004415b925d0eae1bb4036400180060adc00580050116006c00386030a02004c031806702a2005400681030152000200ac003000a022c00381fe8003002c002801b1fea3fcc0f280011fe1004e0088003000a022c00380db03c1003e00180050116001c633400b80060014045801b002219ac003803318ce2d8c03a82b703a21df44fc800b0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32370 : (runProg 6 (evenMask 217) (s32370,get4 s32370 0) p32370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s32370 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,Z7728,(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5195 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u68 Z1862 68),(R Z5698 u117 117),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u62 Z2792 62),Z6524,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z292,Z4212,Z292,Z292⟩,⟨(R u7 Z1135 7),(R (R Z5314 u90 90) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2069,(R Z5802 u107 107),Z2069,Z2069⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6700,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4453 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1484,(R (R Z5427 u91 91) u117 117),Z1484,Z1484⟩,⟨(R u126 Z2388 126),Z6112,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,Z7025,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4731 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z5549 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,(R Z6312 u28 28),Z2620,Z2620⟩,⟨Z3619,Z7399,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R (R Z7759 u28 28) u40 40),(R u65 Z31 65)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z5231 u117 117),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨Z1908,Z5727,Z1908,Z1908⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6555 u28 28),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4263 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R (R Z5831 u63 63) u127 127),Z2151,Z2151⟩,⟨Z3124,Z6895,Z3124,Z3124⟩⟩,⟨⟨Z599,Z4528,Z599,Z599⟩,⟨Z1554,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1554,Z1554⟩,⟨Z2461,Z6164,Z2461,Z2461⟩,⟨Z3447,(R Z7097 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z758,(R Z4952 u91 91),Z758,Z758⟩,⟨Z1741,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1741,Z1741⟩,⟨Z2663,Z6368,Z2663,Z2663⟩,⟨Z3666,Z7503,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,Z7816,(R u65 Z67 65)⟩,⟨(R Z1074 u117 117),Z5260,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1960,(R (R Z5755 u106 106) u107 107),Z1960,Z1960⟩,⟨(R u57 Z2948 57),(R Z6610 u40 40),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2248,(R (R Z5856 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u126 Z3204 126),Z6926,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z649,(R (R (R Z4588 u63 63) u106 106) u127 127),Z649,Z649⟩,⟨Z1606,(R (R Z5475 u91 91) u107 107),Z1606,Z1606⟩,⟨Z2504,(R Z6214 u40 40),Z2504,Z2504⟩,⟨Z3519,Z7200,Z3519,Z3519⟩⟩,⟨⟨Z799,(R (R Z4990 u63 63) u127 127),Z799,Z799⟩,⟨Z1787,Z5636,Z1787,Z1787⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6412 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3719,(R Z7591 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4100,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),Z6664,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z440,Z4369,Z440,Z440⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2310,Z6044,Z2310,Z2310⟩,⟨Z3322,Z6965,Z3322,Z3322⟩⟩,⟨⟨Z689,(R Z4660 u117 117),Z689,Z689⟩,⟨Z1651,(R (R Z5499 u91 91) u117 117),Z1651,Z1651⟩,⟨Z2581,Z6260,Z2581,Z2581⟩,⟨Z3589,Z7303,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1843 u4 4) u40 40),(R (R Z5668 u106 106) u117 117),(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨Z2732,(R Z6476 u40 40),Z2732,Z2732⟩,⟨Z3760,Z7686,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,(R Z7737 u28 28),(R u1 Z13 1)⟩,⟨(R u20 Z926 20),(R Z5201 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,(R (R Z5707 u63 63) u127 127),Z1871,Z1871⟩,⟨(R (R Z2821 u117 117) u120 120),Z6532,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z296,Z4223,Z296,Z296⟩,⟨(R u7 Z1143 7),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2078,(R (R Z5807 u107 107) u117 117),Z2078,Z2078⟩,⟨(R (R Z3094 u28 28) u64 64),Z6712,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z4468 u63 63) u127 127),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1495,(R (R Z5433 u91 91) u106 106),Z1495,Z1495⟩,⟨Z2402,Z6124,Z2402,Z2402⟩,⟨Z3415,Z7055,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),Z4924,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,(R Z5557 u107 107),Z1706,Z1706⟩,⟨Z2634,Z6328,Z2634,Z2634⟩,⟨Z3635,(R Z7439 u40 40),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3864,(R Z7763 u28 28),Z35⟩,⟨Z1024,Z5239,Z1024,Z1024⟩,⟨(R Z1922 u117 117),(R Z5734 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2935 57),(R Z6562 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4275 u90 90) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5356 u90 90),Z1182,Z1182⟩,⟨(R Z2161 u46 46),Z5838,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6899,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z621,(R Z4540 u117 117),Z621,Z621⟩,⟨Z1574,(R (R Z5460 u91 91) u117 117),Z1574,Z1574⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6178,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3456,(R Z7133 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z781 u12 12),(R Z4958 u91 91),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1754,Z5603,Z1754,Z1754⟩,⟨(R u56 Z2667 56),(R Z6384 u40 40),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3672,Z7520,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4064 u91 91),(R Z7834 u40 40),(R u65 Z71 65)⟩,⟨Z1079,(R Z5264 u117 117),Z1079,Z1079⟩,⟨Z1971,(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),Z1971,Z1971⟩,⟨(R u121 Z2952 121),Z6622,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4327 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R (R Z5376 u90 90) u106 106),Z1235,Z1235⟩,⟨Z2256,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2256,Z2256⟩,⟨(R u126 Z3208 126),Z6931,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z653,(R (R Z4608 u107 107) u117 117),Z653,Z653⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5483 u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6222,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,Z7235,Z3528,Z3528⟩⟩,⟨⟨Z811,(R Z4998 u117 117),Z811,Z811⟩,⟨Z1791,(R Z5643 u117 117),Z1791,Z1791⟩,⟨Z2700,(R Z6432 u40 40),Z2700,Z2700⟩,⟨Z3732,(R Z7595 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z247,Z4116,Z247,Z247⟩,⟨Z1116,Z5292,Z1116,Z1116⟩,⟨(R u71 Z2013 71),(R (R Z5784 u106 106) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6675 u40 40),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4388 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1359,(R Z5401 u90 90),Z1359,Z1359⟩,⟨(R Z2320 u46 46),Z6056,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3331,Z6976,Z3331,Z3331⟩⟩,⟨⟨Z699,(R Z4679 u117 117),Z699,Z699⟩,⟨Z1656,Z5509,Z1656,Z1656⟩,⟨Z2589,(R Z6276 u40 40),Z2589,Z2589⟩,⟨Z3595,(R Z7333 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z869,Z5036,Z869,Z869⟩,⟨(R u68 Z1848 68),(R Z5673 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2741,Z6488,Z2741,Z2741⟩,⟨Z3776,(R (R Z7692 u28 28) u40 40),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R Z7745 u28 28),(R u1 Z18 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5209 u91 91),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1888,(R Z5715 u106 106),Z1888,Z1888⟩,⟨(R Z2851 u63 63),(R Z6542 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4239 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2082 u120 120),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3115,Z6887,Z3115,Z3115⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z4487,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1499,(R (R Z5439 u91 91) u117 117),Z1499,Z1499⟩,⟨Z2431,(R Z6132 u28 28),Z2431,Z2431⟩,⟨Z3425,Z7061,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),Z4931,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1724,(R (R Z5565 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2646,Z6336,Z2646,Z2646⟩,⟨Z3647,Z7466,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R Z7767 u28 28),(R u1 Z43 1)⟩,⟨Z1046,Z5245,Z1046,Z1046⟩,⟨Z1934,Z5741,Z1934,Z1934⟩,⟨(R u57 Z2940 57),Z6580,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4288 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1196,(R Z5361 u90 90),Z1196,Z1196⟩,⟨Z2198,(R Z5843 u117 117),Z2198,Z2198⟩,⟨(R u126 Z3195 126),Z6905,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z628,(R (R Z4553 u106 106) u107 107),Z628,Z628⟩,⟨Z1581,(R (R Z5465 u91 91) u106 106),Z1581,Z1581⟩,⟨Z2488,Z6192,Z2488,Z2488⟩,⟨Z3471,(R Z7153 u40 40),Z3471,Z3471⟩⟩,⟨⟨Z787,(R (R Z4962 u91 91) u117 117),Z787,Z787⟩,⟨(R Z1762 u106 106),(R Z5618 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2672 56),Z6394,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3707,(R Z7529 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z4079,(R Z7846 u40 40),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1095,(R Z5269 u106 106),Z1095,Z1095⟩,⟨Z1975,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2956 121),Z6638,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4336 u91 91) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2267 u12 12),Z5910,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3303 126),Z6937,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4633 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1639,(R Z5488 u91 91),Z1639,Z1639⟩,⟨(R u57 Z2525 57),Z6232,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3563,Z7270,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5011 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5652 u63 63) u127 127),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R Z2716 u84 84),Z6443,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3738,Z7628,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z269,(R Z4192 u90 90),Z269,Z269⟩,⟨Z1123,(R Z5299 u117 117),Z1123,Z1123⟩,⟨(R u71 Z2021 71),(R (R Z5792 u107 107) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z6681 u40 40),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z477 76),(R Z4408 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2342,Z6068,Z2342,Z2342⟩,⟨Z3372,(R Z6993 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z703,(R (R Z4691 u63 63) u127 127),Z703,Z703⟩,⟨(R u1 Z1663 1),(R (R Z5520 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6288,Z2607,Z2607⟩,⟨Z3609,(R (R Z7357 u28 28) u40 40),Z3609,Z3609⟩⟩,⟨⟨(R u20 Z879 20),(R Z5043 u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u68 Z1853 68),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u62 Z2777 62),(R Z6496 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3783,Z7697,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R Z7752 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z974 20),(R (R Z5218 u91 91) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1897,(R Z5719 u107 107),Z1897,Z1897⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6550 u28 28) u40 40),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4251 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z5343 u90 90) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),(R (R Z5822 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3119,(R Z6891 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z4519 u107 107),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u126 Z1541 126),(R Z5446 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2451 u127 127),(R Z6152 u40 40),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3441,Z7073,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4937 u90 90) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,Z5575,Z1734,Z1734⟩,⟨Z2658,Z6352,Z2658,Z2658⟩,⟨Z3656,(R Z7491 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3878,Z7801,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1060,Z5253,Z1060,Z1060⟩,⟨(R Z1949 u46 46),(R Z5748 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2944 57),Z6596,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4307 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R Z5367 u90 90),Z1210,Z1210⟩,⟨Z2243,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2243,Z2243⟩,⟨(R u126 Z3200 126),Z6921,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z635,(R (R Z4576 u106 106) u117 117),Z635,Z635⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5471 u91 91) u106 106),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2497,Z6202,Z2497,Z2497⟩,⟨Z3503,(R Z7166 u40 40),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z795 76),(R Z4975 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1766,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1766,Z1766⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6408,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3713,(R Z7578 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4088 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z5276 u63 63) u106 106) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z6648,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4356 u91 91) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R Z5388 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2288 76),Z6030,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3318,Z6947,Z3318,Z3318⟩⟩,⟨⟨Z681,(R (R Z4645 u63 63) u127 127),Z681,Z681⟩,⟨Z1643,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1643,Z1643⟩,⟨Z2560,Z6245,Z2560,Z2560⟩,⟨Z3569,Z7295,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z847 65),(R Z5023 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R (R Z5662 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2723,(R Z6456 u28 28),Z2723,Z2723⟩,⟨Z3754,(R Z7646 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z288,Z4199,Z288,Z288⟩,⟨Z1127,(R (R Z5306 u63 63) u127 127),Z1127,Z1127⟩,⟨Z2057,(R Z5797 u107 107),Z2057,Z2057⟩,⟨(R u57 Z3032 57),Z6690,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4423,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1461,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1461,Z1461⟩,⟨Z2347,Z6092,Z2347,Z2347⟩,⟨Z3382,Z7014,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4708 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z5538 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2612,Z6300,Z2612,Z2612⟩,⟨Z3614,(R Z7383 u40 40),Z3614,Z3614⟩⟩,⟨⟨Z909,(R (R Z5050 u63 63) u127 127),Z909,Z909⟩,⟨Z1858,(R (R Z5692 u63 63) u127 127),Z1858,Z1858⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6516 u40 40),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3801,(R Z7723 u40 40),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3820,Z7729,(R u1 Z9 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5197 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u68 Z1863 68),Z5700,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u126 Z2815 126),Z6525,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z293,(R Z4215 u106 106),Z293,Z293⟩,⟨(R u7 Z1137 7),(R (R Z5315 u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,(R (R Z5803 u107 107) u117 117),Z2071,Z2071⟩,⟨Z3071,Z6702,Z3071,Z3071⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z4464,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1485,(R (R (R Z5430 u63 63) u91 91) u127 127),Z1485,Z1485⟩,⟨(R u126 Z2390 126),Z6114,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3390,Z7037,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4732 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,Z6316,Z2623,Z2623⟩,⟨Z3620,Z7400,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R (R Z7760 u28 28) u40 40),(R u65 Z32 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R Z5234 u63 63) u127 127),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z1919,(R Z5728 u117 117),Z1919,Z1919⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6556 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4267 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5352 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2157 u46 46),(R Z5833 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6896 u40 40),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z609,Z4531,Z609,Z609⟩,⟨Z1558,(R Z5456 u91 91),Z1558,Z1558⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6168,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3449,(R Z7113 u40 40),Z3449,Z3449⟩⟩,⟨⟨Z774,(R Z4953 u91 91),Z774,Z774⟩,⟨Z1744,(R (R Z5586 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2664,Z6374,Z2664,Z2664⟩,⟨Z3668,(R Z7512 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4056,(R Z7825 u40 40),(R u65 Z68 65)⟩,⟨(R Z1075 u117 117),Z5261,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1963,(R (R Z5756 u106 106) u107 107),Z1963,Z1963⟩,⟨(R u121 Z2949 121),(R Z6611 u40 40),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4316 u91 91),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2250,(R Z5858 u117 117),Z2250,Z2250⟩,⟨(R u126 Z3205 126),Z6928,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z650,(R Z4592 u107 107),Z650,Z650⟩,⟨Z1614,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1614,Z1614⟩,⟨Z2505,(R Z6216 u40 40),Z2505,Z2505⟩,⟨Z3521,Z7203,Z3521,Z3521⟩⟩,⟨⟨Z800,(R Z4992 u106 106),Z800,Z800⟩,⟨Z1788,(R (R Z5637 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u20 Z2686 20),Z6416,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3725,(R (R Z7592 u28 28) u40 40),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4107 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,(R Z5288 u117 117),Z1109,Z1109⟩,⟨(R u71 Z2007 71),(R (R Z5779 u106 106) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2965,Z6668,Z2965,Z2965⟩⟩,⟨⟨Z450,Z4375,Z450,Z450⟩,⟨Z1352,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1352,Z1352⟩,⟨Z2313,Z6046,Z2313,Z2313⟩,⟨Z3323,(R Z6972 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z692,Z4668,Z692,Z692⟩,⟨Z1653,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1653,Z1653⟩,⟨Z2582,Z6264,Z2582,Z2582⟩,⟨Z3591,Z7308,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z856 65),Z5031,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1844 u4 4) u40 40),(R Z5670 u106 106),(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨Z2735,Z6480,Z2735,Z2735⟩,⟨Z3762,(R Z7688 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R Z7738 u28 28),(R u1 Z15 1)⟩,⟨Z943,(R (R Z5204 u90 90) u117 117),Z943,Z943⟩,⟨Z1873,(R Z5710 u106 106),Z1873,Z1873⟩,⟨Z2825,(R Z6534 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z298,Z4224,Z298,Z298⟩,⟨(R u7 Z1145 7),(R (R Z5319 u90 90) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2079 u120 120),(R Z5809 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6884,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z4471,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1496,(R (R Z5434 u91 91) u107 107),Z1496,Z1496⟩,⟨Z2423,Z6126,Z2423,Z2423⟩,⟨Z3417,Z7056,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z733 71),(R Z4927 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1712,Z1712⟩,⟨Z2635,(R Z6330 u40 40),Z2635,Z2635⟩,⟨Z3642,(R (R Z7448 u28 28) u40 40),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7764 u28 28),(R u1 Z40 1)⟩,⟨Z1030,Z5241,Z1030,Z1030⟩,⟨(R Z1923 u117 117),(R (R Z5737 u63 63) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2936 57),(R Z6568 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4276 u90 90) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,(R Z5357 u90 90),Z1184,Z1184⟩,⟨(R Z2162 u46 46),(R Z5839 u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6900,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z623,Z4547,Z623,Z623⟩,⟨(R Z1577 u63 63),(R Z5462 u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2482,Z6180,Z2482,Z2482⟩,⟨Z3458,(R Z7135 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z783 u12 12),(R Z4959 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1757,(R (R Z5607 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2668,Z6386,Z2668,Z2668⟩,⟨Z3674,(R Z7522 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4068,(R Z7836 u40 40),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5266,Z1082,Z1082⟩,⟨Z1972,(R Z5761 u106 106),Z1972,Z1972⟩,⟨(R u121 Z2953 121),Z6632,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R Z4328 u91 91),Z387,Z387⟩,⟨(R u57 Z1239 57),(R (R Z5377 u90 90) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,(R (R Z5868 u63 63) u127 127),Z2259,Z2259⟩,⟨(R u126 Z3209 126),Z6933,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z654,(R Z4615 u107 107),Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5484 u91 91) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6224,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3530,(R Z7243 u40 40),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),Z5000,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R (R Z5646 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2706,Z6434,Z2706,Z2706⟩,⟨Z3733,(R Z7596 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z261,(R (R Z4119 u63 63) u127 127),Z261,Z261⟩,⟨Z1118,(R Z5294 u117 117),Z1118,Z1118⟩,⟨(R u71 Z2016 71),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6676 u40 40),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),Z4396,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1360,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1360,Z1360⟩,⟨Z2334,Z6060,Z2334,Z2334⟩,⟨Z3333,(R Z6977 u40 40),Z3333,Z3333⟩⟩,⟨⟨Z700,(R Z4680 u117 117),Z700,Z700⟩,⟨Z1657,Z5513,Z1657,Z1657⟩,⟨Z2596,Z6280,Z2596,Z2596⟩,⟨Z3596,(R Z7338 u40 40),Z3596,Z3596⟩⟩,⟨⟨Z873,(R Z5038 u117 117),Z873,Z873⟩,⟨Z1849,(R Z5674 u107 107),Z1849,Z1849⟩,⟨Z2744,Z6492,Z2744,Z2744⟩,⟨Z3778,(R Z7693 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R Z7746 u28 28),(R u65 Z20 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z5210 u91 91),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1893,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1893,Z1893⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6543 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4240 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5326 u63 63) u90 90) u91 91) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2083,Z2083⟩,⟨Z3116,Z6888,Z3116,Z3116⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z4488,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u126 Z1530 126),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6136,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3427,Z7069,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),(R Z4933 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,(R Z5568 u117 117),Z1726,Z1726⟩,⟨Z2647,Z6340,Z2647,Z2647⟩,⟨Z3649,Z7472,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R Z7768 u28 28),(R u1 Z44 1)⟩,⟨Z1049,(R (R Z5246 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1943,(R (R Z5742 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u57 Z2941 57),(R Z6584 u40 40),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4291 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1197 56),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2207,Z5845,Z2207,Z2207⟩,⟨(R u126 Z3197 126),Z6918,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z629,(R (R Z4555 u106 106) u107 107),Z629,Z629⟩,⟨Z1582,(R (R Z5467 u91 91) u106 106),Z1582,Z1582⟩,⟨Z2489,(R Z6194 u28 28),Z2489,Z2489⟩,⟨Z3472,(R Z7163 u40 40),Z3472,Z3472⟩⟩,⟨⟨Z788,(R (R (R Z4965 u63 63) u91 91) u127 127),Z788,Z788⟩,⟨(R Z1763 u106 106),(R Z5619 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6400,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3708,Z7544,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z4080,(R Z7847 u40 40),(R u76 (R u68 Z185 68) 76)⟩,⟨(R Z1097 u30 30),(R Z5272 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1976,(R Z5768 u106 106),Z1976,Z1976⟩,⟨(R u121 Z2957 121),Z6642,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4340 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1250 57),(R (R Z5382 u90 90) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2285,Z5930,Z2285,Z2285⟩,⟨(R u126 Z3306 126),Z6939,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4636 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1640,(R Z5489 u91 91),Z1640,Z1640⟩,⟨(R u121 Z2535 121),Z6236,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R Z7285 u40 40),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z840 65),(R Z5015 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1816 u67 67) u107 107),Z5658,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6444,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3739,Z7631,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z270,(R Z4195 u91 91),Z270,Z270⟩,⟨Z1124,Z5301,Z1124,Z1124⟩,⟨(R u71 Z2022 71),(R Z5794 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),(R Z6682 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4416,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2344,Z6080,Z2344,Z2344⟩,⟨Z3373,(R (R Z6996 u28 28) u40 40),Z3373,Z3373⟩⟩,⟨⟨Z704,(R (R Z4692 u63 63) u127 127),Z704,Z704⟩,⟨(R u1 Z1666 1),Z5527,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,Z6292,Z2608,Z2608⟩,⟨Z3610,(R Z7359 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z881,Z5045,Z881,Z881⟩,⟨(R u68 Z1854 68),(R (R Z5686 u63 63) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u62 Z2780 62),Z6500,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3784,Z7698,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R Z7753 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z977 20),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1898,(R Z5720 u107 107),Z1898,Z1898⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6551 u28 28) u40 40),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4252 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5344 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z5824 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3120,Z6892,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z591 76),(R Z4520 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1542 126),(R Z5447 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6154,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3443,Z7075,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4942 u90 90) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,(R (R Z5576 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2660,Z6356,Z2660,Z2660⟩,⟨Z3661,Z7497,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3879,(R Z7803 u40 40),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,(R Z5254 u117 117),Z1070,Z1070⟩,⟨Z1951,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1951,Z1951⟩,⟨(R u57 Z2945 57),Z6600,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4308 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R Z5368 u90 90),Z1222,Z1222⟩,⟨Z2244,(R (R Z5852 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u126 Z3201 126),(R Z6922 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z644,(R Z4583 u106 106),Z644,Z644⟩,⟨(R Z1603 u127 127),(R (R (R (R Z5472 u63 63) u91 91) u106 106) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2501,Z6206,Z2501,Z2501⟩,⟨Z3505,Z7171,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z4978 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1767,(R Z5628 u117 117),Z1767,Z1767⟩,⟨(R u20 Z2681 20),(R Z6409 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3715,(R Z7588 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4095,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5278 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1993 7),(R Z5774 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z6652,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4363 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6032,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3319,Z6950,Z3319,Z3319⟩⟩,⟨⟨Z683,(R (R Z4647 u63 63) u127 127),Z683,Z683⟩,⟨Z1644,(R Z5494 u91 91),Z1644,Z1644⟩,⟨Z2563,Z6248,Z2563,Z2563⟩,⟨Z3570,(R Z7297 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),(R Z5024 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,(R (R Z5663 u106 106) u107 107),Z1821,Z1821⟩,⟨Z2725,Z6460,Z2725,Z2725⟩,⟨Z3756,(R (R Z7647 u28 28) u40 40),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z289,Z4200,Z289,Z289⟩,⟨Z1128,(R Z5308 u117 117),Z1128,Z1128⟩,⟨Z2058,(R (R Z5798 u107 107) u117 117),Z2058,Z2058⟩,⟨(R u57 Z3033 57),Z6692,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4431 u106 106),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1469 u30 30),(R Z5420 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2377 126),Z6100,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,Z7016,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R Z4716 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R (R Z5542 u106 106) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z6304,Z2613,Z2613⟩,⟨Z3615,(R Z7390 u40 40),Z3615,Z3615⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u68 Z1859 68),Z5693,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6518,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3803,(R Z7725 u40 40),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R Z7734 u28 28),(R u1 Z11 1)⟩,⟨Z917,(R (R Z5199 u90 90) u107 107),Z917,Z917⟩,⟨(R u68 Z1864 68),(R (R Z5701 u63 63) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u126 Z2816 126),Z6527,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z294,(R Z4216 u106 106),Z294,Z294⟩,⟨(R u7 Z1139 7),(R (R Z5316 u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2074,(R Z5805 u107 107),Z2074,Z2074⟩,⟨(R Z3092 u64 64),Z6708,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4465 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1487,(R Z5431 u91 91),Z1487,Z1487⟩,⟨(R u126 Z2394 126),Z6118,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3412,Z7038,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R Z4921 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5552 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,Z6320,Z2630,Z2630⟩,⟨Z3632,(R Z7413 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R (R Z7761 u28 28) u40 40),(R u65 Z33 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),Z5235,(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R Z1920 u117 117),Z5730,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z6558 u28 28),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4268 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R (R Z5353 u90 90) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2159 u46 46),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6897,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z615,(R Z4537 u117 117),Z615,Z615⟩,⟨Z1564,(R Z5457 u91 91),Z1564,Z1564⟩,⟨(R (R Z2477 u46 46) u64 64),Z6172,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3452,(R Z7123 u40 40),Z3452,Z3452⟩⟩,⟨⟨(R Z779 u12 12),(R Z4954 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1750,(R (R Z5597 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2665,Z6380,Z2665,Z2665⟩,⟨Z3670,Z7513,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4059 u90 90),(R Z7826 u40 40),(R u65 Z69 65)⟩,⟨Z1076,Z5262,Z1076,Z1076⟩,⟨Z1965,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1965,Z1965⟩,⟨(R u121 Z2950 121),Z6614,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4319 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5374 u90 90) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2253,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3206 126),Z6929,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z651,(R Z4595 u107 107),Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5479 u91 91) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2506,Z6218,Z2506,Z2506⟩,⟨Z3524,(R Z7217 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z803 76),(R Z4993 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1789,Z5638,Z1789,Z1789⟩,⟨Z2694,Z6424,Z2694,Z2694⟩,⟨Z3727,(R Z7593 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4108 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,Z5290,Z1112,Z1112⟩,⟨(R u71 Z2010 71),(R Z5781 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6672,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z459,(R Z4383 u106 106),Z459,Z459⟩,⟨Z1353,(R Z5397 u90 90),Z1353,Z1353⟩,⟨(R Z2316 u46 46),Z6048,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3324,Z6973,Z3324,Z3324⟩⟩,⟨⟨Z693,(R (R Z4671 u63 63) u127 127),Z693,Z693⟩,⟨Z1654,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1654,Z1654⟩,⟨Z2585,Z6268,Z2585,Z2585⟩,⟨Z3593,Z7309,Z3593,Z3593⟩⟩,⟨⟨Z859,(R Z5032 u117 117),Z859,Z859⟩,⟨Z1845,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1845,Z1845⟩,⟨Z2738,Z6484,Z2738,Z2738⟩,⟨Z3763,(R Z7689 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R Z7739 u28 28),(R u1 Z16 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z5206 u90 90),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1879,(R Z5712 u106 106),Z1879,Z1879⟩,⟨(R u56 Z2826 56),(R Z6536 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4228,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R (R Z5320 u90 90) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3102,Z6885,Z3102,Z3102⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R Z4473 u106 106),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1497,(R Z5436 u91 91),Z1497,Z1497⟩,⟨(R Z2425 u63 63),Z6128,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3422,(R Z7058 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),Z4929,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1720,Z5559,Z1720,Z1720⟩,⟨Z2644,(R Z6332 u40 40),Z2644,Z2644⟩,⟨Z3644,(R Z7451 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7765 u28 28),(R u1 Z41 1)⟩,⟨Z1032,Z5242,Z1032,Z1032⟩,⟨Z1924,Z5738,Z1924,Z1924⟩,⟨(R u57 Z2938 57),Z6572,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4279 u90 90) u107 107),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u20 Z1193 20),(R Z5358 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2194,Z5841,Z2194,Z2194⟩,⟨(R u62 Z3181 62),Z6901,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z625,Z4548,Z625,Z625⟩,⟨(R Z1578 u63 63),(R (R (R Z5463 u63 63) u91 91) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2485,Z6184,Z2485,Z2485⟩,⟨Z3469,(R Z7140 u40 40),Z3469,Z3469⟩⟩,⟨⟨(R Z784 u12 12),(R Z4960 u91 91),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1759 u106 106),(R Z5615 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u20 Z2670 20),Z6387,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3675,(R (R Z7526 u28 28) u40 40),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4075,(R Z7844 u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1083,(R (R Z5267 u63 63) u127 127),Z1083,Z1083⟩,⟨Z1973,(R (R Z5764 u106 106) u117 117),Z1973,Z1973⟩,⟨(R u121 Z2954 121),(R Z6634 u40 40),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4332 u91 91) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2264 u12 12),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3210 126),Z6934,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z657,(R Z4616 u107 107),Z657,Z657⟩,⟨Z1637,(R Z5486 u91 91),Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z6226,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,(R (R Z7252 u28 28) u40 40),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5001 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5648 u117 117),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6436,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3735,(R Z7623 u40 40),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4120 u63 63) u127 127),Z267,Z267⟩,⟨Z1119,Z5296,Z1119,Z1119⟩,⟨(R u71 Z2018 71),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6678 u40 40),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z464 u12 12),Z4399,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1363 u28 28),(R (R Z5404 u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,(R Z6062 u28 28),Z2336,Z2336⟩,⟨Z3335,Z6979,Z3335,Z3335⟩⟩,⟨⟨Z701,Z4688,Z701,Z701⟩,⟨Z1658,Z5516,Z1658,Z1658⟩,⟨Z2598,Z6281,Z2598,Z2598⟩,⟨Z3606,Z7342,Z3606,Z3606⟩⟩,⟨⟨(R u20 Z875 20),Z5040,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1850,(R (R Z5676 u107 107) u117 117),Z1850,Z1850⟩,⟨Z2772,(R Z6494 u28 28),Z2772,Z2772⟩,⟨Z3780,(R Z7695 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R (R Z7749 u28 28) u40 40),(R u65 Z21 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5211 u91 91),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1894,(R Z5717 u107 107),Z1894,Z1894⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6548 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4247,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),Z5818,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3117,Z6889,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4511 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1535 126),(R (R Z5444 u91 91) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2449 u107 107),Z6142,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3428,Z7070,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),Z4935,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,Z5570,Z1729,Z1729⟩,⟨Z2648,Z6342,Z2648,Z2648⟩,⟨Z3651,(R Z7482 u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R Z7787 u40 40),(R u1 Z45 1)⟩,⟨Z1051,(R Z5248 u106 106),Z1051,Z1051⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5743 u117 117),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u57 Z2942 57),Z6588,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4292 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1199 20),(R (R Z5363 u90 90) u106 106),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2210,(R (R Z5846 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u126 Z3198 126),Z6919,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z631,(R (R Z4556 u106 106) u107 107),Z631,Z631⟩,⟨(R Z1600 u91 91),(R (R Z5468 u91 91) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2490,(R Z6196 u28 28),Z2490,Z2490⟩,⟨Z3500,(R Z7164 u40 40),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z790 76),Z4968,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1764 u106 106),(R Z5620 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2677 56),Z6404,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3710,Z7561,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4084 u106 106),(R Z7848 u40 40),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1098 u30 30),(R (R Z5273 u106 106) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,(R (R Z5770 u106 106) u117 117),Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z6644,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4344 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1251 57),(R (R Z5383 u90 90) u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u76 Z2286 76),Z5947,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6940,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z679,Z4643,Z679,Z679⟩,⟨Z1641,(R (R Z5490 u91 91) u117 117),Z1641,Z1641⟩,⟨(R u121 Z2541 121),Z6240,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7286 u40 40),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z843 65),(R Z5019 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5659 u117 117),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6448,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3741,(R Z7633 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z272,(R Z4196 u91 91),Z272,Z272⟩,⟨Z1125,(R (R Z5302 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u71 Z2023 71),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),(R Z6683 u40 40),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,(R (R Z4419 u63 63) u127 127),Z493,Z493⟩,⟨Z1447,(R (R Z5413 u90 90) u117 117),Z1447,Z1447⟩,⟨Z2345,(R Z6084 u40 40),Z2345,Z2345⟩,⟨Z3375,(R Z6999 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z705,Z4704,Z705,Z705⟩,⟨(R u1 Z1672 1),(R (R Z5531 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2610,Z6294,Z2610,Z2610⟩,⟨Z3611,(R Z7360 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z882,(R (R Z5046 u63 63) u127 127),Z882,Z882⟩,⟨Z1855,(R Z5689 u117 117),Z1855,Z1855⟩,⟨(R u62 Z2781 62),Z6512,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3786,Z7701,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3858,(R (R Z7754 u28 28) u40 40),(R u65 Z29 65)⟩,⟨(R u20 Z983 20),Z5222,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1899,(R (R Z5721 u107 107) u117 117),Z1899,Z1899⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6552 u28 28) u40 40),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4256 u90 90) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5346 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R (R Z5827 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3121,Z6893,Z3121,Z3121⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z4524,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R u126 Z1546 126),(R Z5449 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6160,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3445,Z7076,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z751 71),(R Z4946 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1736,(R Z5577 u117 117),Z1736,Z1736⟩,⟨Z2661,Z6360,Z2661,Z2661⟩,⟨Z3663,Z7501,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3881,(R Z7809 u40 40),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1072 u117 117),(R (R Z5257 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1954,(R (R Z5752 u63 63) u127 127),Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z6602,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),(R (R Z5369 u90 90) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2245,(R Z5853 u117 117),Z2245,Z2245⟩,⟨(R u126 Z3202 126),Z6923,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z646,(R Z4584 u106 106),Z646,Z646⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5473 u91 91) u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2502,Z6208,Z2502,Z2502⟩,⟨Z3509,Z7173,Z3509,Z3509⟩⟩,⟨⟨(R u76 Z797 76),Z4983,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1770,(R (R Z5631 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u56 Z2683 56),(R Z6410 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3716,(R Z7589 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4096,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5279 u107 107),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R (R Z5775 u106 106) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z6656 u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4364 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5392 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2295,Z6036,Z2295,Z2295⟩,⟨Z3320,Z6959,Z3320,Z3320⟩⟩,⟨⟨Z686,(R (R Z4648 u63 63) u127 127),Z686,Z686⟩,⟨Z1649,(R (R Z5495 u91 91) u117 117),Z1649,Z1649⟩,⟨Z2566,Z6252,Z2566,Z2566⟩,⟨Z3572,Z7298,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5025 u107 107) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,(R Z5665 u106 106),Z1826,Z1826⟩,⟨Z2726,Z6468,Z2726,Z2726⟩,⟨Z3758,(R Z7680 u40 40),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z290,Z4203,Z290,Z290⟩,⟨Z1129,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1129,Z1129⟩,⟨Z2061,(R Z5800 u107 107),Z2061,Z2061⟩,⟨(R u57 Z3034 57),Z6694,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,(R Z4435 u107 107),Z519,Z519⟩,⟨(R Z1470 u30 30),(R Z5423 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2382 126),Z6104,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,Z7018,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z5544 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2614,Z6308,Z2614,Z2614⟩,⟨Z3616,(R Z7391 u40 40),Z3616,Z3616⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5056 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u68 Z1860 68),Z5696,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u62 Z2789 62),Z6519,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3805,(R Z7726 u40 40),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3824,(R (R Z7736 u28 28) u40 40),(R u1 Z12 1)⟩,⟨(R u20 Z919 20),(R Z5200 u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1865,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1865,Z1865⟩,⟨(R u126 Z2818 126),Z6528,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z295,(R Z4220 u107 107),Z295,Z295⟩,⟨(R u7 Z1141 7),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u120 120),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6710,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R Z4467 u63 63) u127 127),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1490,(R Z5432 u91 91),Z1490,Z1490⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨Z3413,(R Z7048 u40 40),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R Z4922 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R (R Z5555 u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6324,Z2632,Z2632⟩,⟨Z3633,(R Z7424 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3863,(R (R Z7762 u28 28) u40 40),(R (R u65 Z34 65) u67 67)⟩,⟨Z1023,(R Z5238 u107 107),Z1023,Z1023⟩,⟨(R Z1921 u117 117),(R (R Z5731 u63 63) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6560 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4272 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,(R (R Z5354 u90 90) u107 107),Z1177,Z1177⟩,⟨Z2160,(R (R Z5837 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6898,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z620,(R Z4539 u117 117),Z620,Z620⟩,⟨Z1565,(R Z5459 u91 91),Z1565,Z1565⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6176,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3454,(R (R Z7132 u28 28) u40 40),Z3454,Z3454⟩⟩,⟨⟨(R Z780 u12 12),(R Z4955 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1751,Z5601,Z1751,Z1751⟩,⟨Z2666,(R Z6382 u40 40),Z2666,Z2666⟩,⟨Z3671,Z7518,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4060 u90 90),Z7828,(R u65 Z70 65)⟩,⟨Z1077,Z5263,Z1077,Z1077⟩,⟨Z1966,(R (R Z5759 u106 106) u107 107),Z1966,Z1966⟩,⟨(R u121 Z2951 121),Z6620,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4325 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5375 u90 90) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2254,(R (R Z5862 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u126 Z3207 126),Z6930,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z652,(R Z4596 u107 107),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5480 u63 63) u91 91) u107 107) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6220,Z2507,Z2507⟩,⟨Z3525,(R Z7228 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z808,Z4997,Z808,Z808⟩,⟨Z1790,(R (R Z5642 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2695,Z6428,Z2695,Z2695⟩,⟨Z3729,(R Z7594 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4115,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5291 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6674 u40 40),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z460,(R Z4387 u107 107),Z460,Z460⟩,⟨Z1358,(R (R Z5399 u90 90) u117 117),Z1358,Z1358⟩,⟨(R Z2318 u46 46),Z6052,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3326,Z6974,Z3326,Z3326⟩⟩,⟨⟨Z695,(R (R Z4672 u63 63) u127 127),Z695,Z695⟩,⟨Z1655,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1655,Z1655⟩,⟨Z2586,Z6272,Z2586,Z2586⟩,⟨Z3594,(R Z7322 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z864,(R (R Z5035 u63 63) u127 127),Z864,Z864⟩,⟨Z1846,(R Z5672 u107 107),Z1846,Z1846⟩,⟨Z2740,Z6486,Z2740,Z2740⟩,⟨Z3764,(R Z7690 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R (R Z7743 u28 28) u40 40),(R u1 Z17 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1885,(R (R Z5713 u106 106) u117 117),Z1885,Z1885⟩,⟨Z2838,(R Z6538 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z305 7),Z4231,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R (R Z5321 u90 90) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u120 120),(R (R Z5812 u107 107) u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3114,Z6886,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z584 76),(R Z4480 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1498,(R Z5437 u91 91),Z1498,Z1498⟩,⟨Z2429,(R Z6130 u28 28),Z2429,Z2429⟩,⟨Z3424,Z7059,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),Z4930,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,(R Z5562 u117 117),Z1723,Z1723⟩,⟨Z2645,Z6334,Z2645,Z2645⟩,⟨Z3645,(R Z7463 u40 40),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z7766 u28 28),(R u1 Z42 1)⟩,⟨Z1044,(R Z5243 u117 117),Z1044,Z1044⟩,⟨Z1931,(R Z5739 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6576,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R Z4284 u90 90),Z334,Z334⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5359 u90 90) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2196,(R (R Z5842 u63 63) u127 127),Z2196,Z2196⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6902,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z626,(R (R Z4551 u63 63) u127 127),Z626,Z626⟩,⟨(R Z1579 u63 63),(R (R (R Z5464 u91 91) u106 106) u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2487,Z6188,Z2487,Z2487⟩,⟨Z3470,Z7150,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z785 76),(R Z4961 u91 91),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1760 u106 106),(R (R (R Z5616 u63 63) u106 106) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2671 56),Z6392,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3677,(R Z7527 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4076,(R Z7845 u40 40),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5268 u106 106) u107 107),Z1088,Z1088⟩,⟨Z1974,(R Z5766 u106 106),Z1974,Z1974⟩,⟨(R u121 Z2955 121),(R Z6636 u40 40),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4335 u91 91) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R (R Z5380 u90 90) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2266 u12 12),Z5902,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 Z3302 126),(R Z6936 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z663,(R (R (R Z4619 u63 63) u107 107) u127 127),Z663,Z663⟩,⟨Z1638,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1638,Z1638⟩,⟨(R u57 Z2524 57),Z6228,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3534,(R Z7255 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z819 1),(R Z5008 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1814 u67 67),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6440,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3737,Z7627,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z268,(R Z4191 u90 90),Z268,Z268⟩,⟨Z1121,(R (R Z5297 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u71 Z2019 71),(R Z5789 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6680 u40 40),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4400,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1365 u28 28),(R Z5406 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2339,(R Z6064 u28 28),Z2339,Z2339⟩,⟨Z3341,Z6983,Z3341,Z3341⟩⟩,⟨⟨Z702,(R (R Z4689 u63 63) u127 127),Z702,Z702⟩,⟨Z1659,(R Z5517 u117 117),Z1659,Z1659⟩,⟨Z2602,Z6284,Z2602,Z2602⟩,⟨Z3608,(R Z7348 u40 40),Z3608,Z3608⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5041 u63 63) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u68 Z1851 68),(R Z5678 u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6495 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3782,(R Z7696 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R Z7750 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z971 20),(R Z5217 u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1895,(R Z5718 u107 107),Z1895,Z1895⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6549 u28 28) u40 40),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4248,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5341 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z5819 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3118,Z6890,Z3118,Z3118⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z4516 u106 106),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u126 Z1536 126),(R (R Z5445 u91 91) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6148,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3430,(R Z7072 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4936 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1732,(R Z5573 u117 117),Z1732,Z1732⟩,⟨Z2649,Z6348,Z2649,Z2649⟩,⟨Z3653,Z7489,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3877,(R Z7789 u40 40),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1054,(R Z5249 u107 107),Z1054,Z1054⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5746 u63 63) u127 127),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z2943 57),Z6592,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4300 u90 90) u117 117),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5364 u90 90) u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2242,(R Z5848 u117 117),Z2242,Z2242⟩,⟨(R u126 Z3199 126),Z6920,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z632,(R Z4564 u106 106),Z632,Z632⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5469 u91 91) u106 106) u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2491,Z6200,Z2491,Z2491⟩,⟨Z3501,(R Z7165 u40 40),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z791 76),Z4971,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1765,(R Z5623 u107 107),Z1765,Z1765⟩,⟨(R u56 Z2678 56),Z6407,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3712,(R Z7568 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z194,(R Z4087 u107 107),Z194,Z194⟩,⟨(R Z1100 u30 30),(R Z5275 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5772 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),Z6646,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4348 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R (R Z5384 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2287 76),Z5950,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3317,Z6942,Z3317,Z3317⟩⟩,⟨⟨Z680,Z4644,Z680,Z680⟩,⟨Z1642,(R Z5492 u91 91),Z1642,Z1642⟩,⟨(R u121 Z2542 121),Z6244,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z7294,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5661,Z1818,Z1818⟩,⟨Z2722,Z6452,Z2722,Z2722⟩,⟨Z3752,Z7634,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z287,Z4197,Z287,Z287⟩,⟨Z1126,(R Z5303 u117 117),Z1126,Z1126⟩,⟨Z2024,(R Z5796 u107 107),Z2024,Z2024⟩,⟨(R u57 Z3022 57),(R Z6688 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4420 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1459,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1459,Z1459⟩,⟨Z2346,Z6086,Z2346,Z2346⟩,⟨Z3376,(R Z7011 u40 40),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4707 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5534,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6296,Z2611,Z2611⟩,⟨Z3613,Z7379,Z3613,Z3613⟩⟩,⟨⟨Z897,(R Z5047 u117 117),Z897,Z897⟩,⟨(R u68 Z1857 68),Z5691,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6515 u40 40),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3789,(R Z7713 u40 40),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3859,(R Z7757 u28 28),(R u65 Z30 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5227,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1902,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1902,Z1902⟩,⟨(R u56 Z2885 56),(R Z6554 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4260 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5347 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5828 u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3123,Z6894,Z3123,Z3123⟩⟩,⟨⟨(R u76 Z595 76),Z4527,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1553,(R (R Z5450 u91 91) u117 117),Z1553,Z1553⟩,⟨Z2454,Z6162,Z2454,Z2454⟩,⟨Z3446,(R Z7077 u40 40),Z3446,Z3446⟩⟩,⟨⟨Z754,(R (R (R Z4951 u63 63) u90 90) u127 127),Z754,Z754⟩,⟨Z1737,(R (R Z5580 u63 63) u127 127),Z1737,Z1737⟩,⟨Z2662,(R Z6362 u28 28),Z2662,Z2662⟩,⟨Z3665,(R Z7502 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3898,Z7813,(R u65 Z66 65)⟩,⟨(R Z1073 u117 117),(R Z5258 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1957,(R (R Z5754 u106 106) u107 107),Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z6608,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5371 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2247,Z5855,Z2247,Z2247⟩,⟨(R u126 Z3203 126),Z6925,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z647,(R (R (R Z4587 u63 63) u106 106) u127 127),Z647,Z647⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5474 u91 91) u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2503,Z6212,Z2503,Z2503⟩,⟨Z3512,Z7185,Z3512,Z3512⟩⟩,⟨⟨Z798,Z4986,Z798,Z798⟩,⟨Z1773,(R Z5634 u117 117),Z1773,Z1773⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6411 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3718,(R Z7590 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4099,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5283 u107 107),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5777 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z6660,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,(R (R (R Z4368 u63 63) u91 91) u127 127),Z436,Z436⟩,⟨(R Z1312 u28 28),(R (R Z5393 u90 90) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2308,Z6040,Z2308,Z2308⟩,⟨Z3321,(R Z6961 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z687,Z4656,Z687,Z687⟩,⟨Z1650,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1650,Z1650⟩,⟨Z2576,(R Z6256 u28 28),Z2576,Z2576⟩,⟨Z3574,Z7300,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z853 65),(R Z5027 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,(R Z5666 u106 106),Z1832,Z1832⟩,⟨Z2731,Z6472,Z2731,Z2731⟩,⟨Z3759,(R Z7681 u40 40),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z291,Z4208,Z291,Z291⟩,⟨(R u7 Z1132 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2067,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2067,Z2067⟩,⟨(R u121 Z3046 121),Z6698,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z4447,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R Z1472 u30 30),(R Z5426 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2384 126),Z6108,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,Z7024,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R (R Z5547 u106 106) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R Z6310 u28 28),Z2619,Z2619⟩,⟨Z3618,Z7396,Z3618,Z3618⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5193 u90 90) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1861,(R (R Z5697 u63 63) u127 127),Z1861,Z1861⟩,⟨(R u62 Z2790 62),Z6520,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3806,Z7727,Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32370 ok32370)
