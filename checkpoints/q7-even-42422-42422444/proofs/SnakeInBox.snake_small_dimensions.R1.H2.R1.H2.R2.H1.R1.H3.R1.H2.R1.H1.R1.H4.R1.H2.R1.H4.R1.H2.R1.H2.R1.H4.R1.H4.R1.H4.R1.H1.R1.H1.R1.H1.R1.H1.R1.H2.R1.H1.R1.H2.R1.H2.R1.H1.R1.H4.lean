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
private def s31372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 1071978769453793374) (lf 57349)) (node (lf 94569074278532) (lf 8043699245025388494892) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 123152416637012) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040706222) (lf 1103512766159634536) (lf 16040706222) (lf 16040706222))) (node (node (lf 112710479126669) (lf 125353654517812) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 688180) (lf 7449468971) (lf 7449468971)) (node (lf 48934106587159) (lf 1130484879725854732) (lf 48934106587159) (lf 48934106587159)) (node (lf 9187586568371679461560) (lf 5903633724897170210836) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10256632915856606773254) (lf 13690830859) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227824150619963546) (lf 123152416636982) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 1130507970409906202) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 8560199059796312801302) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 864776895999770652) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 8265060189303468556360) (lf 55530505183301) (lf 55530505183301)) (node (lf 8781695141208057757862) (lf 1130525563669954602) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211601) (lf 7969786164642314584102) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597573) (lf 918820095219302428) (lf 8781650085962545086532) (lf 1597573)) (node (lf 1333122667527847972) (lf 981879283881033772) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 990904631520952460) (lf 1026943867054456918) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811091) (lf 8559955859918876213260) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 123154631229494) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 15301640244) (lf 4362477615) (lf 4362477615)) (node (lf 66526426882121) (lf 1130491477332590612) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105565) (lf 7969714097152671875092) (lf 2105565) (lf 2105565))) (node (node (lf 1777825) (lf 119856096428122) (lf 1777825) (lf 1777825)) (node (lf 11732412989545260630046) (lf 109963645616186) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 1130507970812559392) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 999900282681540634) (lf 3227943) (lf 3227943))) (node (node (lf 12819095703) (lf 1026906483659014172) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878448541828) (lf 119860189937736) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 991337) (lf 1103509463866605616) (lf 991337) (lf 991337)) (node (lf 3342681) (lf 8781559997477323096102) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1351813) (lf 94561624227851) (lf 1351813) (lf 1351813)) (node (lf 837765199679471754) (lf 109955995058228) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893198023) (lf 1026940568922259546) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 6272613637970259607564) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 102261695397895) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 105560230330422) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844703002698) (lf 1130531059751780372) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3219847) (lf 7305793440084505690132) (lf 3219847) (lf 3219847))) (node (node (lf 120409073885339) (lf 15301959780) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389089) (lf 8412724206189379584058) (lf 106115691389089) (lf 106115691389089)) (node (lf 107598678076773038304280612) (lf 1130507971080994852) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408183) (lf 972878685319921696) (lf 3408183) (lf 3408183))) (node (node (lf 10805813393) (lf 1035913683316555804) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964805) (lf 13690896460) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076801099) (lf 138004682702958) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424613) (lf 882806693846089776) (lf 3424613) (lf 3424613)))) (node (node (node (lf 106507) (lf 1116987274916986924) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 1008916274136809524) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1035953265735155812) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7010555458514021908492) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 109960491614280) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 125351037141046) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304989) (lf 1130512368188047382) (lf 15101304989) (lf 15101304989)) (node (lf 3326221) (lf 7969786155846221561878) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638235) (lf 85765531271196) (lf 103914654638235) (lf 103914654638235)) (node (lf 5033730115) (lf 1116998268757901376) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 1130511269750145062) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 6494019616045590200356) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 7527109346167288709164) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 1035940071595622476) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 1130525565549002822) (lf 7315693645) (lf 7315693645)) (node (lf 3482023) (lf 972881985465417790) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3506557) (lf 7969885257028256448574) (lf 155655)) (node (lf 1368103) (lf 918828889097732140) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 125351439925332) (lf 1679437) (lf 1679437)) (node (lf 7449944113) (lf 5903624713299868942348) (lf 7449944113) (lf 7449944113))) (node (node (lf 112711552835717) (lf 425991) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 136347495612468) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470535) (lf 1103472078054785036) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007707) (lf 6125012668180596998164) (lf 1007707) (lf 1007707))) (node (node (lf 10604437650) (lf 9329000532) (lf 10604437650) (lf 10604437650)) (node (lf 12685107373) (lf 15301640246) (lf 12685107373) (lf 12685107373)) (node (lf 6510288929) (lf 999883787524096026) (lf 6510288929) (lf 6510288929)) (node (lf 3277083) (lf 6125039693076896153626) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 105563585773596) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 112163608428616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 134702523875376) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 909828290939273254) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 1008892084880637963) (lf 8560262136579375169606) (lf 1335443)) (node (lf 1400875) (lf 1008900881645305900) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 15033172054) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023669) (lf 6272568601973985820684) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 136348770959414) (lf 1695889) (lf 1695889)) (node (lf 4362477613) (lf 16643981364) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769417) (lf 1130496974890811412) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007229) (lf 828753600833699860) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 14630871130) (lf 1269787) (lf 1269787)) (node (lf 105565935583406) (lf 102260353433658) (lf 105565935583406) (lf 105565935583406)) (node (lf 7181459491) (lf 1130514567882424352) (lf 7181459491) (lf 7181459491)) (node (lf 3195179) (lf 6272631663363885400096) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 1116978477548617756) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 8486529204579442917448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608659657) (lf 134702926594110) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490139) (lf 8781650069469870669862) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 125351036895284) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 1117012562409242714) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 7969714092754625363980) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 12483387450) (lf 10805715085) (lf 10805715085)) (node (lf 3691405331) (lf 1035937872303685686) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066955) (lf 1130491477466808342) (lf 122610245066955) (lf 122610245066955)) (node (lf 3285391) (lf 5903651740395191353366) (lf 3285391) (lf 3285391))) (node (node (lf 8043618172539944263818) (lf 868363) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557171361) (lf 1026922976736215098) (lf 106115557171361) (lf 106115557171361)) (node (lf 125909316706469) (lf 972867687720615972) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473723) (lf 8191210140623480274976) (lf 3473723) (lf 3473723))) (node (node (lf 123705863938193) (lf 864785690750517292) (lf 123705863938193) (lf 123705863938193)) (node (lf 57730333745223) (lf 112157300277324) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176133265261609034) (lf 1130522266477199422) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359079) (lf 1071957878195994672) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1155211) (lf 9328574516) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486564) (lf 13422362676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586627) (lf 15301689444) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 882806691430170636) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 112159514853452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 688182) (lf 16644571321) (lf 16644571321)) (node (lf 12913153249393756520526) (lf 1103503964563554326) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3260687) (lf 972878684648833046) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230797) (lf 918820090991263772) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 12885606464) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 1130522264866586662) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 7010555471708161441828) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 7379562415175108132908) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 13691076684) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1130522267282505802) (lf 15906676909) (lf 15906676909)) (node (lf 3506547) (lf 891820490707484740) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548875) (lf 774704907143184412) (lf 7969903271426765963326) (lf 548875)) (node (lf 126455515504802) (lf 981879282807242796) (lf 126455515504802) (lf 126455515504802)) (node (lf 5167947789) (lf 15435874388) (lf 5167947789) (lf 5167947789)) (node (lf 1657385143260479536) (lf 6493920523659648335884) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7527046280383705464964) (lf 105557411676171) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 1117012562409111604) (lf 11745452199) (lf 11745452199)) (node (lf 65426780905495) (lf 1130500272888872972) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007725) (lf 7305604288900155785236) (lf 1007725) (lf 1007725))) (node (node (lf 1515671) (lf 1138772) (lf 1515671) (lf 1515671)) (node (lf 12684992669) (lf 16643981366) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490593) (lf 1103472079396962336) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440925) (lf 7305631313796454940698) (lf 3440925) (lf 3440925))) (node (node (lf 6375858207) (lf 8486403079600620503068) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 109958277005384) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047274569) (lf 1103489672657010736) (lf 7047274569) (lf 7047274569)) (node (lf 3490133) (lf 1071957877524906022) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 85769020735499) (lf 8781695123058330501190) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 9150611975841031946284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 778319) (lf 15301640278) (lf 778319) (lf 778319)) (node (lf 2007219) (lf 6125012663782550487052) (lf 2007219) (lf 2007219))) (node (node (lf 1433759) (lf 102260219002891) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 981886979388424246) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136904298930377) (lf 138001058529300) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445858999802391134396) (lf 7305703368091958116372) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 85232590831888008332066826) (lf 1117015862219309152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844126878) (lf 12482936890) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504007363) (lf 1130525562998865952) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 828753601639006240) (lf 3522861) (lf 3522861))) (node (node (lf 10625756967207516225564) (lf 119857237147676) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 127007486189767) (lf 9150620998433449492552) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108541542600) (lf 138002266783818) (lf 128108541542600) (lf 128108541542600)) (node (lf 3277151) (lf 972878685991010346) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 94567328809004) (lf 188423) (lf 188423)) (node (lf 11068262641749675245580) (lf 918839882200645684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 647245) (lf 1026943867457142880) (lf 647245) (lf 647245)) (node (lf 958517) (lf 6272640659568023879692) (lf 958517) (lf 958517))) (node (node (lf 11879587985) (lf 1026926274868150283) (lf 11879587985) (lf 11879587985)) (node (lf 1387172460461703188) (lf 981896874993221686) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029675162) (lf 1130496975025029142) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 8560009908611962896406) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236565) (lf 774704901438930972) (lf 18143888236565) (lf 18143888236565)) (node (lf 7121298999747529801888) (lf 126456320278586) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9003074085041039229124) (lf 1130534359360454692) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277119) (lf 8560172043696106668064) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 1116987273641361452) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 9150566957436944203852) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 1130534361105285182) (lf 1941613) (lf 1941613)) (node (lf 3441003) (lf 7969885249331675054128) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1155085) (lf 109960491499572) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1117004865827602484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119860928987282) (lf 16643981418) (lf 119860928987282) (lf 119860928987282)) (node (lf 1693419988130267224) (lf 7305766414088694906892) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 46732801122309) (lf 1008918473160097803) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957909034) (lf 7114244150) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025195727) (lf 1130534358420930582) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195157) (lf 7305766419586253045782) (lf 3195157) (lf 3195157))) (node (node (lf 6936696433977169445004) (lf 1035913683047727132) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161600707) (lf 123158187999296) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 1130531060959739942) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 891813892295540772) (lf 3342663) (lf 3342663))) (node (node (lf 3557138469) (lf 9150449846254446313516) (lf 3557138469) (lf 3557138469)) (node (lf 58829979607107) (lf 7114244180) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960551) (lf 1130534361910591562) (lf 7449960551) (lf 7449960551)) (node (lf 3424633) (lf 972886383511928902) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755301926486044) (lf 8781695118660283990078) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 11543412780) (lf 3288653861) (lf 3288653861)) (node (lf 121509793849485) (lf 1008926169741606998) (lf 121509793849485) (lf 121509793849485)) (node (lf 974899) (lf 7305577262904345001996) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 9328820278) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 1117015860944044084) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 1130525561656688652) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056413) (lf 828750302298767380) (lf 2056413) (lf 2056413))) (node (node (lf 1515669) (lf 9329000534) (lf 1515669) (lf 1515669)) (node (lf 35738356211743) (lf 864793390150582330) (lf 35738356211743) (lf 35738356211743)) (node (lf 1153045214564941984) (lf 1130496975696117792) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211553) (lf 828753601236353050) (lf 3211553) (lf 3211553))) (node (node (lf 14966595743) (lf 918820093004709916) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878649893058) (lf 1026930672914841672) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 860261) (lf 1103500667773452336) (lf 860261) (lf 860261)) (node (lf 3178841) (lf 7453376409769309945894) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630683653) (lf 10469212171) (lf 8781695132953935151192) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 1116987273641803820) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 16643981398) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 7010456379322219577356) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 1008908577555300359) (lf 1187857) (lf 1187857)) (node (lf 105564995960976) (lf 900825483422728246) (lf 105564995960976) (lf 105564995960976)) (node (lf 136354476007624) (lf 1103500665894404116) (lf 136354476007624) (lf 136354476007624)) (node (lf 141303889002688) (lf 1044936278552674324) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 102815008792731) (lf 125353654567012) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028256) (lf 12482953274) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930162520133) (lf 1130496975964553252) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473717) (lf 7305703374689027883040) (lf 3473717) (lf 3473717))) (node (node (lf 10805829789) (lf 123155772080156) (lf 10805829789) (lf 10805829789)) (node (lf 126457663258823) (lf 1008918473160163404) (lf 126457663258823) (lf 126457663258823)) (node (lf 61030211084363) (lf 134705074077790) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490145) (lf 8560262121186212380714) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646725) (lf 1008900883859898412) (lf 1646725) (lf 1646725)) (node (lf 11068532859376786243596) (lf 12885426228) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 794701) (lf 126458870415456) (lf 794701) (lf 794701)) (node (lf 8121147495) (lf 828755799320117260) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 12886040640) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 1117004865827602486) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 1130507970141470742) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 7305658333195195957270) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305635340) (lf 8264916049926136627228) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602264933327044768) (lf 8265060184905422045248) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9003074085041038983332) (lf 134702523793446) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440961) (lf 8560289137286418513952) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 918828887084285996) (lf 11476967587) (lf 11476967587)) (node (lf 128107668906183) (lf 8486529206778466173004) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315742765) (lf 1130534361507938372) (lf 7315742765) (lf 7315742765)) (node (lf 3285391) (lf 8191327243009885143088) (lf 3285391) (lf 3285391)))) (node (node (node (lf 81000833945388945089052676) (lf 5771788299) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 123151745450036) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623764) (lf 138002266234954) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136904835801273) (lf 7969885229540465754124) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537312389) (lf 112157300195339) (lf 10537312389) (lf 10537312389)) (node (lf 105015911211163) (lf 1117012562409111606) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269373598) (lf 765696606900404250) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162391) (lf 7305793441184017317910) (lf 3162391) (lf 3162391))) (node (node (lf 8117414155484147122316) (lf 8043618171436002656284) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8338874188302428700867) (lf 126456722931776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 1130507971483648042) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260747) (lf 8191327236412815376420) (lf 3260747) (lf 3260747))) (node (node (lf 55528894341157) (lf 8486403088396713525292) (lf 55528894341157) (lf 55528894341157)) (node (lf 113813212455107) (lf 119853881704532) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503516619794991923246) (lf 1103512765085892696) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539321) (lf 999917876880851032) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 1071984267011932264) (lf 155653)) (node (lf 125355869642914) (lf 8265060173910305767468) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300426) (lf 1117015860944044116) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407076245678) (lf 1130534363923857512) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552868493) (lf 9329000500) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 119852807929908) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 1130485979237498892) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445854496202495295672) (lf 6051207677487115059220) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10256777031044682629126) (lf 5772050443) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224218816401005428890) (lf 1117015860944044086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338137) (lf 1130512368456482842) (lf 6510338137) (lf 6510338137)) (node (lf 3162395) (lf 8560262110191096102934) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 8043645193033766928412) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 8486421118188385828936) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 1103509463463952426) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244369) (lf 855785095410728998) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204363) (lf 85771235786780) (lf 8560199086184591867974) (lf 1204363)) (node (lf 162734700544036) (lf 9150566939844758159404) (lf 162734700544036) (lf 162734700544036)) (node (lf 1062962225558880396) (lf 1035951066443415638) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 8781316788803793485836) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 125353654517814) (lf 1187979) (lf 1187979)) (node (lf 4362477615) (lf 15435874356) (lf 4362477615) (lf 4362477615)) (node (lf 53332287332425) (lf 1103472078591655956) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105533) (lf 828752501322055700) (lf 2105533) (lf 2105533))) (node (node (lf 14564139169) (lf 1117012562409111563) (lf 14564139169) (lf 14564139169)) (node (lf 106115691405487) (lf 8043699252721969889338) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181475939) (lf 1103489671583268896) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 1044936278955327514) (lf 3260711) (lf 3260711))) (node (node (lf 14966579351) (lf 1116978477548601372) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878649892996) (lf 1008916274808094792) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 860233) (lf 1044931878828441648) (lf 860233) (lf 860233)) (node (lf 3359067) (lf 8191327237512327004198) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1613957) (lf 94567328563244) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 112155286749236) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 125358956118106) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 7010483400919983849484) (lf 1859763) (lf 1859763))) (node (node (lf 270353) (lf 102263910383674) (lf 270353) (lf 270353)) (node (lf 3557187619) (lf 12885426230) (lf 3557187619) (lf 3557187619)) (node (lf 12765696389844703002650) (lf 1130534358286712852) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227907) (lf 7969876226739257507860) (lf 3227907) (lf 3227907))) (node (node (lf 120409073868947) (lf 1117019160754192486) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744825) (lf 1008908578226700346) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076771388835266596) (lf 1103490771363348516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 1044936279357980704) (lf 3359035) (lf 3359035))) (node (node (lf 12953329821) (lf 126454307012636) (lf 12953329821) (lf 12953329821)) (node (lf 57729259987013) (lf 981896874993303628) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076801067) (lf 1130512370872401982) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457381) (lf 891813893100847152) (lf 3457381) (lf 3457381)))) (node (node (node (lf 221195) (lf 11543085063) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 1035937872303685684) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 9150621013826612281444) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 7305703363693911605260) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 1008916274136809483) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 126450682986550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832738461) (lf 1130514567211335702) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 8560081966206000955414) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682651) (lf 10469408796) (lf 121506840682651) (lf 121506840682651)) (node (lf 5570601027) (lf 12885590080) (lf 5570601027) (lf 5570601027)) (node (lf 65428391780423) (lf 1130512369261789222) (lf 65428391780423) (lf 65428391780423)) (node (lf 3227973) (lf 828755800930730020) (lf 3227973) (lf 3227973))) (node (node (lf 12013887651) (lf 8043618180232095678508) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 9150621000632472748108) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 1103509465343000646) (lf 7315693613) (lf 7315693613)) (node (lf 3359091) (lf 999903583229689918) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548871) (lf 3539325) (lf 8191246185913173721150) (lf 548871)) (node (lf 6912663591) (lf 9150503889449974857772) (lf 6912663591) (lf 6912663591)) (node (lf 5167996997) (lf 1117018059967332436) (lf 5167996997) (lf 5167996997)) (node (lf 909361) (lf 6051198665889813790732) (lf 909361) (lf 909361))) (node (node (lf 112711552966797) (lf 425995) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 704564) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 1130493675819008012) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007675) (lf 6272586620770541846548) (lf 1007675) (lf 1007675))) (node (node (lf 10805764245) (lf 136347495596043) (lf 10805764245) (lf 10805764245)) (node (lf 12685107357) (lf 126450951569462) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401457315872) (lf 1130525562596212762) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293467) (lf 6272613645666841002010) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 7527172387765978988572) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 109956934828104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274597) (lf 101166881923120) (lf 7047274597) (lf 7047274597)) (node (lf 3391829) (lf 972878685722574886) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 1008892087766876188) (lf 8781623065464292442182) (lf 1597587)) (node (lf 58827831877675) (lf 9150593961442522431532) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1035953265466703958) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 7305586270103599759372) (lf 2056437) (lf 2056437))) (node (node (lf 1302667) (lf 1138742) (lf 1302667) (lf 1302667)) (node (lf 532529) (lf 900822184887795766) (lf 532529) (lf 532529)) (node (lf 12691792317210438565960) (lf 1103478675661520916) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1941725) (lf 7305658332095684329492) (lf 1941725) (lf 1941725))) (node (node (lf 50031738724379) (lf 1035951068926492768) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935583390) (lf 1008908577555513402) (lf 105565935583390) (lf 105565935583390)) (node (lf 15504023779) (lf 1103500666699710496) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 6493992592248802672672) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 10469687324) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 9150611991234194735176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 138001461477438) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539291) (lf 828759099868315690) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074183301) (lf 900814492802809900) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 7113982004) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040845519) (lf 14630600794) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 6272631652368769122316) (lf 991349) (lf 991349))) (node (node (lf 11879456909) (lf 900825483422728203) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 109958276907062) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 1103472078725873686) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 828747003898052630) (lf 3326211) (lf 3326211))) (node (node (lf 8043618171440365453450) (lf 1138794) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115288670369) (lf 9150611983537613340730) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307766132933) (lf 1103503965503078436) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506491) (lf 8560145022098342395936) (lf 3506491) (lf 3506491))) (node (node (lf 123708011454621) (lf 918828887084269612) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973286981) (lf 13690912844) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133265261609002) (lf 1103503967247908926) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457383) (lf 7969849220534656024624) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1269899) (lf 102263909990452) (lf 1269899) (lf 1269899)) (node (lf 8707655931444491223180) (lf 112155823800372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 136354743648356) (lf 6107586579) (lf 6107586579)) (node (lf 13872496543863466164312) (lf 909828289194442764) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 112155958018059) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 119852807929910) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 1130525562327777302) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 999900282413105174) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 981870486713974812) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 8265123235300205346880) (lf 13624713411) (lf 13624713411)) (node (lf 135805726957799) (lf 1103503965637296166) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211591) (lf 7969786163542802956324) (lf 3211591) (lf 3211591))) (node (node (lf 6778298403) (lf 8265006130714777223212) (lf 6778298403) (lf 6778298403)) (node (lf 50033081294923) (lf 136353133035596) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906480301) (lf 1103503968053215306) (lf 15906480301) (lf 15906480301)) (node (lf 3252619) (lf 972885284000301124) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 85765396856843) (lf 8191327250706466537534) (lf 286739)) (node (lf 15436406946) (lf 1035922479140995116) (lf 15436406946) (lf 15436406946)) (node (lf 12249124496039062568972) (lf 136347495776340) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007735) (lf 828743704692031500) (lf 1007735) (lf 1007735))) (node (node (lf 7527046286980775231620) (lf 112155286749191) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 14630469684) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 1130507969470382092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 208915397509228) (lf 7969687075554907602964) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1777815) (lf 119856096297046) (lf 1777815) (lf 1777815)) (node (lf 1564735) (lf 7379562422871689527354) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1130493677161185312) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490077) (lf 7969714100451206758426) (lf 3490077) (lf 3490077))) (node (node (lf 10805829787) (lf 900805694495195164) (lf 10805829787) (lf 10805829787)) (node (lf 125907840344261) (lf 1117002666804412488) (lf 125907840344261) (lf 125907840344261)) (node (lf 860263) (lf 1130511270421233712) (lf 860263) (lf 860263)) (node (lf 3539285) (lf 7305766428382346068006) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 85771235967004) (lf 8781623067663315697738) (lf 1409392645)) (node (lf 102816082665643) (lf 125355869110316) (lf 102816082665643) (lf 102816082665643)) (node (lf 909391) (lf 126450951569494) (lf 909391) (lf 909391)) (node (lf 2056439) (lf 6272586616372495335436) (lf 2056439) (lf 2056439))) (node (node (lf 1695903) (lf 102260353220619) (lf 1695903) (lf 1695903)) (node (lf 105564995961004) (lf 1035930175722176566) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101272265) (lf 1130507970007253012) (lf 15101272265) (lf 15101272265)) (node (lf 17249018081) (lf 7969786154746709934100) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897477251082) (lf 15033171979) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 1008908577555529786) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 1103509462792863776) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 7305658338692754096160) (lf 3375413) (lf 3375413))) (node (node (lf 87046201075363972919820304) (lf 8486511165991677591580) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 113263121064130) (lf 126457259802696) (lf 113263121064130) (lf 113263121064130)) (node (lf 1117020816129425608) (lf 134704671424600) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3318163) (lf 1044936280029069354) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 94567328825388) (lf 319495) (lf 319495)) (node (lf 11068532859376786292772) (lf 105558888153140) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 794703) (lf 9150612004428334268512) (lf 794703) (lf 794703)) (node (lf 2040053) (lf 828753600296828940) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 105560230330375) (lf 1204243) (lf 1204243)) (node (lf 11363716796102272647188) (lf 1008918473160097846) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029609626) (lf 1130500273559961622) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 6272631657866327261206) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236557) (lf 7084324429206577840156) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 12483117114) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041039229092) (lf 1130496976098770982) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3350935) (lf 7969885240535582031904) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 11543150636) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125765) (lf 119860458373196) (lf 119310502125765) (lf 119310502125765)) (node (lf 893035) (lf 1103500669115629636) (lf 893035) (lf 893035)) (node (lf 3457387) (lf 8560181059691454447664) (lf 3457387) (lf 3457387)))) (node (node (node (lf 24740957921293) (lf 112159514787892) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 13690830900) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 137999850315814) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956299961) (lf 7969849200743446724620) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10182836931262867980292) (lf 1008918476045942860) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11585104751532957909018) (lf 704566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195679) (lf 1130491477735243802) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227925) (lf 7969849206241004863510) (lf 3227925) (lf 3227925))) (node (node (lf 8117288054694580748428) (lf 85769020948508) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235342531) (lf 8486529200181396406336) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288167) (lf 1130534359494672422) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162443) (lf 972878685588357156) (lf 3162443) (lf 3162443))) (node (node (lf 6778363941) (lf 105564659515436) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 136347495612500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960495) (lf 1103503968992739416) (lf 7449960495) (lf 7449960495)) (node (lf 3449251) (lf 1044943977549987910) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 900805692213133323) (lf 7969885260326791331908) (lf 1138821)) (node (lf 7046750245) (lf 1008900880974135340) (lf 7046750245) (lf 7046750245)) (node (lf 130305886871693) (lf 119853881704534) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007715) (lf 7453151215494289850380) (lf 1007715) (lf 1007715))) (node (node (lf 647185) (lf 5771804683) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 15033172020) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 1130534357749841932) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056381) (lf 7010483405318030360596) (lf 2056381) (lf 2056381))) (node (node (lf 1777813) (lf 136347495612427) (lf 1777813) (lf 1777813)) (node (lf 34638576148527) (lf 105565599039546) (lf 34638576148527) (lf 34638576148527)) (node (lf 1153045214564909216) (lf 1130500274231050272) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244321) (lf 828755800259641370) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 112160655638556) (lf 10671579287) (lf 10671579287)) (node (lf 918844288368394372) (lf 109958277021768) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500738633) (lf 972874284790382640) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211609) (lf 7969885243834116915238) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630814725) (lf 10470121500) (lf 8781695136252470034526) (lf 4630814725)) (node (lf 783720904639398026) (lf 11543593004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 8486511200076538052698) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 7305604284502109274124) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 1008908580441292858) (lf 2214731789) (lf 2214731789)) (node (lf 105564995944592) (lf 105558888153142) (lf 105564995944592) (lf 105564995944592)) (node (lf 1794139) (lf 1130522263658627092) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 7305766418486741418004) (lf 3162371) (lf 3162371))) (node (node (lf 120407194837147) (lf 1117018061242564708) (lf 120407194837147) (lf 120407194837147)) (node (lf 1441187619047604256) (lf 8265123232001670463546) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731139018789) (lf 1103478676735262756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 7969786161343779700768) (lf 3506485) (lf 3506485))) (node (node (lf 123705863954589) (lf 1026906484061798428) (lf 123705863954589) (lf 123705863954589)) (node (lf 126457663250626) (lf 1035940071327039564) (lf 126457663250626) (lf 126457663250626)) (node (lf 59930565173323) (lf 138003608961118) (lf 59930565173323) (lf 59930565173323)) (node (lf 3514795) (lf 8781623050071129653290) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646737) (lf 1026915279751708683) (lf 1646737) (lf 1646737)) (node (lf 97318390292645) (lf 918844280247222324) (lf 97318390292645) (lf 97318390292645)) (node (lf 630801) (lf 1117015860944126048) (lf 630801) (lf 630801)) (node (lf 8121147479) (lf 7010528436916257636364) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 918844280247222279) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 13690830902) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 1103489670912180246) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 828755799991205910) (lf 3195149) (lf 3195149))) (node (node (lf 1279038238836817932) (lf 774704904928591900) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602263833815416992) (lf 8486421113790339317824) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 101166210834470) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 6272640672762163413028) (lf 3522881) (lf 3522881))) (node (node (lf 12013838499) (lf 94565113970732) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 1026932872340865100) (lf 14564270279) (lf 14564270279)) (node (lf 893029) (lf 1130514570432561222) (lf 893029) (lf 893029)) (node (lf 3375473) (lf 8560262124484747264048) (lf 3375473) (lf 3375473)))) (node (node (node (lf 81000834017446539126980612) (lf 119856096297012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 125351037141044) (lf 7449485359) (lf 7449485359)) (node (lf 102762974708232082422267924) (lf 134705744666728) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445854497302812360920) (lf 8560181039900245147660) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85771907383428) (lf 112159515033676) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 14630469686) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008928926708908190) (lf 1130496975293464602) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 7969885235038023893014) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615890572) (lf 837755299711893532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 12885770304) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1130512369530224682) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293515) (lf 8781623046772594769956) (lf 3293515) (lf 3293515))) (node (node (lf 55528357404677) (lf 900814490588217388) (lf 55528357404677) (lf 55528357404677)) (node (lf 120410416455883) (lf 1117012562409111636) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040902862) (lf 1130534362850115672) (lf 16040902862) (lf 16040902862)) (node (lf 3187075) (lf 1044953873154637912) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 7305793463174249873470) (lf 286725)) (node (lf 125355399856260) (lf 8412634126500250615852) (lf 125355399856260) (lf 125355399856260)) (node (lf 981896882577490058) (lf 15033172052) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 5534689831825006821388) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 136347495333899) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 123151745466420) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 1130488178260787212) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056315) (lf 7305586274501646270484) (lf 2056315) (lf 2056315))) (node (node (lf 10256777044239291965446) (lf 9328836692) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9224227823600260169882) (lf 15033172022) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018337) (lf 1130514567479771162) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 8781623039076013375510) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 8265006121918684200988) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 918844282260521032) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 1130531061228175402) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260753) (lf 882806693175001126) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335435) (lf 85767678558219) (lf 8781560015069509140550) (lf 1335435)) (node (lf 162734700625958) (lf 119858310889516) (lf 162734700625958) (lf 162734700625958)) (node (lf 1062970472097464460) (lf 123152416637014) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 679987) (lf 5682272791614206427148) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 9329000502) (lf 1302673) (lf 1302673)) (node (lf 4362477613) (lf 136347495776308) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769429) (lf 1103473178103300116) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007277) (lf 7305649324896429572116) (lf 2007277) (lf 2007277))) (node (node (lf 1777849) (lf 14630469639) (lf 1777849) (lf 1777849)) (node (lf 106115691405471) (lf 918836585679126586) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181492323) (lf 1103490771094913056) (lf 7181492323) (lf 7181492323)) (node (lf 3408169) (lf 7969885237237047148570) (lf 3408169) (lf 3408169))) (node (node (lf 14966841503) (lf 10469670940) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 9150593976835685220424) (lf 1630279) (lf 1630279)) (node (lf 8121032777) (lf 1130531061630828592) (lf 8121032777) (lf 8121032777)) (node (lf 3391835) (lf 8560262118987189125158) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 837764092583575563) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 5771804724) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1035947768177016922) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 7305631306099873546252) (lf 1728691) (lf 1728691))) (node (node (lf 401425) (lf 1116994971498381370) (lf 401425) (lf 401425)) (node (lf 3959873587) (lf 109956800512054) (lf 3959873587) (lf 3959873587)) (node (lf 12765696388194831515674) (lf 1130488178931875862) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3252619) (lf 7969885233938512265236) (lf 3252619) (lf 3252619))) (node (node (lf 6862900449933387776138) (lf 15435874315) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691323553) (lf 9150593969139103825978) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678076773038304034852) (lf 1130514568150859812) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391803) (lf 7305766425083811184672) (lf 3391803) (lf 3391803))) (node (node (lf 15100813469) (lf 10469851164) (lf 15100813469) (lf 15100813469)) (node (lf 5973286983) (lf 1008918473160179788) (lf 5973286983) (lf 5973286983)) (node (lf 61030076604459) (lf 1130514569895690302) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506533) (lf 972878686393663536) (lf 3506533) (lf 3506533)))) (node (node (node (lf 352267) (lf 11543085067) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 109958276907060) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 126459138850916) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 7969786150348663422988) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 1008916277022687304) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 7114227766) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 1103500666028621846) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 8781442895090918227990) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 864776894657511452) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1008911876090413120) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 1130514568285077542) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260741) (lf 7010528450110397169700) (lf 3260741) (lf 3260741))) (node (node (lf 15235113123) (lf 837764095804915756) (lf 15235113123) (lf 15235113123)) (node (lf 15638143177) (lf 126457528238156) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 1130531063107223622) (lf 7315497005) (lf 7315497005)) (node (lf 3391859) (lf 1044939579503476798) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 8560181067388035842110) (lf 155659)) (node (lf 88859811120685952352403462) (lf 112161729380396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167996941) (lf 15301640276) (lf 5167996941) (lf 5167996941)) (node (lf 893033) (lf 6124985642184786214924) (lf 893033) (lf 893033))) (node (node (lf 6346382602072256233604) (lf 1138740) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 1008926169741606964) (lf 12819243183) (lf 12819243183)) (node (lf 65427317907527) (lf 1130494775330652172) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056411) (lf 828747003763834900) (lf 2056411) (lf 2056411))) (node (node (lf 1237141) (lf 136348770959444) (lf 1237141) (lf 1237141)) (node (lf 12953559213) (lf 15435874358) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212121) (lf 1130531060154433562) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375389) (lf 828750302701420570) (lf 3375389) (lf 3375389))) (node (node (lf 4228112407) (lf 900805693018800156) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115943860034904068) (lf 1008916274136907848) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7047274597) (lf 138001058758704) (lf 7047274597) (lf 7047274597)) (node (lf 3424597) (lf 999900283486847014) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 1026906483658555403) (lf 8560289158177139441734) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 123156845821996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 647243) (lf 125351439925334) (lf 647243) (lf 647243)) (node (lf 2007267) (lf 7969669056758351577100) (lf 2007267) (lf 2007267))) (node (node (lf 1433739) (lf 900822184887795723) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 918836583665713206) (lf 106114751783085) (lf 106114751783085)) (node (lf 12691900407449987498056) (lf 1130500273425743892) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1941693) (lf 7969741118750436147220) (lf 1941693) (lf 1941693))) (node (node (lf 50031738740763) (lf 123152416636939) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144299262110) (lf 102261695610938) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789635) (lf 1130522264463933472) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 7305649331493499338784) (lf 3391789) (lf 3391789))) (node (node (lf 10625612834976808796176) (lf 8486484144393913319452) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768226848774) (lf 125357748158536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899593) (lf 134703329247300) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162463) (lf 7010555475006696325162) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221666949) (lf 918828891312324652) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 442420) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998051014) (lf 136354072559706) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 958565) (lf 7010501415318493364236) (lf 958565) (lf 958565))) (node (node (lf 1319057) (lf 105558753935371) (lf 1319057) (lf 1319057)) (node (lf 12550824083) (lf 13422362678) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 1130493676490096662) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 8191048005539336503318) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539877081226) (lf 16643981323) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197695665) (lf 125356808634426) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474179749) (lf 1130525563267301412) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522875) (lf 7305793446681575456800) (lf 3522875) (lf 3522875))) (node (node (lf 15101075617) (lf 1008900880973856812) (lf 15101075617) (lf 15101075617)) (node (lf 7047028805) (lf 8486484170782192386124) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133265261412394) (lf 1130525565012131902) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359083) (lf 8781505959779352690736) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1400971) (lf 105557411659787) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486540) (lf 1008918473160097844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 15435907174) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583272) (lf 972878683977744396) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801122323) (lf 112159514869836) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576050203) (lf 123151745466422) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 1103509462121775126) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326223) (lf 1044936278686892054) (lf 3326223) (lf 3326223))) (node (node (lf 103914654638221) (lf 1008892084880850972) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161584323) (lf 119859653066816) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 1130525563401519142) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 8560081973902582349860) (lf 3227975) (lf 3227975))) (node (node (lf 29140078338083) (lf 8412580083304722071596) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979623499) (lf 123151745466452) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307430383788) (lf 1130525565817438282) (lf 130307430383788) (lf 130307430383788)) (node (lf 3375481) (lf 1044942878038360132) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 85771235524636) (lf 8560262132181328658494) (lf 548883)) (node (lf 15436464295) (lf 94565114216492) (lf 15436464295) (lf 15436464295)) (node (lf 121509793849541) (lf 868436) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 7010429357724455305228) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 112155286749195) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 1026943867054456884) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 1130512367516958732) (lf 1777753) (lf 1777753)) (node (lf 2105595) (lf 6125039689778361270292) (lf 2105595) (lf 2105595))) (node (node (lf 1319061) (lf 123151745466379) (lf 1319061) (lf 1319061)) (node (lf 35738356244535) (lf 8043645209526441345082) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714764448) (lf 1130494776672829472) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522845) (lf 6272631660065350516762) (lf 3522845) (lf 3522845))) (node (node (lf 10805829783) (lf 109961632350236) (lf 10805829783) (lf 10805829783)) (node (lf 125907571875973) (lf 13422461000) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032805) (lf 1130512369932877872) (lf 8121032805) (lf 8121032805)) (node (lf 3408215) (lf 8560145025396877279270) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483134469) (lf 1116978477548142603) (lf 8781695125257353756746) (lf 2483134469)) (node (lf 102815948431523) (lf 1035922479409578028) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 15435874390) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 6493947545257412608012) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 102263910219834) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 102261695397942) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711950553) (lf 1103490770289606676) (lf 16711950553) (lf 16711950553)) (node (lf 17249018049) (lf 8560081965106489327636) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897410068490) (lf 15033524320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 102261695627322) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 1130534359092019232) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 7969741125347505913888) (lf 3391797) (lf 3391797))) (node (node (lf 10625756967207516225552) (lf 1008892085552283676) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035941177416278210) (lf 13422641224) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 136355080093896) (lf 118759604838488) (lf 136355080093896) (lf 136355080093896)) (node (lf 3342687) (lf 7969849217236121141290) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 981879282806915083) (lf 581639) (lf 581639)) (node (lf 11068532859376786292748) (lf 1026926274868150324) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510190665) (lf 125359358771296) (lf 6510190665) (lf 6510190665)) (node (lf 2007269) (lf 7969741114352389636108) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1116998270033264704) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461588500) (lf 1035940071326974006) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224362949183415074970) (lf 134702523662358) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 828752501456273430) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 774704903452196892) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545760) (lf 136351925076026) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9003056068993060733092) (lf 1130500274633703462) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375425) (lf 8560181050895361425440) (lf 3375425) (lf 3375425))) (node (node (lf 2886000675) (lf 864785690750533676) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147973) (lf 1008918473831350348) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742821) (lf 1103503967650562116) (lf 7315742821) (lf 7315742821)) (node (lf 3539307) (lf 8781541988576371720240) (lf 3539307) (lf 3539307)))) (node (node (node (lf 42334217805837) (lf 5637570571) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 5772050484) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 138000521404464) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956185305) (lf 7969876222341210996748) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10182981046450943836164) (lf 1026932871938015243) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104749883086422042) (lf 1035947767908483126) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123160269373646) (lf 1130493676758532122) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277077) (lf 8191210135125922136086) (lf 3277077) (lf 3277077))) (node (node (lf 8117414157133615939732) (lf 10469425180) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161633475) (lf 125357211287616) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 1130500274902138922) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195211) (lf 1044936279626416164) (lf 3195211) (lf 3195211))) (node (node (lf 6778429477) (lf 7527172396562072010796) (lf 6778429477) (lf 6778429477)) (node (lf 99740291179273090748661770) (lf 704596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927727) (lf 1130525566756962392) (lf 7449927727) (lf 7449927727)) (node (lf 3473785) (lf 1071965575314260038) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 900805696709787676) (lf 8560181070686570725444) (lf 1204357)) (node (lf 7046832167) (lf 1116987273641639980) (lf 7046832167) (lf 7046832167)) (node (lf 121509793800333) (lf 1117012562409111638) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007699) (lf 7969660049559096819724) (lf 1007699) (lf 1007699))) (node (node (lf 385035) (lf 9328836662) (lf 385035) (lf 385035)) (node (lf 8781505959783715651750) (lf 125351439925300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348809) (lf 1130485979774369812) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105589) (lf 7305631310497920057364) (lf 2105589) (lf 2105589))) (node (node (lf 14564139157) (lf 704523) (lf 14564139157) (lf 14564139157)) (node (lf 34638576148511) (lf 7527172404258653405242) (lf 34638576148511) (lf 34638576148511)) (node (lf 1153045214430691488) (lf 134702523744288) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3277089) (lf 8781415875692177211418) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 85767679016988) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 1117002666804428872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121032805) (lf 1130522265537675312) (lf 8121032805) (lf 8121032805)) (node (lf 3227993) (lf 8191246172719034187814) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1155205) (lf 94561490010123) (lf 1155205) (lf 1155205)) (node (lf 837765199746654346) (lf 136350985551916) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731143) (lf 1008926170412744794) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 7969687071156861091852) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 1026922976333217803) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1008911876090232886) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1130525562193559572) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 7969849205141493235732) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 15301640199) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926222913568) (lf 981886980462428218) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930162274341) (lf 1130500274499485732) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522869) (lf 8781442900588476366880) (lf 3522869) (lf 3522869))) (node (node (lf 12953329823) (lf 9150611967044938924060) (lf 12953329823) (lf 12953329823)) (node (lf 1646665) (lf 112157300260940) (lf 1646665) (lf 1646665)) (node (lf 59930565173291) (lf 134705745166440) (lf 59930565173291) (lf 59930565173291)) (node (lf 3375461) (lf 8781650071668893925418) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13422952580) (lf 94567328989228) (lf 13422952580) (lf 13422952580)) (node (lf 97318390292621) (lf 109956800512052) (lf 97318390292621) (lf 97318390292621)) (node (lf 794697) (lf 15033253984) (lf 794697) (lf 794697)) (node (lf 8121147447) (lf 7231889365801174908940) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 918844280247222283) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161687) (lf 5772050486) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832853149) (lf 1130511268676403222) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 8191120063133374562326) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397525) (lf 9150359765465805717532) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 9150503900445091135552) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 138001058676774) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 828753601907441700) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 11543167020) (lf 15235063971) (lf 15235063971)) (node (lf 15638012103) (lf 9150611993433217990732) (lf 15638012103) (lf 15638012103)) (node (lf 893005) (lf 1103500669249847366) (lf 893005) (lf 893005)) (node (lf 3408241) (lf 8781623053369664536624) (lf 3408241) (lf 3408241)))) (node (node (node (lf 81000834017453136398098442) (lf 123154631229492) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 7114227764) (lf 3154468903) (lf 3154468903)) (node (lf 12544308434414017740820) (lf 138004682154094) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445854497302812360888) (lf 8781695091172493295628) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237015) (lf 1117004865827602443) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 1026943867054456886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123160269275294) (lf 1130500273828397082) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227927) (lf 8560181045397803286550) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 102265050841116) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 136352327729216) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394310) (lf 1130514568553513002) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490125) (lf 828755801064947750) (lf 3490125) (lf 3490125))) (node (node (lf 125905692565667) (lf 109962706092076) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 14630469716) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040902830) (lf 1103509466953613406) (lf 16040902830) (lf 16040902830)) (node (lf 3219847) (lf 1071975470918910040) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 7969876249829001691198) (lf 548869)) (node (lf 125355869642884) (lf 8486421102795223040044) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982089117834) (lf 1035953265466703956) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 909417) (lf 5682263784414951669772) (lf 909417) (lf 909417))) (node (node (lf 112710479093893) (lf 136348770959412) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 125351037157428) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 1130491476795719692) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007723) (lf 7969669061156398088212) (lf 1007723) (lf 1007723))) (node (node (lf 84023517546408279781031942) (lf 123154631229524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559227) (lf 125351439925302) (lf 12953559227) (lf 12953559227)) (node (lf 6510338081) (lf 1130522264061280282) (lf 6510338081) (lf 6510338081)) (node (lf 3244315) (lf 8781695096670051434518) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 8486367050803601473564) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 9150503904843137646664) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870067985174806694) (lf 1130534359763107882) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342673) (lf 891813892429758502) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 85771235803164) (lf 8191327255104513048646) (lf 1597579)) (node (lf 162734700625956) (lf 8412724198492798189612) (lf 162734700625956) (lf 162734700625956)) (node (lf 8707854107422429315212) (lf 1117015860944044118) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111830139851395718072385586) (lf 5903633720499123699724) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433745) (lf 136347495350283) (lf 1433745) (lf 1433745)) (node (lf 401453) (lf 868404) (lf 401453) (lf 401453)) (node (lf 66526426865737) (lf 1130494775867523092) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007261) (lf 7969732111551181389844) (lf 2007261) (lf 2007261))) (node (node (lf 972878685320429716) (lf 14630469643) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 864796144299262110) (lf 112162668904506) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181459523) (lf 1130512368859136032) (lf 7181459523) (lf 7181459523)) (node (lf 3457321) (lf 8781650062872800903194) (lf 3457321) (lf 3457321))) (node (node (lf 8191210140627843104918) (lf 1008892084881113116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687899719) (lf 123158724870216) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 1130534360165761072) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440987) (lf 8560289140584953397286) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 837764098019508268) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 123151745204276) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 126458467762266) (lf 14966972615) (lf 14966972615)) (node (lf 9224480056518695862450) (lf 7453205258689818394636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187981) (lf 12482723851) (lf 1187981) (lf 1187981)) (node (lf 3691405347) (lf 981894675969933366) (lf 3691405347) (lf 3691405347)) (node (lf 122610379350219) (lf 1103469879702585366) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 8781650059574266019860) (lf 3260675) (lf 3260675))) (node (node (lf 8043492070650799079562) (lf 15436177510) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557171377) (lf 123157785346106) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474425541) (lf 1103500666968145956) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440955) (lf 7969849211738563002400) (lf 3440955) (lf 3440955))) (node (node (lf 106113677893777) (lf 136349911810076) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047028807) (lf 1035940071327055948) (lf 7047028807) (lf 7047028807)) (node (lf 58830516477995) (lf 1103500668712976446) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539301) (lf 1044936280431722544) (lf 3539301) (lf 3539301)))) (node (node (node (lf 614411) (lf 11543863340) (lf 614411) (lf 614411)) (node (lf 6936768500368374268044) (lf 1117002666804314164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 1117018059967381604) (lf 6107619411) (lf 6107619411)) (node (lf 16645021926) (lf 8781442889593360089100) (lf 16645021926) (lf 16645021926))) (node (node (lf 12013756563) (lf 13422362635) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 136347495596086) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 1130522263792844822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 882806692101259286) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186381) (lf 900805692213346332) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570617411) (lf 1116998268757917760) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798918) (lf 1103500667102363686) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342661) (lf 828759099465662500) (lf 3342661) (lf 3342661))) (node (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874296258756) (lf 1117004865827848268) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906676941) (lf 1130534361642156102) (lf 15906676941) (lf 15906676941)) (node (lf 3424627) (lf 1071961177267748926) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 774704900767711243) (lf 8781541996272953114686) (lf 286731)) (node (lf 11678310562) (lf 94563772039212) (lf 11678310562) (lf 11678310562)) (node (lf 42336231399437) (lf 126450951569492) (lf 42336231399437) (lf 42336231399437)) (node (lf 860209) (lf 6272559594774731063308) (lf 860209) (lf 860209))) (node (node (lf 7526974222789667537028) (lf 102263909990454) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 119853881704500) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 1130496974353940492) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056379) (lf 7010456383720266088468) (lf 2056379) (lf 2056379))) (node (node (lf 1319063) (lf 688139) (lf 1319063) (lf 1319063)) (node (lf 12953559197) (lf 868406) (lf 12953559197) (lf 12953559197)) (node (lf 123710025212065) (lf 1130534358689366042) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391773) (lf 7010483408616565243930) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 900805693153017884) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 1026930672914825288) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032807) (lf 1130507971886301232) (lf 8121032807) (lf 8121032807)) (node (lf 3473749) (lf 1044936279760633894) (lf 3473749) (lf 3473749)))) (node (node (node (lf 873787397950750852) (lf 1026906486276390940) (lf 8781650087062056714310) (lf 873787397950750852)) (node (lf 90068884478223274941366282) (lf 1026915280154820652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 647239) (lf 1117018059967332438) (lf 647239) (lf 647239)) (node (lf 2007251) (lf 6051225687487578062860) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 918836587893719098) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 102260353220662) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691900407449987481672) (lf 134702523645972) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1810621) (lf 8560054943508725055508) (lf 1810621) (lf 1810621))) (node (node (lf 85231410240267290920763402) (lf 123154631311456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935485086) (lf 1116994970223018042) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789603) (lf 1103503965234642976) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 7969732118148251156512) (lf 3457325) (lf 3457325))) (node (node (lf 10625756950164884652048) (lf 981870487788011548) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768159698950) (lf 1035937872572366920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 134703463465030) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211615) (lf 909828291207708714) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221798021) (lf 94563637493771) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 12482723892) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231113) (lf 8486529217773582450784) (lf 5302231113) (lf 5302231113)) (node (lf 958549) (lf 7969732107153134878732) (lf 958549) (lf 958549))) (node (node (lf 1450129) (lf 105558888153099) (lf 1450129) (lf 1450129)) (node (lf 1387172460461703204) (lf 112155958018102) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956933029675210) (lf 1130494776001740822) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 7969714098252183502870) (lf 3416479) (lf 3416479))) (node (node (lf 1286173) (lf 16644137080) (lf 1286173) (lf 1286173)) (node (lf 141300197695649) (lf 1035930175990972474) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307497435301) (lf 1103509463061299236) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162431) (lf 7969876233336327274528) (lf 3162431) (lf 3162431))) (node (node (lf 8265006124671624773776) (lf 94565113954348) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57730333745221) (lf 981896876067078220) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288167125515646877738) (lf 1130531062570352702) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391851) (lf 7969876242132420296752) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1663115) (lf 109955995041803) (lf 1663115) (lf 1663115)) (node (lf 8707709974640019669132) (lf 112157300195380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 136354877866086) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583256) (lf 1044936278015803404) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46732801187861) (lf 981896878281670732) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 125351037157430) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393488019486) (lf 1130531059885998102) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178773) (lf 1071957876451164182) (lf 3178773) (lf 3178773))) (node (node (lf 103914386137229) (lf 1026906483658768412) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624729795) (lf 9150593972437638709312) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 1044926381270302758) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 855785095276511268) (lf 3260743) (lf 3260743))) (node (node (lf 55528894275619) (lf 864785693569187884) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979639883) (lf 125351037157460) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 1130531063375659082) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 1071964475802632260) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 85771235541020) (lf 8781623061066245931070) (lf 548899)) (node (lf 126455515504802) (lf 1116987273641623596) (lf 126455515504802) (lf 126455515504802)) (node (lf 112713566560397) (lf 16643981396) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 7231790286609372577804) (lf 974931) (lf 974931))) (node (node (lf 139271) (lf 112159514787894) (lf 139271) (lf 139271)) (node (lf 12819226791) (lf 123152416636980) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 1130514566540247052) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056429) (lf 6272613642368306118676) (lf 2056429) (lf 2056429))) (node (node (lf 12416458901) (lf 123154631229526) (lf 12416458901) (lf 12416458901)) (node (lf 35738356211759) (lf 8486367067296275890234) (lf 35738356211759) (lf 35738356211759)) (node (lf 9445746397716005191840) (lf 1103475377931894816) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178785) (lf 6493992588950267789338) (lf 3178785) (lf 3178785))) (node (node (lf 12819112095) (lf 8043699236229295472668) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 1008916274136924232) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258185) (lf 1130514568956166192) (lf 7047258185) (lf 7047258185)) (node (lf 3424599) (lf 8781505954281794551846) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 1116978478823964700) (lf 8560289168072744091736) (lf 4630618117)) (node (lf 102816082649251) (lf 126455380754476) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989323) (lf 868438) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 828747003226963980) (lf 2023635) (lf 2023635))) (node (node (lf 927837191354318986) (lf 981886982677020730) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 864788446912544912) (lf 12482723894) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885001) (lf 1130514567077117972) (lf 16711885001) (lf 16711885001)) (node (lf 17248821441) (lf 882806691967041556) (lf 17248821441) (lf 17248821441))) (node (node (lf 87421711769747) (lf 125351439925259) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926223028272) (lf 1116994970223034426) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731139264581) (lf 1130494776941264932) (lf 57731139264581) (lf 57731139264581)) (node (lf 3424565) (lf 828755800662294560) (lf 3424565) (lf 3424565))) (node (node (lf 10625756967207516209168) (lf 9150593952646429409308) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 126457260597442) (lf 136352864600136) (lf 126457260597442) (lf 126457260597442)) (node (lf 136355080077512) (lf 138003206307928) (lf 136355080077512) (lf 136355080077512)) (node (lf 3440993) (lf 8560181056392919564330) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1187973) (lf 981879286095626284) (lf 1187973) (lf 1187973)) (node (lf 11068532857727317475340) (lf 1035933474257109044) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 630857) (lf 1035951066711900256) (lf 630857) (lf 630857)) (node (lf 2023543) (lf 8560036924712169029644) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 12885426187) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680279) (lf 112157300195382) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956382669815962) (lf 138001058545686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 828753600967917590) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 8043555121041219354652) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595480224) (lf 109964048269376) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9003074083391570215076) (lf 101166210785318) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 8560262115688654241824) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 900814488306368556) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 123158993305676) (lf 13490512069) (lf 13490512069)) (node (lf 7315742797) (lf 1103509465208782916) (lf 7315742797) (lf 7315742797)) (node (lf 3211631) (lf 8781560002974881234992) (lf 3211631) (lf 3211631)))) (node (node (node (lf 80999653353768227677749252) (lf 9328820276) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 119852807913524) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623812) (lf 138001460928574) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141303956185273) (lf 8560172032700990390284) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312403) (lf 112157300195335) (lf 10537312403) (lf 10537312403)) (node (lf 105015911276699) (lf 119853881704502) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 1130494776270176282) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326229) (lf 8560145016600784257046) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939724) (lf 7527109337371195686940) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235375299) (lf 1035933474525855808) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 138001058709546) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244363) (lf 8560172045895129923620) (lf 3244363) (lf 3244363))) (node (node (lf 29140078338053) (lf 900814489246040108) (lf 29140078338053) (lf 29140078338053)) (node (lf 99740291233317385855918090) (lf 1008926169741606996) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833871) (lf 1103509466550960216) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 1044946176573243466) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335429) (lf 918820090991050763) (lf 8560262135479863541828) (lf 1335429)) (node (lf 7046832165) (lf 11543429164) (lf 7046832165) (lf 7046832165)) (node (lf 1062970472097464516) (lf 14630469718) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1007667) (lf 8191020978444014092300) (lf 1007667) (lf 1007667))) (node (node (lf 647199) (lf 119856096297014) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 1117018059967332404) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 1130488178797658132) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105581) (lf 7453205263087864905748) (lf 2105581) (lf 2105581))) (node (node (lf 1515681) (lf 1008926172627337306) (lf 1515681) (lf 1515681)) (node (lf 96111964126363120197550110) (lf 8486403096093294919738) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 138001058627616) (lf 1859683) (lf 1859683)) (node (lf 3326241) (lf 7969786158045244817434) (lf 3326241) (lf 3326241))) (node (node (lf 14966579355) (lf 1008892084881096732) (lf 14966579355) (lf 14966579355)) (node (lf 1026930679425286276) (lf 13422477384) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032777) (lf 1130525564072607792) (lf 8121032777) (lf 8121032777)) (node (lf 3277145) (lf 8560199068592405823526) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1220741) (lf 94567328546860) (lf 1220741) (lf 1220741)) (node (lf 837764100167843978) (lf 105557411676212) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449862223) (lf 123159932829786) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 6125039685380314759180) (lf 2056371) (lf 2056371))) (node (node (lf 139277) (lf 1026922978950807610) (lf 139277) (lf 139277)) (node (lf 3691421747) (lf 1026926274868150326) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 1103509461987557396) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 8560145015501272629268) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 15301640203) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389105) (lf 119859250413626) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304280644) (lf 134702523777060) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359031) (lf 891813892027105312) (lf 3359031) (lf 3359031))) (node (node (lf 15100813471) (lf 125354795368476) (lf 15100813471) (lf 15100813471)) (node (lf 4899528773) (lf 1117004865827668044) (lf 4899528773) (lf 4899528773)) (node (lf 59930564976683) (lf 134706147819630) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 855785096081817648) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1138699) (lf 1116987273641295883) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 109956934729780) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644405983100600336) (lf 136354475212896) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 7986798679) (lf 828759097855049740) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 109960491597896) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 119852807913526) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305037) (lf 1103490770423824406) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 828759098526138390) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397517) (lf 94568469331996) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 112163071557696) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 1130507971215212582) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178821) (lf 7969741127546529169444) (lf 3178821) (lf 3178821))) (node (node (lf 11476983971) (lf 7084387488397454164012) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906181) (lf 125358016593996) (lf 128107668906181) (lf 128107668906181)) (node (lf 892973) (lf 1103503967784779846) (lf 892973) (lf 892973)) (node (lf 3457393) (lf 891817192172601406) (lf 3457393) (lf 3457393)))) (node (node (node (lf 95118293082253) (lf 125351036878859) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 136347495596084) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486509076) (lf 666609718919331852) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9445854497302812229816) (lf 5682272796012252938260) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47832447049751) (lf 1117004867103031372) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150620029082) (lf 1035951066443415606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610177917086) (lf 138001058578458) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277079) (lf 8781541974282720559126) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 7379562406379015110684) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 918844280784126024) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394278) (lf 1130522265135022122) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 828759099599880230) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565637) (lf 918828887621337132) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 1026943867054456916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407076245678) (lf 1130534363252768862) (lf 131407076245678) (lf 131407076245678)) (node (lf 3375485) (lf 1044957171689521246) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p31372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6940d0840719a633346628ce319d609142e284bd14411b166688d191aea33ec6c08d7d018209ec03180d9001710fc25e800a8acf1a3c6fd42078d361a5c347856721ea01a41038345052e1b141348dfb83be09026ecc1f518410d161038d5121ea43246b98219043637046d38e03007a01741a283e307ba0f9408881191a6a37646f38dfb19e2330c83184870a1211d45f646c58d1e436c1944207a1ea159c12f82611b0e369c0328275040e05f40d281a1033a065c6ff8cf11a1e34d48608051018202840608dc121f61b12103c207029e43ac6878dc121f7047c08c8d3502a2330a86bc18702011af60af90ea840f1af410350d38b52081235ed0e7052e35cc02980b521ea159c1308da70182435c12f8d8704ea0194347868d06520ccc0d687170d7a1b8c05090c121a543d687a80ab21fd43d664d856721ee0d1469a80bb051a018487d8d8721ea43fc0d281a1033a37fc6788d0f02a6014486090d70d8a028413e820f1ae543fe2b390f7051a1a3c87f50f58ace43dc146868f21ea43fe86d832ca1eb326c2b390f7068a34d401490e31a1e054c87d8d870d361a5c13781d71ae609f4029802d0176435c030868d016606940d084071bfe33c46f890c101b212f487a50fd8ffa1c1287dcc9b0ace43dc1a28d350176435c146806104861a3c346825b04823544014802d006a438c687815300ee1b6435e870321f60cb405981a50342101c6ff8cf11be2036425e8130a1f7159c86d90f78d361a5c347826d04e201b414990f6a1f309c487bc1d904811da63fd8768a1eb04c405087798e0a1b263fe86e4801704c438287090d821b2437287790142002c1f94345832e1a3c14683450659159e2b38dc0a1e71c243ec8778a1e31af4877c717035d1b1606c80510d8943b60d690cf8142433c38b50eb8d1e1a34870c06b02914336866815300d2326a2b3c68f21c243942b38da7067e0cb405282b0a1cb1a3c0cb83410659159e86c8d870ace09146a8824721ca326a874c0d901421b1637186e50dce1af436086c50e2e1c1437e81af0262139c08150e78d1e0cc2872c04700d21a6c34c80c704020234014811902ea438e0ce8c7ca1c3159c86c8d870d361a6434780a7015a02c41468da7048a091c6a88c9b008e02341948341040204640148c7d02e9437e37f87d90e45256638c86f18ffa1bc22b3c9590d1e0cc42b38297051a35cc6d382190406354286ec80d0fc5436e19f8dc0a1b31a3c03690d8a10301bc84047cf90061f3a868c68f0d1a434286cc2930479081e69a90d91b81080e101801f040d436634783410651435e0be868f0d1a05fc0c08d0f19e2435603590d0a1a713fc6ff50d181c60532867c7fb0dc543360a7815102a6330c64d90cb808a0232860c68d087610dc430cde7212e37c22b3d0c921960a5c1468d731b4e08747018dc12182017409281110ace2182865c68f066225660d2819d032e370469a8d0f1bfe1a6c34c8695024a04646fd8517198605d4282815112b1432634790c7814a029c19850c5852e430e0eb820e8fbf1844369c6d30fbd430634b863b0c5601040218556a17f0da41db50bd804200b4100486190c216b451e47ff8ffe1a4a430c6970d2a1a3431d86330c56154433d8393071e28e45118861141610141f68df098fb1a3c346874180d6053236bc44709fd159e6788dfb18fa162451d874113fa16a451b85250cb219b43f686d70f92159c2438a1e8e8337ec2508a1e8657111c2894329865602c419446cf85e61d0c3a286d70d9e1ccc3f68741059e19b410d82e0a16742cc3a150a5861e138c85246d58daa1fda85dc7ef0e6b200c39a46d18fe21b443ac83368927197c1d38492a17302d427e50b783ba00ba85ac7550e7f203439f50b3901a1cca842c2d10e6f1a4c84287368cdf192c33747e78fce189a3d1c7110f1b1fcc3c6470d8f46203438647898f1242c640687a2a15f1e8c40687eca15b072c28e50ab8d1e0bfc18082cb047542a63f98736a14f138c04081c902ed42960e3808102ed428e18786b0a1430a4411d446b88ca11ac1c480190ebe1fec35d47b78fe21fcc3db509f8c9e12642318476a13b076c0ec9094a1370bfc84a806d03b20a4c11d5099888e41da832c36f20c9425e037844106de101a5f1d0970b1616545f1509797ba163c5ec46838d661a0a181c68f06120c0a84ac68f06051d3e3fd874ea1270c343584003800e000c000842f078a121c1d4810321231dbc847c7d90dfd42360d18108a11702bc01750898bb619342a290878d261f04842c7f3100907760ed81dd0c8d420e22083b2a103110c203507f8cf619941dd507d889602da83dc0e108e141e626f8424a0ef066427b50758d6a1a0a839c6650d011eb63fd87aca0e3194c341506f8d1e2d4a836c0cf00b941ae1f1805ca0d303441a582b8a0cf0a3c301506580de11041ff50638d2a1a6428e44f986d20ed227ac4f9016613d2830c693066e20044018756a0bf138c18886b0a0bb138c358505b8d120fb42eb90598982415e34987a320ab20343ff5053852a08f2828c64b0cda1504827c7ef0f7f200c3df504d84a6412e349872f0fc2201a824c68907da1312823c64b0b4a12a433850458c96197433750438c9619bc30c82cea0831a2c162831505e1085e0ef8291042d40fe34484e708ce130281ec2a90bbe094a335c64b0cd5) (ReplayFast.packedGroup 6 0x1b3e03480cb04c2442a2fcc1c302e9159e0e6851c87d7077c1488240826f1a6c1f581a90d32455c09b8175138a457c64f41378d9e41bc8ab83eb161e255c03586950d36451c8a4831303520d5c346831b12921c9c8b180b10166067c6758137199e08542b39153041e156c6688ccd005a074455381f1080e08bc6718729086e18043fe85f919e104de4ab872722c60294058806b0d2a1a6c8a39149062606a41ab86990d1a1a3c1058c6d026e052c0bd9169007a33ba8b4c6950d36451c8a4831303520d5c8b3c261056904de0528957193a01ac00e813719de27140ab8c8304c202328b1c9570e4e01ac34a869b228e452418981a906ae1a64346868f029231f40bd8029003a032c8b28ccf041631b43aa8cef999a2a9c0fa821b18d233bc2d4805c8e4f1a5434d914722920c4c0d4835706aa0b6c16e872718fa00a48b191658516083a8b1c1a90d361a64035868d0d1e05240bd862b0c761a1434b8c7305ce2a9c3aa8c711a6e07c40fa8a3b18d2022c2a98be90b1217748acc66d0faf1a4c3f7880310011c9e16d806b03521a6c34c868d0d1e02c4393817b138a052c014820f194e055c6464727833e02c416d895700d61a343478727138a052c014820f22be329a393c2db0d36451c8a48695062606a41aa8727024a4562393c2db058a1a5434d914722920c4c0d48357053e0d54315863b0d2e08548a98aa70ca21f5c51d81f1059e1ce41738c710fc21c9c11085890b3a154c63447d78ca2454c16d82c5053e022c3eb8c6903ea1664167822122c31ce4640c7e10e4d1f5e5f4862b0c761a5c2a985a908ae2ed21f5d1570d9e41bc8a3914906261a6c34c868d0d2a1a3c587831b1896252c4a48c8106ae33cc4ab8cc905b6345414582150ace454c107855b1a32344c014802d03a22a9c0f8814b029a28ec117817b0166022c39484070c022fa43fe8d291a6a0fac2fcc7d70bf132068ab86cf228e452434d869722c2327c4ab819318fa1af464e802919020b6c6588ca70696083c1488cad195209b41238a3aa2c31b3c8a39149038627148afcaa722bb03bc60a515b803a00f40bd814aa2b31a5434c8517199e34546b68d69090a141461251578d9e0c4c8a3914922ab1a6c34a811502320d5236ac6d50f21454e14590c28f6f1edc28546cfa0de1b3c587475580d61a34347814d02921a6c34c8029003a03743aa82008f4b141424284e50a2e30923aac26102f51d0e40187a48d9f0b14342874318e2192c32e86cf154d1d0e1628aa70ca21d545bd86850d1e0bcc3a1880d0e660b9c6d58cff033a0cc414b828d154e35746c68219059d1d563429153058a1d528a9c68514960b043aac2f30e8620343aa915185560cda3f8c7f30fe11bae37580a0a29f34044ab8cd88f17200c3c5514d8ca20b04168514b848235e28a3c333228e41ba8a4c68f1632451e587831516f545162bf8583089218028a1c2c1059d45066e284391ba144fe035868f047e08f401480b118f944f606e814ca277064c35e49578336255a89cc06b0d1a1a3c06e81650295418e0649062a26f33ec2e28d04a26b119482a513388961802898c19d066144be06390fea25b0a6c300512b81ba438a894d129225632040a88c84a257055c0a98c9ea25332846798155190d42ce32890b2a24f0cc414d912581661802891c42b0c014486694818119c542ce16090b2a23f040406c80d5193d447605086c90e51446e3468d7d212e35ea390c7eb0e41446610c8d12a22f030488ac11f1a29444e02880a121ce041a888c0c5014142ce16790b305e5443e4068742a21b194416790bb0cd943766b285651bb51b6e3fe86daa0ab189c34990550fc51ef62a0862721ba1ef2885c047011944263fe8728a20f072c1ad5105888e34f2881c17f02a6028403c91018dc61fec36c50ff80d200f404650fb8d361a6408790f7821a05d287ac69b0d3200f401f8178a1cb10e421e8dda8d9b1dc405086cd0dd9436637380a0a1a302841d586e721931fac3b64d6380a601546b14dfb86ca123c1d74d3d8d1a13fa645c68d087210f46cb90971b29255e03590d087ef425c6f0400b840e002c1fb90c88d83340c84b8d0487ef43dc86c82970d361a64347868d21ca0cc410780ab016605f40d2819d005a07440eb8177080e37ec1fb8d1b19fa324469e8d751b3e365c0a984bd0492255a1fbc051219643d41fb86c1048a091c64543f784f634a464b8d051bda03040a9843f07ed43d634d869902ee1a346478d3919f634646be8d81049a054c25e89569bf7068405590d91bf63342005c2972186002a864c69b0d2a1a3c864819706b60ca2879d0e70141436e86d80a0a1d31fac37e50e78dfa1fac37350db8dd2423c08050cb80c6019467d506380d205ac86546c58ff61be21fbc05121d1002e0058297041d002e34d8697052e01a42b38269040e1a64346801f005200b487190c9014a02cc0be81a5032e0244046840702ea10240a7800b03421b12005c02921c6074434d8697052e159c13480650502418c028800b21b633f46cf8d9701b210fc25e85c507ee43cc09847098fb21c2286dc2450d8204646d846c18502019434684390b8a288411787290d821b9405080c119e612f4698400b9a7a33d46898d4d1a8a0364060800aa1930a5c87350638d361a5c14b856704d21a3c1988dfb8052438c016868d0166)) (q (ReplayFast.packedGroup 6 0x1a6c34c868f23be37146af8dc31ba248342b285c5169e04ac87b89c0a3bf0bb48ef868d09fe0fc6176868f07e246c46ff50cd821e433487dc1111b614336319921f0c76432c09a9239220a161c912868f219a357c6e18dd10aca17146228b4f025643ec4e050cd85da358c8e8842b015235cc69a81d50186028437287fd0e0a1ca41168243219a04bc06b810d198548e691c8dc51bda48f617691c4a4731a5434c8519247237348e88dfea4731a3425e91d31a42374428385c51879487e0879239230147560618d28a3630bb425e8b3e9aff030c6904135821e04d248fc63b0c6635ec2c3922b236104d66be891f1b0e10e46a9805319f648948658d19026a35fc34684ff1b0e10e46c084bd23a904d668c8d7d1b0e10e46a98053244a04d46bfc0c3014104d66c384391aa6014c37387eb0eda04d490f836524560eac1e281131afd04d637287fd0e0a04d46bc491f821e0a3c0678cfb1afa1a6434686951a3248e48f780b70a32360425e891ea44b489413f827d1abd48969128d78a47348e491e523f9b6236ee25e8dbaa47b02a491dc28f057148e634a869b02220d5209ac4bd02691bd63ec86f4a46f0a341985235885610d48c98dc2a467123c5795231866a06b2917d22f19e146d66cb8d750b8a369a8cbd197236a35d22fbc2db0bed48be2e28cd0a45b48a4671522b9b0e15946a9522985b62c32913c6990d1a1a5c035806900de321421292231a0948961418d52a37b05340149164a34f0b6c8de51a5831a064467589571a1531166af8dd10d1a18ec31985871b8615946224c8ba34e46921fbc68d07ed0d166458da6850b12341428344a3cb47946c3491f8a0e247a911c40d11dd48868b181b4967f1a343478b3ea43f36042238d7aa43b06240c58dcca4371a6434a81a9242f141c28c9216a433348413f8d18a42f1a3461f52158a0e30fa906cdd11abe1a3431d8633074a4832909c76b0eeb1ff43ba521180da0a2405b440380de100a907cd5323063232906c5870aca311a905c76b0eda1ff43f587750dce0fcc050840d04fa32a664991831af104d60848189016a02bc031868f0052034c06d8241026a04c41768ca8a1cf02848738102a4131a34203c06f080d0a1613d82851aa92c9e34c869700e21034212868f164d481e2e28ab4a40b0a2c05b52039b0e460c64d51938532464a8ffd1ff09fd48061458600a3d7062403191eaa3ff111c2258de6a3fb02a405a82b4a3f7112c8fcc2990c0147de225918092ff0cd44bf51f5816a13fa8f9c42f085a376a8f8c279050635528f7c68d23db112c27f51eb81b20b6c88951e98aca2d3a8c1c2892305479e33190549ba3081c6e851e58c1635d28f1c9c50be2270a8f0c0a90571477e6f8863b0c661a3c2c390dd16a1471634c86950d1e14648e28d28a3bb028437387eb0eda0eac2ad85fca36f091c8db51db8d1e01b414a8241005a1a342228406a3b30a5430051d799c235ec6e180d905da04d28eac6e90fb21ec468c8d810a0e13b28e9c68d0d1e0bb459f46ed8dda02828e8c2ed0d1e0fc28e7cceb097a338a430cdff097a21828e6ccf10872338a8e5c7eb0d85471e8c891c690c31a3443051c98d1a370c6e69097097a371288dd11b097a36028e3cd7905023742654cd1902a232a28e2c507168d470e05280b1056944de09b91371a1d470618a81aca32309fc8c851bfa35637340cb8d3087e317145a9401784fe0bb400a8017026a0fc411842dd85da2c6a16bc2dd05ae41528dec48f222543968728de7086a37c28ddcdcd034633628dcc6e3014146de19a82ed13bd46d68cb82791af11b06346843708761b028d9c68d086e10ec6e290971b8512362468285050e357a246cd73050637421fbc3f71bd91226246848920a946c63468d7d097a311a8d7ccf10d1a18ec319868f04622d3c39485870ffa425c3728ce3087202828d6c2ed156d46ae0cc81a51a411f9640187e50c4d46a6685819919e5469e346868f231e0c5459f51a58d1a2db28d1c34b1ab946861b4839a863f0bb418f519f816646760588600a29702c4055868f03a207548a5519b9b0e45e46a851998d321a5403280671a32446c24785190a0e24528cbc27f04ea363a8cac0b3016210d421c8de11bfe464e2bd8604a3230a1c6c350c186660ae221fc43f2181463e3468afa8e47363c16d8cd28bef0604875869b0d1a1a3c035814d01ba1a640d4817b0196034c0a7827d03aa019408086f90dfe1fec3ec87170dd21c8c0d780a1041a1404346806b085617dc05b84fb051e43046ff518da1d21c1a8c5d14716311b2600c80a10d921afa8c4c7b30e55461e8c38d0ea2f307648bc518785da361a3b1c7eb0ec546160ec826c8ee31d4c3b8518380d21a3c12e823ca3030a3c3005101a20202828bfc1d9040145f637280a08ef30bb40508779025d447e346868f223e040403580d3029545ee6ba82ed1b1d0fae03683eaa2f31a3c036825b047d451631d8633228945de176822ca2eb119c27384c2a2e7139c62a5171851a0cb28afc0b122bd45be032822ca2db32043fa414980d61a6c34c868d0d1e0a2c15880a5019605248b5cc7d01ba05ea152c2a5067945a6144824087d71a3c1f5474590061d128b1d0e90e35457e05282b8a2af1a6434686952217147427a47a58d321a543d24cef81a20ae264fc7870ea61b82393c3690765) (ReplayFast.packedGroup 6 0x6540d18d290a3237b42838c58875f04b40599181091a18cc31d858702fa0ebc1f88199123e01c48c1899707ee2abc8e8920e955f0b6c6fa82ed19a10fde34783f715570bb490349978c6618ec2c390e500c61a6434686970d1e35cc6788de71a6a461c16d80d901862ad45588ab322260fb42b083a7155a380c55583e3083d247e319863b0b0e43946b1869b0d321a5c2128177123e265c6468d15081a054c4cd49978d2e1a6421291c9192a469a48fc68f1ae633c464d899705b610341768aac87e318cc1d7812d0166460431d85871ac6018c05880ab0d321a5c34783f1034e247c8bc9183047a09042128aaf0486074406c8b3d220246bc25e91c92346322a1d7c12d0166460424690e51ac6018c34d8695032a068c1f8891f22f204441aa8c8b097a35346989183075e326248fc91f1b01265e0319203233634d41d7c40d017e00d4881412d8d321a5c347812d00da460c1448241003e0ebc5678d0519ee343c64280cf016e265c69b8b0b084a3434206855f17c9265e56783af1a1e33dc680863b0c66161c6818565132e48a46624acf875e1a3c096806d051209045678dd11ae234dc3038dce9ae304b41148acf195245e46a080351abe014c1d791411b8a018c246868f00da0a2412081d11b860d944cb8cd901b2061c00c86bf0ffa1b9405f80a0959f0ebc347812d00da0a24120801f230608a456783a5220a033c4cb80b7161634dc57a8def0c0e37c257ac6970d3210945578af523960b6c3038d70a397469c88ac5f1161d2bd66b982db15e934de067801f18f30f7402e4b0b819e0ec402e4af58d1a480c430840d15a12b3e1d7848d025a460c34c868d0c7618cc34b90e50b0e265c56784e5084a34dc63c8d6519c637c486e8c9705b62bd45858ad5017e47ac233905a9a6f1a5c34c9183084a01b48bc82890d1e08f4121824100c618cc31d858721ca358c0e88229167a46bc8e4920f1a6e103405f80351aba440c88a51c98d2e1a6421282db19063384206856517c946be8c18229234e32548d7920ea34f1a348d38af4992b159464a91af881a2b6a8d3cb0b07da2b5259ec06319e2480c8cd8de701b22cf2567c12d00da0a241d780cf089a02da4cbc68f025a01b414486d704810ebe347812d00da0a2412091830d321a5c2128997089611241d78d0b1a0634046828cf7190a1b5c2068cc505b6123c56743af825a265c224844b0d2e1a648c184250d1e01b4144824104521a341d78dc5195237346e186d7081a12f466c848f1785265e1448600875f018c1d7812d00da0a243478241230647dc8f986d7132e35946718ddb192e37b414182db01b2446e24780bf2225265e8fb8633230202a46b180630d2e1a648c184250d1e01b4144824103a2007c11e824322f208a434d868d0c762abc06c9101097a322c2fe805d0b06463c8aa83e305b605e46538d61241e05542088996a20337846a68c99167b0d9401a840d017e01ec00c91cb0db92abe34b8699084a1a348e78c83116f10345e946d78052042209ad10100f504b631d86330d1e04d41d79137031248746e28d5f1af2374488285c50b0e370c6228565025a2d3a1d7c3af1a0247dc8d243afa3ee487209ac68d026a0ebc89b86d7116e2abc6e28dd10b8a36ac08f8b3d09fe41a61d291c923892cf62239238955f1a3c1768aaf1aca338c16d8ab6955f0bb41d2868d0d1e2abc88d9069167a48bc2e282db1ae541a61d28aaf0d1a13fc834511b888e43368e99069897a473c16d8d6c955f0bb4346868f15622ad425e85c523fe37fa45bc6d7075e44dc45b8dc51ba2171462284bd1b9a36ac092811f22ad22de31983af0c76161c36b9137026a1a3c17688b71aca338c6f890dd05b62aca45bc6d7075e44dc09a922521960fc469e82ed0d1a1a3c5579069116e2ac2834c6330c76161c3478df51ae617148a38d5d06962c626fac68f05b63384678922f23d12abe176868d0d1e37d459e8ab10b8a2abc6b94df585da22dc5578b3fa3a235ca557cd6303aa0b6c6708cc919e248bc2b280c3235d22de05486330c76161c34c86970d1e2ad455985c507da35cc6f38aad0ac2109420f8e03007a41aa36bc3af226e04d43468d791aa6334416d83f7074a1b5c457c68d22362bea1fbc63b0c6635ec2c3922b16190ebe09a86990d2e0a3c1d781371a02341467b8cc5019e0b6c1fb8449016e01a4866922687ef33dc66282db23ee340c9198d0a875f04d41fb83af074a1124882828f0d321a3434b80cf016e01a421288af1b8a47249118c92915f1a3434782ed111e22dc46188af239e0fb416d8d64875f0a3c91290cb0d1a358c8c091f708562abc6e28d5f1b86373466c8365091e12f45758dab04160ebc90590691afd2abe8fb91810d1e0bb48d38b3f239e37d46b28ddb1bda0b6c2478aae9beb1a3c8e784bd1ada378416d8aaf090e04846fa51a78856358c59f91cf23be03646b28ddb1bda47548d351df885612f48e78d6d1a62036416d80c321b50fde14786990d1a1a5c6bc8d7d1aa6334406782db07ee112405b8069114a227c866c42507da225a1fbccd10d1a47dc6bd8d81091e12f45754135821e04d490f9137219a477c88283a507ee37148e48dd10b8a47166e68d210d321a3434a85190a0e30f21fbd105074a44dc176920d23a247141fb520da20a0e9443091d2a3bf043c319863b0b0e))) (q (q (ReplayFast.packedGroup 6 0x14405086e90fb21d4418f85c51aa6278e16d8ac2863f06246b98d8705b60c7a4cbc68f236a45ec8c543af8d2a1a6c07e8357075e278a4c1c68d0d1e2c5458c84bd0b8a37fa116c0fd025a08b46cb860b1be110fe694818900c61a34347843f01422db458d86e302561fec38b81ac845b03f4096822d13060ebc4cb8b230c1635ca591c60b0d1a13fc036868f016a08f412f8ab1843235421d7c0fd025a1a5434d83570d3214641d7860b1a690ebe19a860b0d1a0ebc6ff49838d2a1a6c1ab91f10312018c3468d55068a369c4c18d9f132e00f406384ff00a6111c6ca8aad06ca159437387eb0eda01741de83aa932f1a348fa86bf80da1a6c34b868f21f208f2116c0fd025a47c40c48063053a1afc4cb8ab100d2031c05b84471ac62c8c17689e10dca1ff4394822d03aa2cfa116c0c7007a01a434c8697045a08c412185c50122107c835860f1c052c8e3058d86956303f409686950d360d5c35f86990d2e1a3c136817715622cf407e812d0d2a1a6c1ab86bf0d3205dc55881d500a647c40c4806316461ff43728aac96470bb4031872923a208b41238c9a95633464647833502a626224cbc0fd0d2a1a6c1ab8b23116e47c44cb91b11ad91afe34791b522f62d4a096c6bf025a2ac4593412d825a0a548924ab18d2e1a6c07e812d00da0a54347823d0482076413886bf019202dc225811f1b762ac235fc12d0d1e0a54036824103b203f435f8d651b2e08646a246bf81fa04b414a91250d2e1a6c03682950d1e08f412081d904e21afc22580c7016d1afe34a869b06ae1a643468b4f0a322dac68a86bf1ad92dae34a869b06ae322c25e82191a992d3e34c868d0d2a346c6cf84bd0a324852096d19f02592cf668a91b719192c8e34a869b01fa0d5c430412d81fa04b45918b27823e36c2591cd7d05da365c34d869506ae34a419a868f16352c2e34d869515eb047c1a94acf8dd202824f1cd9f130712f464548b78d361a6434b868f04da05dc45b82ed1306278c25e8d31236e32624f1c68d0d1e2c544f18335048e321a4c1c68d0d1e346c6488d9f02a612f44bc48b78d1a35d46478d191b02054c19a84bd130504b609688b7023e357245bc12d1aa60bb407e8d550d361a3434a868f06ae345419a8b15097a47b46b6412d81fa04b48f788b693c310b488848b780a647c40c488b713c20bb40ea8acf085a03340318d9f018a028437287fd0e0a1ca4116824321fe418c0a78cbd01ae04ba4f0cacf1b0122de34d86990d2e09b421288b705da278464c8acf897a047c558c69b0d2a0d4c64549e18d1a1a3c20689e11646091c25e8d9e916f1a346478d81097a22da096c0fd23e21a6c346869506ae04b48f68997818e014c0c4806310c20bb40ea8aad0dca1ff43828729045a090c87f8997029e04cc09780d9239d2ab621680a1018a030c68d4997818e1a6c34c90f721fd218634a86990a321a346ba8d191b021afe19a83af897a141c5b5412d8d2a1a6c07e83570d321a3434b842502ee47b434d869704da1a6434686950d1e146409682ed0d7e12f44bc8b2316762c544f180750356321a096c6950d3214646ba8c8f1a32360420683350a0e2d6207ec68f025a02ac058817d01fa34046828cf700ce014c141919f226e343c8bc9183047a10e467a8c85048600d42068135017646a467981950242331468382db090a2bca07ec12d016202ac34780fd075e357c4308d7922f209046a08d370436373a430c12d075e03f46af8dc5155a37442e288610c66265c8d58199228212348a5805300c605f405980a501561a6431d86971afe028437287fd0e5208bc1218ab1007a024463c841f0afe2ace1b483d707692ac66e2869b0d321a5c649842502ee10340a98998932f069c48fc11f1b5521860ca81a320d10ebe07e812d016202ac3478aad075e35946f8886119c60b6c48f8d7d048234dc3038dee923f1a3c8d64861a1f60ebe347812d016202ac1d78241005a1a6c34c88610332460c0bb9179045218cc5598aad01fa02cc315863b0d2a1a5c2128d370afe154c1da83db0cf6247c8e58ab1132e0b6c593920e95631a6c34c817723c604ac89491551915247e64d8e03081a2f8a1d7c12d10c22acc1d748af8b8a462a1d7c199123e0eba430cab3155a03f41d2812d016202ac34788610452460c12083a50c7618cc69b857f15e9218645782ed219a2182457cd5319a20b6c45748618d1a1a3c55a8ab10b8a2182559c12d032a0294058869b0d2a0444557c35505712ab68cf812c935b0494885491f8332029434c868d0d2a00f427a805d07ef12cc28e43af8d361a6434b868f084a05dc48f82ed075e265c16d8d1507ee32324cbc68f19920fdc641491f9a32354c6478cd1081a054c16d89688d7f1a3c64c8d3107ef054c206897687e3141c59d43af8d1a1a3c55a8ab107da2ab207ec063025a05f40598d632302439424683af1b8a357c6e88dc322960d942b280fd19b203641f885c51af232a48bc8d41006a006435f87fd0dca1dac0508dfb017646fa1f8c6331abe02cc8c08dd11b86159431d85870d361a643478c45169e12f40958dcd138236ac0cc811902e903f66af80b3230237446e185650c6618ec2c3869b0d321a3407e81952376348425e8c450b8a35e4654918302a605dc4d643af8c6604b405991810c76161c1d78d651be2437491686990d2a) (ReplayFast.packedGroup 6 0x12fe06789570d361a5c15d826f227200f4093805d096e1c2a1f8c06b0d1a1a3c15c8705016244f21bcc06b0d361a64346868f22b50b76645922f07da0b7456d4231824a04640678957025a04a409b806b0d3218ac346863f0c7618cc34a86970c7a147425f81e7046200f402e872305d219ec63c83e305720de420f80b109ea00bc8d280d307e235946948d7d23aa17dc67143f1991648bc1f883ed115e2b6c2e282db1aa51c8e08c895705ce1c2a118c69b0d3205ec11890ea8e1700f438587231aca351410d8dee8e4748bc0c687230b8a330c45780d507e11c8e6a98d3904363612385c0cf00ba18ac31d86330d2e31e41f185870aae16ba382c69b0d320ae415d80b104c205ec87544bf8232033c3aa80b122ce08c60be8129026e255c035869b0d321a34347823102f6052c06983f11aca34a46718cb7192e0b6c0ab897487e304b4033922f085a028437387eb0dfa040416ec2db1aa617146b940fd851e005c4ab8129026e01ac34d86990d1a1a5c34780fd230609042128029029605ec8aa8119191636c40dec3ed19ae08f456d40fd851e005c067869b0d2a03f40de8aae85af0fb456d423d85b635720dec28f019e0ae4092811912ae04b419981bd1aca448469491d519c632dc6f482db01aa14249108100837b033c14781bd056a033c01e805d024a04641478129026e255c30085fd0166451487583e3011608f416b83ed231e0b6c2058d6085af1a5434c851d15b60b6c6538d691ac211d45dc85091a2908f634a86990a3a332464e8ce719ba142423a840b177106f6067828f0d361a5c1f840fd81fa005a096c05100a6333a07ec7550166460200bc0fd07d6005c89b812d0532430c67e829919ea17f410f856f1a1904b600b8d0501fa0fac89b843f1a060d9421a82991a0233ec13f90cb05ba34341e3812d047a33ca096c0550306030c8ee4017825a36ac08f8016825b04b400b80fd037a047c25f82d71b8112fe14c8c8b226648fa0dec017037a2c2a244c3db0af90e860eb82ef8532083a0dec01705de04b408f8dc1037a0b5e16b8db0837b005c08f8db101fa005c1f5812d0d36454c34b83a104de00f408780d122ca0744145821500ba01a40e181bd011e4814204842b076212221d0c0d105160ad2177c017164e03f421f801701a20a2c216812d074200f408782ef081245940e882b90913005c08f827f031203f41f590cb0d1a07340e184f521fe090c8bb872b0f661c2c3bd8dbb23ae0d941f943a181a20a2c1f5869b0d2e454c1f842ef8c7618ac16e869722a6154c21f80d100ba04848b283e7005a0e8216ec28b0ade17f2096c0fd002e0fac08f8d76802f005c6e280fd07d6432c09684bf246a34840bf8d8f01820fac8cb843f1b86015405086e90fb21ec46bc8c770d2a1a6434686850d1e47e422585191b9a12f428391c5167613ac2df85c705de122200bc6950d3604b41ab80fd07d61a3c00b8d971a5235f419a82dc8dcb075c102401781fa04b434a869b06ae0fac00b91e505da1b9438287230d1a1ca605280a909fd1c8e1f586950d360d5c38286990d1a0174885868d096613d2382c86123620bb46cf8d31066a260a372c6990d1a1a5c347803f007a43d40219129084e25e44bd83ed12ed005e07e843f053204b434a869b06ae06241f59197219647e4054844b116e21843918b4f007a2ab437286e70ffa1fac38287290eda005c2fe83eb087e1c8c2ad856f0ea20ef402e4751885a0eac3078de4825b04b43a880fc915f030c69a4751819e0a2c34d86990d1a1a5415c89ad06a908c606180bf190d08b61e390d0825b04b41168dc4825b03f41f5812d1bda48f46be412d81fa04b490e83eb2196454c11843f184de0ad2118c7511a62030c21686950d3214648c8868f07e21d446ff8d8105da17140e988c1223a08c23a8c6950d32146434684bd2362485468c412d81fa0a2c06782b907d622e4457843f0e461d4409648b984fe48646c084bd243522be14591228ea30fac0618d19236234c2391c6950d32146434780551af6378469382ed0a0e22e221fc449232504b690e83eb219604b405043f18d1a1a3c69c8d4d1a260bb425e83f0825b1b943fe87290dc61fec3bf869b22a6033c14583eb21961a6434b8601056a02bc121826f007a01748aa83bd02ea459404781d1081245dc68c8d810a0e117a07ec0fd025a08f608f8cfe81fb04b407e843f047a343c3058cfc8d8301b4829443f81fa04b46808cf723e233f467980c11a0a019c0c180531a161b0405086e30ff61c5c19a8d0b19e6030428381b4825b04b448f812d01fa371421f84bf9ba2182c6c7443f847a08b21d7c2950c090c7e020805c847b112c8ce8d3c845b34846e684bd0d2a1a6490b412d825a03f4116823d0c16047c6c642d78d1e0bb4457423d823e3702116c12d01fa47c434d869506ae08b411e8d651b2e34a40298335018210fc6f681a313c6338a11ec22d016202ac34a869b01fa0d5c096868f075e13940d1831f047a1afc12f82d71a2a446468d42d7991612fc3428723066a45243a885c10b72265c6398ccf05ae2b0a4cbc21915860b6c6664751956235ca391cc8b097e1a3c6aa8c750e462b0c8a3905b156e322c095897501162b6a18fc6950d360d5c8f8868f132e0c7c68a8d191a6a332416d8aaa863f322c0c48063066a03048a483ef245e)) (q (ReplayFast.packedGroup 6 0x1a4a361c8090d251af640086928d77201c3494685900a1a4a313c7e90c4d1a0e3f1862680331b2c00c46818d8e006233fc6c3003119f635d80188cf7036402890d685b305fc16c462b8ca2450a2fbc68922e916fe03690a08ab3194c34145578ca641ca2aac65320e90ffe03783fe812701a4049409180d202422a9c6550aa510060378400880b01bc202424180da090211cc06d047108ee036823a847f01b411f42ff8d1e0bfa2a8c6530cf5134634684d089a71a3426944d58d1a1352267c68d099d023e034808e811b01a404644d78caa154225fc6550ab1123632a8554891319542ab44818ca619f221fc6530d010de6329867e860b1a3c18243018d1e0c0217ec68f05f9051e0358146828b01ac0a2414b80d6052a1acc68d09ad0d461b7908285df010483642dd8bce1ac216cc06301ae054409742d78d721ac211ec73902e71f84397417182e61abc0b842318bd609a20dec1bd02a6054470d41bd9c8e055474f414d8bd6107a09bc6a10d5e0d4a096c3590d460d4207ec1370d1a312c837812b1389034e36c80a18ff61c0a00bc0a11b62005c0508daa802f005c05080d3032604a409b80fd07d61a34347806b029a00a41078299046103f600b812912ae028409b869501fa1a6c1a980d303261af434c8697047a109416b40d3802e03f4050812912ae04dc34a869b06a6034c6d581bd025a0fac8cb412d802e03f405080d306f204a44ab81370d2a1a6c1a9806b0d321a3434b868f19160fbc0de83eb05ba31f40a580b1014a067c10781d704d202440bd811b025a0b6468f42dd86f2255c31d8633005203741078213024e029c14c805d07ca1222069c01706f202844ab86990d2e0b74052805d05de44e4069812685df1a6434b842485bb005c1bc80a112ae01ac34d86990d1a1a5c34790eb029a03740bd8127018e0174069c3e1083d028608f80fd002e04a405083eb232e034c8a78dc51a42363c02881810232019c0608cb301aa04946e482dd033e373417785be85bb005c094914f1a4203f46c78dc5030201441f59197091a43aa069c6950d3603f41ab801712ae1a640698d971a52338c08c80c1066a04946f482dd033e37b428b84850a0a2d9216ecde912ae338c65b80d500a234a489090eb029e06b438d87eb0dfa040c24291571bd9034e07e80a107d6465c00b8119024a04b4028818d01a602c40cf82ef05b232846968d3101aa121421f42d98d2a1a6428b818d05ba030419a82d885df10dc8ca42d980a2019c035868d0d1e0b640a5814f21d90b766ce82dd1b3d0b66014820e81a7005c07e83eb232e04b40c6805100d61a34347814d01a610b416c82ef087f040c37f87d90dd21202177cd2d090a455c69842d9802e43ac0a780fd07d6465c096818d00a2019c16c80c1066a43b216cc0170d1a1a3c035814d005203f41f58d9d05de46d43d291571b3d04b603380fd07d6465c34a869b06ae005c4ab8cc919a60cd409682d9086a473421f8ce0825b0fac02a88d319c210fc91740a181fa005c4ab8129025a02848a78dc51abe34846c781810232019c0608277196603540928dc9097e43ac0cf8dcd236616fe24290e6897f37246908d5f04ee0604096848d829e030403389e10a1243c437140a1802e255c09680fd014235946cb91211a52338c08c82db01820cd465b8149024a1be46f487fb0e2e0fc628481b48143005c4ab86950d3603f41ab8c8b23e204a409b812d00ce0fbc09282d9031a0fc405280b9091a02821f8c01701fa1a5434d8357191604a409b83ef023204941bc83ed00ba0ef44ab812d23e2019c16c818d09021b8c37387fb0fd61dfc37e848d033e12fc0a783f101aa32b465d8cbd0a06117c0608ca0897f06344ab812d00d61a34347814b223e034c16d81031ad212146b6448d92ae04b4035868d0d1e43ac0a6814f01a60fc2240c06715590fc60c686e30dce1fec3f587170dfa040416d8d551a2a445c91842d992ae3324669818301820cd405086e30ff61c5c0da81ad19ce14140a78ceb033e43aa0a4c0d5020103f607e801700d61a343478149032646f20a4c0fd05160fac00b869b0d2a1a5c16c83550292454c13782df81960ae216cc01701fa45940148c7d033e255c0948137014a04940be80b30d1e01ac346814b0d321a5428c82d91a52338c6f48ded05bb14142428c2885b3053c14583eb12ae48048e3922f00a20ae419982d9085a019c06190ec85b334642e28d3481fb005c035868d0d1e03f40c9814d00520b64347916885b3005c07e9225123e1a34347806b0326053406990eb01a21af4094813712ae047c0e1823d05b204b434c8697084a0b746be8df119c6325c032818d020210cc05f90f285b31a34347806b029a034c094813712ae1a6434b828f016e1094215844b0892469416b8d7d19c6325c6f68ddb00ca446a16bc2d7191508f611e8cd681fb005c07e8dc500d61a6c34c868d0d1e0b648c18289048200a40a5817b023236aa16cc0671a4204a48a781811abe255c0968137244a35e42df85c71afe10b405086e70fd61bf46d5818118ee1a1408c81251966372406a810102060b6416f848120a906f60de8c8a846335dc2e28dc081fb005c067806b0d361a64346868f01fa460c14482410052052c0bd9155057103f600b80fd091a04a409b869b0d2a08c41aa84bf019e0fc21bcc03f06f1) (q (ReplayFast.packedGroup 6 0x2ac011810899f3139426147d380d201ac7848e8902ae38c217ac68b00da01ac17a8cf90fa5380e557826e8fbf1f7c35d4dff80d201b40358e331e16055c7454df18a4637c26fdc01b004a08126fac5d30bba23ea490c12b124137c62ca854085e31a2c1784da780d201ac6cecda71b3a3a6c0aa8e429b4f369c7874dab8e7a36aa6f7c06900d63c3471b81571d1937b6177835a9bd317644524de7858242126f2c023003603ea6f0c8f3094a23a26edc909094a24ba6e7c1c306a9373644c84a511413726034806b09c237160e281769b8702b405182b49b8312942328cc399861a126ddcce708ed36c6357835a9b571fe43364da79d1e055c71c4d9d82a2054c70a4d9782aa39226c6c28b1afd361e024809085e3176411587ff221e0bc20f1c1e303ca191a6c2c64703ca4252375c06504ea1baa6bfc1d7042135ee068834b056135e62b283ac9aef036469b4d758a0613ba6b9c0cb04ba02426b8c199016d35b622483b89ad339bc0198eb89a2b176c68a4d6588ca130a2a1c5230a85358e206840b1c2d35863eb90449abf0aa48304d538c221b4c3fa4d519dfa3bfc2af8ed89a9b12f41f94d458ea61b0a3e4c0390f9135060368293016d34f606a80d91c0d34e607387409a6f01448734d35830e04bc8c681029a6302a40538600812712242f385e9012534b621e855d075534a605a80a90422349e00f805c9a43066c071810899ff110467f42bb830243cc082426584ca032c04842b38576029c1594759a1521d6268fc4e3011605ea68cc5a10b322a7a68ac5210a81344e231849708f11ef629087bc9a1b12d427085169a171ad43584d0785260cba680c2e706f133fe1b783b48747194435d4399873200841d14cf58092105c679c36b073533c62a886350aa533ae15f873d059d339e39786c28c431e2c3df853f0c4211da671c4630f1611da670c14102f117362ec87ff0e0a173266ec6b70a2533663c684768b9f1aec39185ce86db19042a984d7009e0db41cd4cd78936331423c4ccf89ba33360a084d0999314bc0174cc58e5e1fdc3374cc38f1a11e265ec293065932ee3f7866e996f1fc423c86170cdd32ce297852d005d32b6252847706f610a2654c6350911329e0308065054e0952650c3090d6132760e481bb016d326e154825482b703bc0ad4c99893619ba64ac49b18e5324e39186ba992304740ba4c8d8d26184c3374c8b8ffe0b0488782f4990f1f5c3354c8585820bd2641c1d9047531de033806517c531d622585fe98e71f5c3374c4580c601840d5815897c7148c2e74b6b88ca13125a7c29305f244c259fc06708721d7259ec069019202da59dc4e3214a0c3c05b806902ed2c9e26d84d496470da41e983b2963706b44038076963301240474b158db61daa585c6c50db12ac60ab8076955f19541024aad89c205ea555c4d909be051c00e808e93c700f404749e18bd6109a28dc4b30a2b146c3508514935b01dc40381ae932f15542ac81ce9307033c4bdc04320d525e605f8037082201ea3bcc04107ca01722bcc0a5056915de25d84f681c300ac06f80e1077615dc2bc864686e70dcc1b8864684c7019413f877882df098c0b7912e92ef10c43ae4347868e1ac248fd0b5066d234e36290ee918343f438c81ac91730c9405b48b7834a2012457c50908bd21861af83a8901b036c084480b80560eca404c1af00f2201e36d8718900b0a6c83e4803888e0ee2400c6f30db91ff61b487fb888e0eca3f9c2c105e11fae20880788fd3029c05283268fcf00b410247e3859e1cd43ab83368fc314240d747d98206423c34047d3a21e1ffa3e6c6c708120e2a3e5c75d21dd1f2623a80f48f87427410047c1834a13da3ddc6f50d011ee634187328f6b1584135c35f0755099e13586ad04cd1ece2ed86bc8f631dfc22f416d82da02323d4c0d902fe1b6436f80a10d9604bc0d682eb06660c9a3d2c369073d1e86349875506711e7e0c5875c8f3b0a6c197479787ba0c7a09ac061026911ae05d910288d311a4235479189ca46623c3c65320fd1df6347909a829306040a4477b8d1642ca2e6c6870b99173e34385ce8b971a1c2e545c98d0e1722260c6890981150e3268542825f018c097407b80c201ea117c065045d04c60318130875701541d5407780c201da1fac06707e90ea602a83a8875b01541d6413380c604ca106c0530419041e028810682070144081410580a20412080c05102010fce03383f280f3018403c407d80c201f2169c65105a50b4632882d085ab194416a447b8c9e11ea23fc64f08fd11f6327847c88f3193c23c42cf8ca20b3a336c64b0cd90bc634582f0898b1a2426244c38d12130a17ac68b05e90bce34582f28ce3192c33844778c9e11da2a2c64d0a8914fe326853e8a8319342a047738fe61f9a3b6c7f30f2d1d9e3f987c08d7b200c35e472d90061cb2387c8030e1d19fe3f5867e8ec31fac3ce46f38fd61bca3aec7fb237119f63fd867c8eb71fec3b947558eba1d6a3a6c75d0e991cf63ae873c8e631d7439847158eba1c523a9c7bb0f711d463dd87a88e5f1eec3c8472b8f761df2389c7bb0e251c8e3f087d28e3b1f843e5470b8fc21f0a341c80d0d051c1640687cc8e0720343e446ff8ea61ed237ec7530f411be63a987868dd31d4c3b346e78fb21ec2371c7d90f3d1b2e3ec871c8d8f1ff43b046939016) (ReplayFast.packedGroup 6 0x1b417886270b76208c4848075045639622ddc64f19ce16ea313c4db05e21a2c474864f0d861cbc3138d1286b302bc055806f00d618dc27e83588c4f136c41080ef10e516ee23184971a2611dc25b85bb01de20841bf881c8b7721cc1bf8870863b1a2c0de806f00d6210c6f4831d114216ec44f88990c9e1b0c397889d0c4e344c27284d309ba205c07788688c4f1a2c6f4864f0d861cbc034806b092e118c2de81a908f203ac0b8881702a237ba2decd450a1516ee2dd8817061e22844218de90d1601a403588990c9e22742de817901d6339c68945bd91422274273889908ca193c271889720b622922ddc12b114212ec4218de90d1602bc055806b09ee22742fb84e70ea23424361431d80be22a40de85bb116a205c095831d108516ee35a81bd00de01ac44f84d90683135431b84b506f1017e02f88aa863b01b40358f1b0456229218dc1cd024d0bd60e6835a80bf0d0402f81bd06363c5c4a5891104561764162806900da0bd418e8e5902a6073479b431d8bb2192c34586bd0fde197464c8916863722d418d88a08497189c039c72f08ed017e1a0805f00e6092c280831a849f138c212424b837a01cc32e864b0d1601a40368823094a205433787ef0e6a1af4315824f0496396218dc2c50c961a2c05780ad015601a4035830f038605dc0b88b3b09ba03ac43b82d10e7a1a4c178c5e510f901ce280864b0d1601a40358de9102e0c3c6e688990d861cbc0e1817702e213740758e7e80bf16ec44c8341037a38cc32e864b0d1601bc034805f00da01ac2ef86bd0fde19bc24f8919058a08ac1788f1b1db639647d7831d063601cc2168d768b770d04325868b094a22ac32e866f0fde177c35e4341837a210c428834110220b1432e868b00d2008c00d806b0b76216441f80fb01de073474c8e8d02a6384a2ddc64b00de01b4252866f0fde1af4435884d10661f9442e85bb0b7a3eba419c06f00d611842328b2710ad0d0632e830f116a21641a084651186137442b4341894a01bc034806b0cde1fbc3c5847908ee03ac0bc84e3109a10442058e6a837b38cc173894f068206f44198843110222ea461c06f00d6118423284d510ad22ee162865d10a2204445d849b10a522ee41f80ef111f0b4439e87f90cdd2206421865d061e22d442c8851094a19bc3f7878b038601a4035817702e213740758e8110ad21ae2eb885c908f03ac47748339156197442380ad004a083c1a5833f00d201ac4358171069220ca435c86b1bc920ce34588330ba63782435c65d0d1602bc05680ab00d62cec6fa8de0869337fc6d382ed0691211e186806900da09b413385e91bf520662a086d38e161ce20dec2e7129e223c32e81bd0fde37020dec341108e220471982e7129e223c4358819061a1974056806900da009403587bf041e16846e087f519021b4c0de81e9117609b414f833f069608846d3834905b6391c0a881551c4d22ee2e885e9118637c445f41bd90d62064186806f00d201b4133826f053e0cfc1a585d11bfe0d2446181bd0b421714308488185ce253c4478341108e21ac6f2487b857e0b42435c8b51c4a22ec0f4887b01d621ac15f82d30e7a1fe4440487b861a01a4036806b02e205e41a586ab04d90d06173894f068221ec44748b5861e01a40358cb6910703ac0bc4881a08a127c45a487b8cba21ac3e9c1f1057e3c3c167434185ce253c719887b06820094121801b04021f4c1218f5b00d601b478a80ad004a083c19f8d7b1c951f4e0f8811f023237fc40a4341815a090c05182b506810d26034806b0fa6369a1a0c22b06921abc35082e7129e0d041ab83131102229432e82c51dfe0bca440c87b04561a2c32588a51242197426c84db1bb623ec2f28c728683090c034801b004a0d0444182ed1102080472648838486006c0128e2e869338cc173894f1d1e3a5c43d81cd0691220612482451cc10d261a4834f06820d2c0568025041e3ca47148883110138a6345864b1bd221a40f887378e6e18aa440c24300360094100806900da3a7c44086550d62179c78680751ca238a416d8e5a9eb701b41538f609c973a7c7258816910708ac7ad81f111053d6e452865d1bb619bc4418e358fde1cd43154e2f9c6a08047174e3580d201ac12482451c693ca6121801b004a0804056820f00d201b440b881503e238bc74f82ed1c9b39341238f689d2f0b9c4a7887b1d2e205c78bc8150cba07c43158f0f8e7a1fe46e04e9785ce253c43d8de51d2d22060f881f311013c360f888729e1719746f04eff8e8e3b4e3f88dc09d93148c2a04e979bfe3906115894a9bff01b46ff8e4102a6055474b4e419bfe01a40368e0f02a23902725c06900da392c0a98f289d1f02b4055806f0662005a6f0c64b0fae37062d0866c924324844194cb789c2072c0bb48ef8c96129436186850e5e32da43ec5d911f521ee18780af015a02ac034806b038637240b88177167603ac26e8877229a1cec39e872f10f637844748e8111dd21ee345864b1d1d21de345864b10fa21cc43b887b0bca370274fcf651da60b6c7ad4e9b8b321502747c5e50d253a2e1f684c09d03119423c4e7f88f2119444f4e479cfe38140a98e809c8711e471cc2d11c6f1cf43c94e2f80d201b40358e2f1e2a091c78b4e25861e01a4036806b04ce09bc1a586ab02ed1f4e3e982db1cfe3b240ab8e249c67))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac2713c55909e9345626e8f1a9a1f10b473545fd833e17f2682c19f1c8d340e0198e26996f138c65b45438baa150a2e4c5d30b9133ee2c58d1499ef06943ce414980a2052263cc0cf18f10fae031868d00ce341484b8d0300ca33ec1f58cf723b6343c31d86331e1d052e346868f029600ac87080b3080e067400b486b807a21aa747c68f1d1d33367898f29012108fe2018401005a0dd4666823e9e53007c010823b016a100278dc14109a53c5e0a084d10c8a425278ac06300ca3212789c0a7015208ec01684009e23112c14a80b69e1f15942c389449e1b111c591425584aa222a649c689124d095612a894898ef07e412b45cd8396212a12ac5d104aa173463b88650bd224fa2e6c5d10d0e194464942558d0e194403380650b9a0184032904b0c16095277fd04b04a93a6e0fa8e9a9dbb1f5439882549db70a2c10a4ecd80520074102416d819205b2753c1d7042514fe2ed853e875f11141d747c188961f02752c04b01f53a7e7fb90030b8a3eca74cc3850a853a5e2e985dd0bb62f6a71ec5df1429365e71e8d971e25167e2cb85910b3e318a746cbb30be22ed2741c0cf057139fe2d185a117552ec62c585970b2a2ec25d4cbab0b1e2ea2402c0c71009278e06389e28a6714cc0174e6b86c2102c1f94e6986620cbc1839094912f15b444b45bf83be16fa730c03b079a14ec1c545fd8886132c27d45fb8bf602d42fe4e5d8bc214fa72dc2bf20a93966271817a9c53055c7144e5182be023a726c46508ed202601988089c9710241cd4e478996051a722c2010911390632984b88dd745bc8c486ea9637055c05d8b1a9c7b055c0a88e3c9bdf123c6f78e3b831e38be24781029c53093403b4e2782ae02ec03c4e258066055407a47078de61c1a069c03901a520260ab8808900300cc05d88009c07093403d4dff8a56135a1a6c4eb0dfe1c021a3c34d068d1b5636a86709beb0c2c0a34df18e7a0b526f7c7010dfe13ba6f4c65b0cdd379633690bb05a1376e16a8dcd8da615126d3c181036935ee30c82d09aef1fbc39a887a9a8b1dbc864908f21b200340814d1f8a4617542a04d098a56154a2c2c5b70b6a14ac244446b80c611aa2c0c5850c6a1602400c1571001336666c8f1102aa391266cc15702a238ea15dc2db05060aea65bc5eb011610a264cc30b065924be1b283f29257061c6bb49218fde245e39a82ce922707e42f18544900301e440080f491870c2c461491188c6124a484cb1500f1241e2f486b0920b118c23b47e3857e1f8a479c75711df0aac19e48ed9a2a23a636982ce820f083486f810691cb23947d38f9d0aba3ea2472c8e5205a157c81748e58ac2159481d48e18c02161246fc3111a3d230e26e814102e922ee26e86b0914b14ac2c148a18d52380a44fc30905fd034e05f818b02aa12f43f580d310f922761af83c107512266216840b07e60e243b18776912f11241da4887882e22061b583fe90fb035c0aa813090ef0c2c82e487386ee191a438c0a306d60134017486b818e0172434c44506ee100242ecc9d109514de32687330e7a1a0c3fc85370cd51c367528ea7090e3a0a0acc70d02b1216634783070d61215e35b909290a70e0c428c5230a7d213630b86191c85212e270851890871654421870b0a821854311866d21760b4a421c7390fea0b4c30c866c907f065c6a04837840e0a6c2fe48338d5a1aac0bb8175008a0242408c52b102120ae2a984d7009e33ca2e4c5f10a4a1722413c3110bd6022c1364823871e0e5401747378ca21cda40ecf7d1f1217147c848178b26250a40ac66506831ad424042f18d0a42a416741bd9f6639bc1238fc680bf2324178805f10ce22d441d81bd068204ac720806d00d63c6a1a0c1bd0d6e24a426c806f00d60d0202fc05f129d0bc602f82f1129d20462d484d68b771984292905489ef221c0778836863b093472c42f18b760bc4413881105e206f440a80af015601ac48984f7063920560de86b500d2009c00d835910a624142408379102a238440b88ed00ea0dfc1cd8e68902f136c40b481185e206f4037806b09ca20441ac84d3122e136c40a88ed08aa2382408c2f1037a204448c891310a601b4035822b104e04ac78d4811861e1ad40de80ad0156028c19882b506a51e56037806b09ba134a178c2f10b770c3c0de86b5015a02ac1988dce863b04ac79042f1837a0c7417885bb0f2a02bc05584f71022207449a482186f6336240ec4e712512046719881d10223e3240ec06d00d63b3476e822b1241204605680ab05b60cc47f14795815a189e012820e8b7702bc05584f700d6216440888570256139c79042f18d6a0c740de806f00d60d6424083790c4e134c26a84e508c2205c178885908b22132178c6b509020de440b881505e2241c474845511bd0bc640b82f10d1616ec3ca481780de01a440b83df0841205e0378069004e006c40e806f00d2179c21247958c9e125433182c50d1612dc4728817104224ac24987950fca1494497482180de01a4013801b0b4e20761cf8420902f2394327868b05e223cc1bf8dba8c4f06f41ac8069004e006c03684db102a0e6c31388e510b220ac48388f306fe01d472e822b125d205635a84b706f1189e26d81bd0d6a0d641bc84950d16189c428884d0c9e118c43586c30e5e11dc1bf84b71095189e26d81bd0d6a0d641bc868b00d2) (ReplayFast.packedGroup 6 0x186489452178cb6197457652158ca230f458086891ac1483e1b58400a41b195434782cb0a5e191a8ebc5d323ad476e2e991daa417482c2eb85d91415482e51c85e517cd481e2d3843e9413174c50452038bbe276a8b7c4d722de12fa900c1f1059d47fe2c1857f08920eca8d5c0b1034a42aa169d1df14320b4c60285d90d0e19441f491ab17f943b62f390eca3f319542f38876a36b08a48da51f783ba08028eec12909892bc618981a906750b4e51d91dd080a305462e91c90ca231a40fc8af10d0a186c30f89c501de0b4c8eac7390e163a62578d0a90f1a475407782d31a260afc57851d58e5625ca8e7c6891895220e32886850d7642a40b982d304ae01c44415143857e0b443c9c33d01d606a40ba440598ba1e4c2028375199e47523c9c4e318ba477460a830b239e050478b83fb09a2191417f81c1107e05d40758c371a261e4c634873d2285473e1f491dd2392473c62e45f981d617e28fac4b70aad47568ee91c923a947768ee91e318b947768ee839320de31728f9c1f10e5547c632e9128a3231a248c851ef8d7a1d5c19e4405880a137411f8f16a3bb31748ee91e388b22fa28eed1dd23c6136c2f3912f085147b6077887b1601473e32891cea3d744f44e251e983d214ac8f2c5890919478e8ee91df89ba3c5c11f85e722e9477662e91d723a9476e2ef8a38a3ab19448ea51d78bbe28ea8eac3e9239f473c62551d386d61012504c5dd0bbe28228e8c65d161d473e34486c30ea240fc61b50518cb644a248bd0510fde188c48b51cd8c3223a28e5c045011945160fc9144a39328ec2f18c68a38f40fc61c51c583f246ba8dfc6870d0946f684a82ff052608ea8ddc64b1ac22c228dcc64b18e546de32c865b1869321e3258c86a36b0c4c18051b381d621ea8d8c1f1145946be3289144a35b1944606918914311b46368866ca3571b0c3a8903f17e9214e14f8852a353119c5f951a7a07e29d28d2c6590cb630ca428c85100e701cc3e251a388c630720b4c16904dd421e8438850a33b2b6c83f8be4a31b1cf48c6519b8bc246661c28dbaa32b128c1c1847690ef1a3c43b51938bb21b0a8c8c4651b7532ee15f87e51975463e854918d8c320b3a8c5c49b185146260fc9122a30f18a4316857ca30708a45f14e399c7211fa8c0c01f22c909263438248a2f71c0c3f64cc9897e154c1cb8cc8a2f343fc5ff51778da60b528bac30b09b60fec0a08f1709a21904322877d05fe122420b8177038220fa8b7c6430ef945a60f48552a2b7418c689515788c64396872887aa2ab126c2538b969b77193c6dd504583f224864909044838302040e0817690a706a419e459b8b36214a735c1f90e570afc167441388ea150a124c3850bae193c36186851eb61cac3b38413049239aa78bc4dd06163c5a439c37510e537c66f88692a29f0c1c685514b893612946105149a27a31528a3c1f905a928162ea8a04939717642eb89ca847f3334037823f061605040bb80b5016642ac0e1832ea28b33ac349514394762c3c0fc9102a28345042f185e11411450651785e517b528162ec85d7140944f6252913981de439a4cec49f133944de14f8268a1cf2134873513389362a1285dd0bb0cd544c639d873d0e5e1a4c30e847c9ec33d8423e51298ca231ca673cce708fd43e687c8c52a24b0dbc2208400934f126c4d351238d0e148c2ea9121a10e1502490c2bf124132863478ca0a23f19942c3511d8152101a857d0af0989446e0158406a2330c3468545858b0a12fa88bc28904814446014802b048202d420350f1816202cc878510b81d64532642c129190943762ed90dc9da73b4c3e8510588c61dca881c2bf05a5440632986b30d6143fe24f8beea1f7196c6184be38baa2f8a87cc497185d43de31282ce995b138c3f7878b1959379e34586511bcd43ce39787c483cb07940ec8552a1e3090401684069737126c2538b9aa1df126c61250ed87262042875c19b01c6051a873c66f1ecb1fbc39a878b1ec9439671b8478a1bf07a41bd8488a1bb16543eb50d78fde19c26bdc6bd0d0a1fbc8548d7b0cd942d62d3852b2169433607782d49bff169c6ff50cb99ce11f285ac6650af942ce85482d4a143127c2548b8a8eb303bc3ac478988ca2dac3c48476a13718843f74759835621ec3ac833ca0d3118c8344cd788c6335a849c4a508fd210e0fa8842a1070abc1384d0b8ca6342a83fc2bf0b7541f62f88c10a0eb0e0c84f50738b0e15fc2d583b2a0df11745da506b8962144a834c0ef19af196c66b4d779aee4112831c7930e7a21ea82ec39703fe1222829c64b0c9e29fa81dc193016d40be1cb84288b9f1a1c2e7502d85120ae27f1c7ef0cd53ece1f081269f5f19347ad4fa78b2e214a7cec0dd01f52e7625184a5092e2e7278dcf1b1ed3140c2848d2e9eb71a1c2ea8f5a9ecb11e47b0c62505a1322e3458c8a9eb7148c2e74f378bb6319a3ebc7d70ce13ca6252849715113c6e69585071be53c4e25184a514cd3c3e3438aa69d37176c2e98a9c91db162c47649ad817626b2131c18904c538a60608e28901302ec40448a18d4a228244cc3611131210e2ed88429aeb10c46ba40e18892038274cc5db1d3539ae2ea8e98900b01a44024e2581ae3892701c0351c05214e2ea88529a1b07146864d79887a35e23f5c0bf0fd534d606c8d34955713845554ab18066)) (q (ReplayFast.packedGroup 6 0xc4c19e90ab0352029c41947b7894a194490c90e7191a03ac39e903702f205d402481a90f6e286a415c14109ba477c269436d90560db426a41ed810207b482989cb14222a4453b923918e62a0a508c1ed142229fc0408a711532414c2328aa52466416a508c08103da414c5089239144629b422c84a5139648e45214a6d939629ac1f686c30ea2469a511c9cb247229f42528d611495284653c89cb2472280e6398a84868f3c4c8b782cb059a208a0f6c08103da482c1a386511892288c34290a923e62be2340c2bf21090d1e3288c4924161b0c3a88c7118be2fac1f691c683db02040f68a09068e1a042528a030d0e47c4894865b15d5280e504865115ee288415f8c8d0e7a480244ac69f097d1a0650486511676284434290a923e62b7a1a3cf7917ee19446398c1883db02041a381ed14d90b9633e875f071507b617284a508ca1a2432883bd0616280c361868523e24644397875121521fc41bd847901d603b407881ed112a04a42268681057a286e338911d059d27660f4848c912b129423290490cde19c482191e92349224e295848c83db0dec252830b0a6a27640f68129089a410c88e867083db224c44a84a516d60d841c5875f0cfa07b48214a038d12437a340c30b21390b965698e450d1219445018c73242e286c328868918e61b0c3a884652092018c34290a90ffe1cfc0a782eb1a6a2bb415f9055059e4214172852903ee014c3404c738cb63252501c6511c8a1a245014ad39c8a43bc90a4a038d0a42a450191f315a52f1618591bd003e194434287f10cda42142c480eb21263c4a546c49b178929b64ff86890ca228645748a67857e1a14854920094c317dc5f846818d12416c3b990490316149c06b8680868f02046398a61068e29c422a8a66868f31cc0408a61068e272c91c905314da11546b08a4094db272c521cd61148529861a38a6d14c2291c54c8a7921422a32639c08118e544760f491e4a1bf17448ba865d21bd42861bf8cc58cba3312639d0a118e644749058c4d17d62edc83dc4a320f54476504911ca2eb45d42f285d713b5437e2328651057e19bc3f787350f161f941678e4d0a3e437a8bacad70bb2276288ec4a519ce47c457d84a523e2464456d837f159931ce8508e4518e533166628e4c98e731cc62f4681825e1c2434050a1980a27fc60b90a119ce47c457449ff93fe17942eb8a1493ff2ef42ec89fea13b11343be91bd0912007c849c6ab206d272e4e5922b139d41ee1bf9190a06f05d40bc80c9012140be23290489fb3007c016839a9ef31a243438c3c9e2711343be855299cf1a1c8e74c73974e30fc67384a723211866646873d059e187c30c8c729c8b39142eb85d9140539165ea85e5145138f630f82ce99cf2f5c1bf8ba6980714bc2969226973b0c2c22685e709ae154c1c8909d244d2e362e98e3c96771a243438bf894bb138c2f38087205d199e8bf820105960bf22dac2bf0cba0b82226c6430a5e46f21a3c34714ce48f454c4347868e3c4c2548a5c868f29842538a7881030c2c0408141068e15cc27185e709fa02bc1fd844708961134593839107260e5c31b86410c8a11bc01790950b7e07942c385b48ae702ac8d5444d87f6107a1a3c5e722ea34521a1c06900de1092169c4631b75020672282d3248a02040e1834300d602ac05680af16750d0e1cb83930722179c91192270052332491f911d063d0b4e27a8e45072611ec25c8397072247e427185e706161954347854d05a61ae454d922d1ef23fe41a183470a8e491c7ec82191f450b4e722839308f60e5c1c891f906164914040907b038611341a18547249218e432b82ff02ca0b4a2a3c06b245111ee5c68b9d2142490a169c08101d61944722839306f611ec16991db1892339c22e8b9285a713d427185e70cde1fbc3c5909305a6109223dc08101d639141bd8c5f0cde1fbc3c58c0508f61894447444d872e0e44185844d0a8e49049134547859a422c6018323064a0bdc59d444d8a9a151c1cb839305964834333857303ce1134601c98302591136271830b05f2070402e40818bce39141c883970616138c90f8081089a49148fc8c0306860bf432182cb0402154a601c4e30616300a226c1e5244d0d3e7ab8507206d020618584e3243e491427a8e45072e0e4c1c891f90a8e1534925834f068605d40bd92470272020467a92490c72199c2b58571089a2e94913524b9c8a0c2c271924518070e4c25c8c02a493489c01484712419491e2df9155a4460bf25d2c1e7046e02da5c6cb8d22aa2e92601c1c302ea34840934b8d97da300c2508b8ca48b1ae48fc524180d600948de523f89c6179c185877d02ca10925d2cba50932309a722d23f0bce3914876866709c6179c214924100d2021c9069226a4872fcc24e8b92a4830c2c320864508e2122409e877c9c8b00b4010852d1c8948fe2f384e310d610a252dc45908ba296a91ec49d151148e63448687151d291632e865b148948d632e8c86a467139c544522f888613f2916ca9309ce2a2a0e3c30b237a05d40bc801f038e02423ebc64b0fad48ae2f28a6ea4530bfc180806d2445489e1859223005e04f48de4f498a0614247a452259e8e141c809522385960b34017521f80d601a40bc4abb8cba196c55d50858ca2421290ec6871abd312634486871891486e273905a991b1fe464652198c3e) (ReplayFast.packedGroup 6 0x7e4502c8e91d91280e3448687188127fe82b85f693eb149433085f10ad3082c2b449c9840628fc4e48a5714a6295410581f3092e3d7a419c7510b9120ae56589fb228a29923c7c38323211c8e1f683851c9a1e243c781290e46460c84a42d3870a0b4a33ac467243511c629182bf08ce479a1cbca0522810d1e34791bd212a00a4016847103c507b687985448247135c0278200810302040918a808103048c54d81ed0282048c040882b23f21ad41cb85a70cea16b41a3482b83da0c2c0a084dd105615cc538882b01021374347830b1a1605042b984fd0152070c41945c98d0e464a165c6591da617220f6c1ed02462a9a0f6c1ed02462a4a0f6c1ed02462a6a0f6c2cb13ea0e4c52e85e703da0c2c2d6916f09ae01ac60149f582462a04091864f08ca29cc916905a8ccf110c20142cb859607b2226c6f10ed50b2e091844d0cce169c09182cb23f219d454d8a81068f0acc2fd8aa713a629a452c8aa309460aa42f88fdc8597199c2d3858902462a6c50482cb14a229ac537864f068d199e0918a9b02462a0433385e709c60d0c53b837b02462a4c4fa84a323ae46424fac12314d1223e85884c28ccf199c0918a728ccf048c1658a9a889b1ad48fc836d94b62a6a165c45514d1048e18582cb0246223c35a91f906da05042268555152d113631c89f486db199c1658123111e0db4501855519ce1ad48fc89ff0252282422649ff99ce194450589ff17f21ffc8588a609417312c504907b1769280e673866706da19442eb87ff0d2642c439e8a6707da40fc50f91f315e5199e1658123111e1ad48fc866717d1155625b82e70aa9199e35a91f90cce280633289f585ce0d02333cce714121944349873d1782199c32884652339223e040812306da1ad48fc85ad08b211745c4444d8ca21a4c39e830b089a2a5c15e9085059e03ac0f48553091a1aac81b879d809205e2333ca0123e62b421a3c6870d7a1f7422c834708ba27d21a3c2a90c2211742f88b82824702041858a0b0cce13740a0882b0ae60e5c52186450c72135403783470d3e223c24081230aa1199e6738a0b06da19443ce8a1b0cce2824349873d1406299e57d91f31449280e295865119ce282436187510d261cf435e87570616116456d8b5f141a0aa450181291521286e3ce8ce714160db43288a1b14121ffc3828a6d1506194450486c30ea21a4c39e86bd0eae0c2c2328a6717ca28dc5bc8b0d205e0aa4094844d1405299e32887ff0e0a2a9415f8a66954b1ffc38285bb14cf299c56d4a97889a46f43be801f005a0e6c2464a8388b22f4a50dc79d14160db42f38a5d072e01ac54183970ba601ac6738a7706f6286c22e8ba09437194435e87dd143611948c884a3159a41fc5d94a1b98222d8c50c8a1b172929de52e85e714ed2a462fb8bcb205e2fd23ceca0b15220db2333c0810cca14ac18585e709c629741cb855309ae0d0c09c8391244e199c0eb879d0afd2a468f185e714ba0e5c035906f15070e4c53bcc0309ad286e2c88a1a94e3290c322922f09a929b65e08bfd1822299e1f685c89487425468382fe941702042d6836d0b12169c50585d3148611744fe4a438d0e194435e87dd143611745ab4a1b8552184422e8e8c941702041b685ad20dd27ae3288a668fb7048c648436d8ca202041b686b523f2391462e8b050d0e1a4c39e82bf23620b3a2fcc7030fb50db618585f9089a194404089eb1c8a2dc45eb8c5d145a1a1c35e86930eae1cf4154836d160a280e15f872b067a0b440f481a901d6154c355817486db16b422b8ba6868f11341a3836c93d717e4328808118ba1a1c2e986bd0fba2dc45168397055216242d38611126b17c462c439789c6179c185916f072e0d0c5ce4847855627aa2fcc081025205047bc85f90d6a47e47228c5d108e04a432886c30ea224d2423c6510d861d4442345f982823de409486510bf23914361875118ba211c49acbd7205e30fa423cbf7177241242338bec8bf305047bc86510102301462e85d30d7a1a4c36187dd0e621d440a08a5d09c6179c094806b16e228b461f82a918062dac1f485f90be2171462c903d0b4e45a22fcc5df0bce18442c484250aa601c40f482588103020416585f914e2116454c45f98bf20c2c0f6814101020b2c82984dd105613947878a091502211c7878a81094a16f2447c30b0ae620cc3c9c0a909f917e604082cb152e1a1c53c90531412280a165c0810596317c22c8bea859707b43c9882b09ca0204165830b0282194450484dd0f6e12942fc86870b7a211e0d4884702e917e6252830b028213748e88b0f057e17e444747b788b22f02165c30b03da05040408a09180a19442268c5d0d0e1af434287ef21522c1449a82bf0cba47c45e2866d059e129c16582cd0b1207a45d3882309191e4e04087b714361e4c22c8b5c8f27020418581ed02821edc50d84dd08b2482c3288a0b17ce1e4c56c4a2b865e42aa511c68718e1286e3db8081241619440f6814109ba0c2c5158c5b16de0aa434386bd0d0a1d5c85491431605284622184008f271a1c15f82a90d7a42143ab879293970dfc84f47b7861607b40a0844d09ba020432a868f1056139435c86b11396282450883130f6e28243288a19182a48745b14a11861605042b9830100da42e485549cb861605043288e45126a2dc462e8a2d0d0e0aa435e90610eae))) (q (q (ReplayFast.packedGroup 6 0x922444c59d0b351c162cd8081182a2a042ce91ac8c331f74553459b8382020463581c1147a0704209864d14461a4c39e8439955239ac58844138bc6175451c423f8c9a178c0fc9147082618620fdcfaf0bc6148c32687ff0e0a172c21c86850ece166c2ca823f14b629ac0fd80bf0fd60e14441cc9f08bd08fe2ca823f207920fe252864d0c321af48c8853b21ad1f760fc8618848b178c32686bd0ffe448c3ee87050c22091441f46eb84ea1baa29bc64d057e1a0c12585370fda0b3c29d866a8fab0afc89a47d18cba32ea3dcd18f0d0919d632690dc849319ac8278ec8838309240e0808115fa2ffc12481c10102289c62885d90d0e193c34290a923e62a52178c64d05e109260e08c5d0492148c34381c10ce91dde8ea82ce8ceb193461f8a2d160a30a454d81f9057e119c2fbc6630f721caa2dfc7730d09021e0438e588b7b01bc05b434189ba050418583fd14c2488a124c4dd0282148c2ea86870c9a070432980810616092435a885914ca17b423086410c8a429492082ff212a0c9419182290b7e02dc1fd8d150896111c88f8935107e2c146148a9b0ee61f42124c14106162994322924105fe4254149824914550b663b38cfa849305041858a650c8a4254114924109ba09240e085d5037246ac0bb84d300e20fa45f187d50e6231dc5164249953607060e08081029e0bac124834119ce0ccc6188c4318d228cc55084e70bb219443ff90b10bee0b6460643418492070435a865301020c2c0a084dd14ca216423086410c8a27242f6924105fe1df484a91bd214a0c942df8ba507f634542258447223e31a45508b0918ca1a1c328907e849309240e0808106820c2c1758ce70c9a0ccc0a789c90ffe42c42de8c4b186e30542fb84e705b116f632686bb02e61ffc85886850d6a0ccc0a785230cea171c17381c306b60a7c3bb84651aca416c09482d9143e2f2c0fc84e314cd0b66342878d092e344c2de82d902fe030c460477797ea2ba42338773857e198c3b946758a46193435d86850e16171c2738a1f17ea46247d385890aaa2e7a2e3cc1f15f62ff415f866322090d0612481c10102299423086370c8219141858141212a16fc17f83250efa194c35a84dd10b2174432685ed214a35041fd8d150896111c88f8341147630dc5878c1518da07e415f8663092e11742909055176a12dc6a443418c9a1a1c32986b510b2174418586850f1a0b9c0e18379068205d424a858901d611e48d642498c9a07041858f0f15162a9c52685d504922a4c91684670ffe1a1482d90b10f1a29cc2fb84e3038628fc19dc12902e909265458663154e148c2ea888b11123c3c326830b0976050453284610c8a42548de8a810452074424b8dbb1f5e1ffc82a838506fa0e1c38282c9107e19fc21c877707e507de0fa89d28383070404081f70492310c5ef8c6918622a8423384e70ca2416a124c08103ee0e5c0e08ce7067619341248a0d147619d450f42498c9a1a4c39e85c704922a9c0fc872b161d092632687ff21620fb481f824917e9171e53981f90e562b6a19dc081038207dc1cb833b144907de04089c903ed13061f482a90c9a1a4c398825900e21aec385854308e30dec210433b8c9a339c54981f90d2633ac57d41f7867602040e08ce703ee04a46188c430bee1d4436183ef8ca22a8219dc64d03ee04a40e08ce70676287c4ff8a248677193467386850ffe42a4858833b152617dc545433b83f21cac57d85f715e507de04089c90102070419d840919ce2dd45508c69146624f46188c430ca2139c23387ff2162130c26083ef1612194435e87570d0a42a415486631cb61cac6af833d0b8e07dc18b846b14b50cee0408a6d0c9a0c2c27181c119ce0cec238831305fe0c0415e822914aa07e44414a558c9a339c4ee8a1f144a119c3318e5b0a4628ea238c30b09c6339c2388a6f0eae0ce40d4817501d62952537c64d0d79299e12c807102ed295652a81f90d02277252ac64d1be111c63268ce715862db45b4847116f50cee673830b154e29644e98a8b0552172435e872f0eae28fc0bc817500e206a452d91b5067528fe0758d13150120fe29185ca8b9f07d451f425783f2095c11fca671d9107060e0823e880b1a3c6c291bc838305041858a550c8a29bc185814114aa191426e81c105fe425411484610b9e020426983fb107e05d407584050ba629dc5388c0d0946125c5cc4a7789ba050426983e91f5d29c63438aa10ca2330c6064405880a2a9a2e7c5cf047f05041858a650c8a425411f8a6f8ae6290a11fc4dd028208fc2694a6589ba05041858ccf09aa15cc91745cf8102173c4e4c5d32391173e53280811466272452a830b0282191452181410616295432290950452490432884dd2356134c1f484050b9e1a1c31181f1110529b62ea91c894cb0c2c0a08a550c8a29945214a6b8d0e421a489c1f91226095c533c7310f8d29960a0830b14aa191484a82292482272432884dd2356134c1f48f5b080927264e480811541298607c808702f12726040830b09ba12dc74d864d1e1e050452a86370c821914236909505fe290c11485bf052602cc0dc860102ee41cc0388a811392274c52dc2a91dfd294e26e81410616490452181b92356294a52ac14106162c9c66783fb0ae613f2529c4d314a3106c0bb4a3f8e561b4c7644a1b8d121a1c5104a0b857e) (ReplayFast.packedGroup 6 0x69419742f185561f7a0ddc3231171047608e8495037602040fcc4e10d6e42b20ddc1f9023a272417881bb1476193434385231432274c4ee8a250cba1f520ddc49503750bc60fc811d139212540dd82f119ce2302178c2f1064a16542538a6914162b32178c669092a06ec17843258b3a150a178c08109c207141fb869f0a3604e41858dc909fe02d42218a2b20f2107c690816505d23eca169cb9b172212845f841f993920b4c17841bb8102138418581410376290c32281f883770204185857303761452169c081057b07141a342b79b9a0b3a12bcfc50c163ff20fdc0a7014a0cba0e3c4450b7904764e48257010207ec35b81cb023a1384185868f096247442ca866b0fde1e2c3a181c70c8a18c435885ed0826166c232847901d60ada0e3d1d10b2a071c6738c86856f1adc0e584e102ea04a467c884a838f050419281c683f704740fd8257057a272415b859b0a661a2416989ce856f18c404084e106161a3c15b85ed08721ac212bc25702390b4e32685e31ac20b4a2cdc705151d12c653e8a15208a2b920fdc1fb023a339c33a42d38fba292a12bc6870ce907ee1858081023a050484a822905a601c4258814f0a02272412b81fb0c9a18620fdc5950d0e07ec50f865b190d095e5bd859514b2095c4f944b1939230542ca8a8104ae28621a0c687182907061c288e8823b04740e083408873020435b864509c20c2c0a08ccf09aa13cc278851100de10040bb8a2b0042029c04844138616050452884d48683104c178ca230c9a1a14854843914790ade322808109c207e60a084d500de0d020e0c59b0382020418584e10d1e44042e881c9182a1c8c6738c4b08ca0ada0e0c0810c7227fc040830b09c21a3c88085d1057a12c42e481c1039217dc3b981f90d0e0af417841c989c220ca0e0ca93039228940fc81c103f21a1c8d78ac68ee7119429186870c9a4644342838313ee1dcc4eb45f788ca148c343864d0f1e297c8f38a408963020418584e10d1e44042e886390e4628645fe8a810d66150c2c485510962165c291868717162b1423385f68e4702042e4c30b09c21a3c88086450282135420d8dc48a872a045058ae885a70204270830b1b890ade3268dbb070620aa0e0c3830a8504760e0859b05a60474638830b189a1c8c5f5411d810207041cb859b056e1adc0e5830b09c2050408e42d383820e5c2cd82b7144619345f98c13177e148c0e3812902822fec11f90490f4e2b9c3b98a7e838f020435b81cb09c20c2c08ed1bd212a071c0bb801f1ae604741ad42b794460c2c60b82b705a608fc5118beb0e46222215bc30b028242541148a230c9a020427081c502ee01c451e8a5b16f9091639e90f6838307041224139861604e42b9424598e20adc12244c1911e1ffa15bc0810d6e072c20984e11872305c2318a5507ee2eda122cc711872305c2318a3d16fa288c209864d0102138415482b7189a172435e872f0ea21d5c23c80eb048a04a426284c103f22aa215bc08109c20c2c0a082ff212a08a4149893d09e606ec68a817707d201c476e8be2839328945b682a90d661384258906b144206640e484ff016a112c15b8fdd0be2311c2e3c665147d07060e080810987072c1a3c6b309c212d428e41c18b8e27240e08081182a0d1c3c78bb4838327240e085c6868f119425d86b309c20c2c8358a2109ca066452184ff0252057c22184c3084220843d341c193b61194344808114aa0d1c33284e1038227f4419c1c51441070632681c117662de451082a908e306a48f7434793b6119425d8653010213841858347025204e4238846514aa20cc4fe44718d661384258906b1442154427f815f0b12110c23888509067119452a86b30c9a294c83584e5106529561c1859710a1294e23286890c9a2d5c2e48751098a13040fc8a68947f1acc2588a398b5615424edc68913b6199450c81c11821276e25d80810ca61384185834702521a243268a1916c62fd42e484670ea213140f984c08b8f171c19289db1895288635984b10a39276e4ed8a2493ff1acc25a8d0093b719342cc918915250c96185814105fe0c8c192893c8b8f020418584e10d1e440452989c91896148c040868f061613848808a5319ce193454985c70d0924f618592410102050485380b707f613c468a45f78c9a17da474c383170d047608e851c9113304c8cc8be6906720cc26142d3983a0b4c5e8459b86160204270868f0bda4402122c30b05fe2bc40ba423f88ca46a20e0c58b0be20912040c889047e02042cd81c118a6452c5ff4889847e02042cd8c510d0e289c2ec81c118a62a548288c208b3708fc0e080810b36319c444849f1859222604081c1047e166c6338a2f160e2a740f889208b37020411f859b11121a1c4e491ba9113452c87f470595ee411451045338c9a323439e82cf03f2286c3824531a39a1502124c5310a6508fe124823f18b914de32e8536847f0924444859b0baa1a1c3268c05145a1a148548767047d22261248a9a8e0b47c44ed454391d2150a2fbc1f9057e17da124c59b01021c14536824919ce222451d88c1961e4714553488999ce12943258523111216748c49235149922265128465118109260408a6d0b361c14252864b0492186630c8a3a84932994230808114da166c25286870a46222412488c18c96274c3e889dc8493192c8c481f3148a)) (q (ReplayFast.packedGroup 6 0x2bc05680ab0146189c4a3858911c225021acc06f00d618dc1ac84d909a9251e3328941928e162c4a048e1815e02b44704ceb82a606ba116c055017e08b2664d0c9075532463b886ec990f01b40358c86991b01b403583090601321e18383009277166449d4bf3815e02b43004bed8bce33225f1c5e709ad173e2ea85ce950b167464341438612050c11a9154828700bc0a192288b1f192c2c787de92570974897490d8c621aa4352806d00d224ac136805e80330064329890d150a29d2486cc91121a11d432a865317c630bc0fa86550ca6338c6174be3803212945f1490d8caa194c4868bf2953f132c83b4a5fa40a15fa4c7c1f5181524365f78bed0a61006600c81c5121a073452f8c910ca60ba44c78c8d15b92a2632e8dab0e55263e00c81c5121a297c6488475094e03bc54f898e94bf00640e68c910ca60ba453a8a8908ea129c52f8a9f9b5a0f8c6de4a859e522a1254aca9f03e627424e6ca9503e627323f3c04f0fce0e7a513c1f503e2289a66dc1f519c5188e31182ce991b197433687ef0e6a2fb4395401999221254353869d003211d46758cdb1b7a0444676851d1482060428490e90e3632343f04cdb9922006423a8ceb092a1a9c34e8cfb07c636b428e81110a12336c5208181150a340687480ef0e361f8267dc6550ca616da675c4950d4e1a743298d331a460f8c28e847a803300645f6c65517de07d453a401999d632445f6801899f31954020820503b2080c35486a510d60bbc1364cc78ed21e625f6c50917d9006632a86531a3a34cc688811104060104663820500a203540e881d91a2e019467c8d2508f60f8c6918039153a0d7c00c4cf98d521a941ee8c7910d609b2675c4950d4e1a7428e4bff8caa2ffc0fa8a7899c7176c2a287c70e7a38f484445318bb614c2662c6db1a0532ee3b4875e921302fc54b840d121132560c6882a97c71954329864917da309c61084750bb62f8c612490d8ca62432535c5d514d52436544865317e603bc4d447a580861e9227bc0eb0d4e1aa4329921f09ee2432648c6550ca616842cc8c2e950700e45414c8d950a03bc5f64661890e12146ef45698cc215a233ad1610ce91c0e381873299170c548208337045244da310c6211fc50c0e11a8302990f07d42984c738d121a12633c5e90aa5318e35586ad02ed316e0168025003e0c2c8aa4c4989b213840a349db807a276a3eec7dd06d6005a60ec4a51989306632e8dc09827112c8964c038bce12fa5fdc15702a238c25fbcfdf0ac23e0a376c18301861bb25f3c29504810b86330820b05c1086e10d8f751f8e08647c7421b97ce087c10d8f7e97cf3d9c10e8f5c97c716545354bd197a23e7c811856520692f465e88f990aba3e825e8c5610abe40925e0cbc11c312ee65dc8e0c978b387474981531d412f0674e81531d212ee674481531d292e6e2d08b9a974b07c40f98a9e973b01048fb4b9b8b32164c63148078176055c6818807036d189e31380b6970f03640814b6f81b204c25afc30f02ed2d760f18238964f110c44041df83be15bc1084af985061d72179c365086a0eaa162c2c505e504060c0922102012bde37486e095e30104102820115db17a426b4aeb8d6614723f0c0c30fc12b9e7a49224936725b410589b295bf14ac2d385528523077c148820e95a711041b783ba95a30a3c8f09066915f0f14457491786d628420ddc30709a21354221836b037648a2298c9170c2a14c248bc9170cd91f4632887d0958f190426884d506ee28423d7c44307fd13ae275813121fa1eba562c5650abe3fca00cc77100312ac62058e60955b0eec0168212954b063c242882a913b10ec44e4a9d885e121c44e4a97886a0d941d44a9181ae05fc0984a8f81c63412541c35f078229f623a838894ef340c585814894df29bc3ab4a7183ea23b23edc4dd02820c2c3ed4a6f8e8a299a536c0ef10f5299e16082f294cb1a2c160868285c30b1418a82e094c3338c3f74a5b806638a2299c08b0a65173635b85cc94ab17ac82e4805834a201205ec0bd1c05294e3598d0c94a302ec55844b189ba12c2297c5e90a5d208634788208b771a1c2dd42bb80a60aea525c05121b5108e0288d448843108c3558420948306044154a3f808242da515c5d30bba2f9a510c07f2105282e034806f084d27fe035806f09a927de61b8c5d09ce312a4f0c6370c7203a22a3c30b015602b4197854693b7031c04849d7861e072c556452f8a5e07f42a949cf83ca09023b9c77316f9094e1158252927b1a2c3438b52925701ac0369094863b3eac18e8f6291d33ec47e282471cd920ce037883291830c5452644b1827e12c245cc6b122d605da447c4fd09a51fae01b87ea8247190c0ed8122911306743a0485182ee05ec035882101ba44ac026801710670dac017482b81aa040a149c293048108be2e2822e904300b4014868d0e82438c05987dda412005a3eac65120a51e3e247892a8ee72d5418a8b108a471374237813f0a46284426a452389ba148c2688401027e422a391c23f23462fea382c5e504b119d60f882208c3307c43154605814e02a4302413b827606e40ba45f782f605e40dc87408bdb046c0b845c98116093a2dec6511915166e0e285148ae713848804543896e1542299c4e313c1148e26e84ce896311bc2684439a36e19b2209c64b19290d1e2ee8de0864b) (q (ReplayFast.packedGroup 6 0x1d720cac7fb06de386c1b48e1706ba23242168931079a09f44a38e091c3a142422f87830ec6398470582ef12950276007827304f62fdc708400f801e0ef40528e13024a387426383cb1c2d003e007842d1c36163c70c809d1c3a04061ed8350813b15d4706800f0862387c0d28e150346381416d81991c12067c69e827d0a120834080400f82fa003c70a81a1033a06947028d3d1c3e24c470e848502061c0437f8d74801f09f413b800f032a38242ba8e0d00a605f41418acf0d96027470281a31c3e141c0da820d814a02c419983350572384204ec5751c1a014c13e800f02fa0a0c86c872105b608340098a4a801f09f42c78e190aea3834059806700c6027470d8e0706de066c0ce819f1c0a385470f800f090a0ecc1ed8e1c832b09f42ba8e0d02fa06540c981970f6a381213ec0c31a1509de2ad858f1c32251c7048bc507ba0f5c1ed8e211c2e387428486fd0b1e386456985751c1a014c0be80b11c3623241b0845f0f061dfc3b1875d156209f413b8e0b1c1e38440ec825b04752f162c78e1901660ee237ec0671a19163e2c78e050dfa044c5e24c7f877e21825e2c58f1c0a065470481a31c3e141c70e8515078a120c5cb46fd885e163c702819b1c0e018c0be85751c1a014c0ca8e090186068470a828321b243240d18e1f016602c41de86fd1c3a120c1d68d790ab6180c71147b59c2a381c69e828305b6018c52546fd877a0f941f08e210f6a385a2c7c93b1a16121c1e2842f0aea3834029817d18fe030c2848bc50e0243a43b886f90dfa0ea41d68d7908be12b400885dd21b209dc2c74bc58aea38340828bc51a29078e0f182409a2b0b6c70a4d0d95a6386a685c9471c112f160be81a1033a06947028d3d1c5e387a2bac575178915ee3808771075915d6058820f005a085468585750af638843038e229a17467c70c80b1041e007c052805d077a251c70482911c1e01940be8e23087a0a0470981251c3a121c061882e9a0f120c44e84ef0dce1dba66fc1a1021133660c68bc0999710b41b083f4996b0d941d54c8786c22ac2083c3350369003e0c6805105b6003c86c91130e42004c106400f801a003c0834c538c0e38822bac3dd0aea34a41da4bff803601bc05180231c36388402e83dd11fe38625fbc0cf016d2fce0c182790eb92f06032827f21b12e663078e2091ff2e640618055085a019c47f8e1103be2f0486c8183030a05fc70a8e1f1c0e01ac3058e231a6222da47fc8ff1306358c067893b0186015421680670a1222bc3bf87850eba1b2c13990c103692f0647f8bc0978b23847024bc183be0154033842d01861d743bf836521920eac2ad8931018610b470e88af1ac6182c1f184c70c0a388a2bbc5771a1d077e139827504ee09ec7078e0d03be388a5ccc3c512752d460c081091c09087e705821f1c212ce601683b2929f0ecc054805c9297183c7084947823e384a4a1d18100b925061eb84c691ff06040bf88ff1c0924ee70e8931824a384a494c4cb212d23fe6908e0691c3044470943d587aa225a46ccb7916a20c5458648d596122dd418a8b4c919310442058e1a9157351c6658d431156328a462c35f1a591b9632a86e4820b06042438104917f035452548ab890e0062454c04501f5228e00c883b8ca6228c41d8497093e29fa41dc8a30ca620ec5ff48a38caa194c4518bff093607d462948a38caa194c24b849f131d223e243848319d1223624280188cc3337c6ee8cb50cc20062433c49b173120ee24d8a98905f34dc2118817802a0ea23c3c4b50aa113ee27d832d016d051607381448ef72ba4598831516c518de59c8af3062a2da2097c0d90dba1b6436f90e901421b2c33d91c1025d189e06784c78086017220ac415098e2c9a2aac01f005a0e7a209c65b08250d26231849b08f1073e077908480bf365c5e240238b42017c05780270776008c31b805f069224c40e790ed08b223fa1a4c02312750cb605780ab00de01ac447402380be02bc01380230775073e05780270765045e034806d0d3e1a8c1374023815e009c02f83b30b1215543bd86650c6e02bc05680ab014601bc034802300d6162425b8551087e2fcc19684fd0d421a8c71984d30c4e15fc29581170bee073c2cc8348822f01a4011801b00d603ec08b81768ef72fcc02f85890ef602bc01386a3096e1e1a3bdc665015e02b4013806d004a01ac84a8643041e41ca31bc05f015e009c4a783b30b8e0eea2a1c5eb20bd0d662ef8d5e8257055471f405f8b12228c02f80ad0146006c02e82b90b12155440b405f8b1204ac02f421b99b22f02095c0ad0156028c00d805d065e15544a7405f8c6e086c2c4805f115222fc051806900da22ac18a882f10ce17a4133826d111a07a418f83110a8620ec3bd8359025624a2417c315129601b441748bf80d201b434f86a304da22ac433894b062a20be154882e91531624464806d00d60c0464686ad0d4622a202fc05f11b122a6051801b004a017425b820119e1086e02f821b11a9017e034806d190e017c2f4830d04d9086e45486550b120ccc10d88c5062a22fa10dc0ab015e028c05686271d1e01b40358305191a0ba43228639173a086a45fc333015602bc05180ad0c4e1624451894305d22fda451c0a3015602bc05686270c021602417c22b1f5918de31b893a869301a40358171114620bc1a488be8c6f) (ReplayFast.packedGroup 6 0x433c6d34abb96ce3f4a111ce5b022a0f841eb81d703d208248a9820f218a3a9c0868273053204640968d2904463c1c3058ee284473fcc55d8b670446121c7fd4b6780223f6a55dc0112029088e19a8b671576088a72dc11502323d0a72cc041040923864708016883b107458c4047808e08124a5c68b16a90c164a583049ca311142004b1597522c544bc4e4580da3c423cfc0630f3d32f62428b8685ef067417b814492fb32f44be4e359c6a19aa71fc30705f938de0c2818f1da138ce281834e843f087c02e41f783e607da718c0f702e12b168018ac51f1d38be545849b150138a60b8817b09ba2222711d091170d38864979213152d387e8b082269c3b120c2428ef09c37067c2218c7d0056482270cc5db1c290ade0fa8599056d220622288809c2f17743ff433982520ce270ac5990a81384e71b8e80923f0c5448f82e094d719345354d7b8c9635ea708c0cd063d383e2d48d0894df3dcc7e282191f150ce653783389c1b0ba4093432b8d5e1a8c195426786120c348b882669c17174c5534df59bea1c6a598ca4f12fa03bc5984e0992ea03bc5744df5a1d22e1a65ecdf5131123064608a4e84cf32f41334e0785562df2702c0bb00f5380e7768ed50a763b9a162c315058937d618a89749b9b183c3038f3c9b933efc3058fe6940b0b040fa8a049b8b174c5de4dab850609fc7be4ceb981a45244df40e581ca337a665c65d15e517660bf8cea8023030c00842538bb2094a291c0290a4528861878a2090a31a3c428411d8a6a0472497c435125d31fe2058cca832b137c0ca4ba9885e31fa4a1c0cf12851c860378720952311148ec489d890622722a3c1511521009e013854682bb05745d44d8583364352125c64f049528162ea8a04907f1a2441f4d798c9e44c2291c01d0a45214634d88509227178c4894c778bc631da2a3c01b0a8d35d626f83f68277137409d434d869a20aa43ec0c916311c1e43e87071c4935c60648e5099d702ec6754b87830e2e1a6b2c4df0a3a1a7c20f4d6389be179c1c9841e9ac30a5c10a4621870a12943104d5fa13619c2656c46319592e6629085c90b1643cc5cc4d53810235362f588769a930aac8f74d458c961af26a1c665216a22941d08d089a7b16ac40a4d358a5622948fd857c9a6712d45754d319aa619b219dc0eb067532862f58ca09a5b177c34249078caa241a694c5ab23e9349663785f118e1109e26d85e707fa0e442134d2396c603bc4c44d1780ea412c12c4d15809a0e7a686c291042a0a5c17e49f58b2627d2685c1f522ee3a622a5c54b0b61330e3278cc29a0f197464cc64b22b115060fa854095ef00dc1c48af700f1150632886bb0d261c2c39e86230a81231602a88c48f83127c6f445c9892e1722198c29b034a1f0464c81a50536112c27f8141066133260c081ae993305dc5af8c988f83137427087c0856f0b0415b4cc78726300a1b9c3730765314e014802d1fb22fb41cf48598852136c2038420813f1adc42c409b89561e643b087690e360ea404f809b035d2ffe21d850509060ea466384aa96af0c545ab49598fc225643e44bc5886e3532022c177008a05d2025c04b008e05e25e0c5e10bae31a25d8c0dd028d2ea606e8193028d167e022808e84fb167c13e41958c5218cc0ca48c5918a10f436642238b4237048b6822297330e1472e4b978d4210a25a8c31102e925de2ed8a84929737d417e494780de110c6b8493b8d3e1ab41a948ff8d5e0d52470cc13040d094612882cf847a0b3a464c5e9091120be24d85c88f6b03dc46f45c988c60e1423b458f834a13f22bac5eb0b9113be20b91d28757030c4bb427d97622ea213bc4171b0d087e053820e841b141c27741df877a0d420cac5eb10ad0276148915304dd003e0ca855b04ee02740078e10813b02745cc4195813a388410f820d1c32027471081df1c1a1584007821d1c21003e1068e19032a388c04e8e210046251c704800f051e1c8415c80b71c360ccc13e842f078e112c1b28e1f07560614283876f0d9606d213bc09d1c42087e067894a841b027471081951c46163c4a541df813a388476d8ea7043d0656629809d84ee388c04e8e1907ba083444b409d813a38440ef88e11c0a251c704827d127600462178181078a121c0ca8011105d09de04e8574832b0f145a8409d928e38245ff81951c4602747094195928e3824007858f0e42386447f8e1a813b251c7048bff013a260c70b89471c120f7470c88c911fe387c3da8e1a813b260c70b88e11c0a049470e809d090e121470c81951c3d027670e83cb128e3824284843304fa23847028181172e14540ca8e1911fe0d7c13b8e1b08860272390c4450e412d460c0848704ed09ae21783bf04d50f561b483d4953f110c54f478f88761e3a558c33319ed292e05483b2926312ec203489f8482227c11d48db887a15941d548c98a0e061470c842f0c0e38841f28d071c391ed670b8e1906be10bc02a806f077a09f400784430f6a388c4a38e09019e2fdc9029211051a38347078e150aca060c6648bc08f6b003c2218721851e2fda37ec56d15a5163e224800f051e2fdc00d802318f238822bac60b1c2108be140822e84ef108c1d441958ff60654710820d804231e470881df128e3824060836f1c36019c1b48e170056003c21088c9085a24c470e85090796117c46d877f16a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12cc7068d2102ea1a8c28e45b58b4216d48f989a6988307d439546d18ba631022dac65d0e561b4410c85b49a87399c0688e9299fb174c669c6871e15333e137911704e1323665b88330ae9310634387d680e7168461e8c4100e62f3a42ec0b110b929963288a648f2b1e546674073894a01ca5f9c4e31b752fb60128bf2841b10c410648af818622ba5f1c52d17d927fe0ce8e8c8a4700ac29148518d322142296c52d17c517de2fb90f48f0f05fc67e818112ae334a2fbc01d02961a6c34c868f0d1a00f401f85f6837727fc0dd41898d661e1a097c189025d13ae0c584ea98a7169c6a14bf3803e314a583c0c117e50eae0c283aa841b061410648af885e22ba39bc68b0e6d050e646814293cb176c2e98b06934f0c544f2499d934e12944ce404d811201342144ce18a9e3262589c1cb09c2275c06e8b5e8a170dec589408589ba230c67081a9010a142c2728cce9dff1a7c35182689aeb069491b4bfb8966159e35b85668a6f126c231853697eb1adc0e68d74950f12948994a7b950e0d2453d4bb997ea12948c5412b97722fec0958f089d17452c8bc4aff88ca3a2a571caff094a2b8a77ecb05094a2ba277ac687161d185e77a86169def174c2ef89fa9deb187423b4bef8942129c5f74ef18d161a1c4f24ee78622241a5f1c39117c537162ee8dc4940f177c2ee8a069dcb138435b90a29dc717a442b4a358ba6177c51a4be18ba617745f04edf8d0e31b26b1c3931ac6425c1f34b2b9a121aac34f88930a3a2cac28c4d358d561a7c28e4b2b9e1a34d2546c4a515192ca6594849f165522961eb816111492fd6602849f17e9269e4d3899e8247190c09185529dbb139c62c4e119c22049a6bfd10b1699313e26c86b09857085c6bf8268980f30ac6278d13180d2d263458b488f2702943c94ed5899e1a9c323404784d2011c1364e29803a02147144ed3834a02da68bc44b051e02da2f2c5e51a2d3b462ee8c729d931a1c6344b498d0e2d225c7c0eb10f62a9a433c867171d3afe26f851c9d6b0c4474dc08b09c605da5abc97714d10bd635b82f49627138c74d44c5898a2ae42628b57162513165908315159905660ac84c49d5f14846854ea18e822d7a429c72b10f607a407588df10a6399a749c3111d253a7632d8c989cbb06ac47744718d0a42a4395887b03d203ac73388df053e11c26ddcca102392176059885c866f0cdc114829f104d185e6dd8617237118562f5911880e70e1431086150c2e01cc72e4e9b8622022c299817907d2477274ac5db17263852749c5eb011609ba5d5c4a50fad2e4e3438bb483832e4c0e08baa99c30c2c6704d6f8b26082c6b74ccf9e2e333c11a822c9d1f1a2482c4e8d85f2438258ac48f16290346068902c836f3fc47c585651ff906c635b830f220d02660db8099036114fe1c1852120ea43cc29f4e8988c6092a735c0d91cd539fe21783a887ff12ec1ff4e6b897604c23dfd0191f2e158480746238f7e1cd43118e988447088c77a4e678622022c2f582709cc30c442f485728c4317843104e5b8cca0de26e6c48f1e0937261118ef28f3b01343ce4b5d8c8e0bec5ae4b1d88ba116458e4c099ece19e47b5489587262f8a308cd7905a2187c31290ca8bf327d42fc8610891b16b444a85ad0aa218d42464a27807e01724ddc9bb227230224e6ca27139933664f1912f09be0532665c06b207532d69168a9a993f39bc0ab8f42929f1a74354835a841f253c00f820e9923166473f4b678a123d62107c20f016a0eca578c00b002d292e1b483d714952aee80f83bf205105860eb804102c2087a237c3bf08dd27862088037077e0d7c1358cbb07150c1618287408f1f01940318f1c8af715ec081443d887a0eb2372c30905f91b362cc8bdc8a9f196c665407b885a103422f8c9f00f511be1af846e8a93018c3c742238446123c24290088447402c243901282c33a9c111816088df015421e90d084473a9c020822287431a34323822d88de08b216bc1c509c22d42116c46d005d05860b081d7008208142958af08447075c86941619d4e075c72c83d707420f840eb83e3041e0a6413980b5016243148a982910ab6088c01183bd00821b944118b6702c2181c64890171e0a3eec81590331fba06340288065196a0314366416187ae2d9c64883e30a9215f485a83930a9e0e3c3ee83e10ab62aec0b089e30c0e183c7eb8fcd045a399a0b1cfc3090e3b7a0b0c0f70a46278427f859b1b9a05840b181c305ad08b67ea8ee500ce0d940c6822c95770f5c55d4c91885e10cc21690249577183c3038ee500223f521d0c3e304460f840eb810f218a04441d09153041e04b414c8abb1b9a372419a86071f912aee2d08b7c8743155c75342238742454c66c83bd07ae088c55d8c911f8e182c8014c919d4e156c0eb820f04e643142178055023e04447688f011dee019c6488cb499b3075c020820f016a08145b3c36b0726100255dcefd02223fca111c22307c20f5c1de8abb0522454c8628ea716ce3d5408f8ff296cf156c028842f19b2396c24383ad219239847578eb516ce3afa730cc951e96047c7f24e5b9eae047c7fd4cd9885e1c04874877119b2121c1d64cd980a23f6c7dc901516cf031466c4abb87c20f5c0eb829122a6083c862827305322aec5b3860b20712d9e061818100a214240088fb7201a40c403283350866) (ReplayFast.packedGroup 6 0xc8c196cdc516763782191c37b022e168432e866b0fde1e2c4828e4d17860dec2d0865d0cd61fbc3c584770c3a0d1a132c65d068d08b631d88c9037725ec633411783620b2c32e85a10cd2192c33687f104ca01cc08b893d0d0a174c2ee8be882871774592411789ba17a451083110826045c0a081430b0a3f643ce822d0375099616584dd0d1a17a432a885700e506c65a4865d0fa606c47788a091e1506c6165808100e606c424a81f883631954165807301021a3c77281b114122d242d08b45143647c20d8c08103961384187814118c6011413281b10fb607e20a1c4dd0a460cb40a08ac711920e541c788230f2a050c9118235034a0c8c734482f841630421f6c0ef109a3d9433542cb8b4220bc1be896d1dea0b2c64c865b15b90b2e77a837d059616841f68951948a32621f6c0ef1af50b2e77a837d0b42192c4b9896112d20b2c4a88685193207c48c742cb80e6195418685e9165e25ac1f68967059625c24b3c5e91c1e115c4b3496d905e0df42d0896d15ca1a1c162437d8ba60df24b6c96d105e16844cc8a471e1e2eaa4ccc0ef227a35ec3438b0092db20bc4b4845912d920be2d0864b0cba19b43f8882f1b8a0d04342482f8b42197433687ef0e6a2d2453689991692168432e866d0fde1cd4536807313361adc3f882bf0caa192c9008cd312b60c342f4882f18e626ba4cdc5a10cba266c6e283411931266e2d0865d0cda1fbc39a8b4914da266c4ccc5d30bba26624cdcb490b42197433687ef0e6a29b44cd8b490b42197433687ef0e6a29b43f8864b237e11644da4b49954e174c2d0865d1e1e3262368c6d1154d224e2d48892968b197485d91f2968703bc4ba4b37894e0d046838ae8898b18dc26283a711b12cd67b78f8304323efa2e5c4c7019a049a2b4c8531b8a172c5728569181d2cce54389dc965f1adc4174b2d8ba6480a594c4a71c990d360c7834c899b13342ba4b15823e14724f8c2ab13e1280e2ef8a0295c72d145978497166d2aee2cc8c0a951b11943f246598fae196464c49f1854e27c240ac599169507ce0f98814950f30648bd89f494f343e460549a9936e268c24b89a894070a9c69849f78ba63cda16cc2d90d09269e00f808c83830e040e04939986e126c60a49199652126c2528b328cb3196432e8ae291f7320c197c2fd065e23de17e819d212923a624c89a286570cac1dc47d18fa217c44fb48c38abe15747c948bb8d1a22ea433cb4716e20c5458243a1804200b403783a10805214e83e8c148fa31f4462c483f907e0f441e583c5203920fe55d83cd078e406a1c0c38118160dfc1c18bdc87030e041c18bbe8b8b40447da85c5202d20be3468c4e902b193489047f99a4a40023fbd17318851fb60c78f208fbb17c463247d1988e139c61a470598be31342738c388ae31a643468697002e1f742b8407580ea1c123ddc02b073d1d4e35a8e5a8d231a442af85611fe91a467c3855d1f2118867f684111cdd185e01083b68ae310a420143738ae20dca2dac8e91dd23fe47368ff1162a3faa2bcc29b224d14e62d388148a6f04546f6450b86b60d5491b828d0af1104e34684dd120d0e1e09f802e86fb177456b42e18bbe3262039c2e100e62c3a1a4c5d3094e1f5a170c5a10d0e174c67042d7854e094a169c54f0cd90b1677e87d680e733f455385a1151207c467e8aa7057e168432e80731bca0b144ad80ef14290b1667e8aa700e60b1432e85a105a619b43f787ed0e6a1cfc2da865d0b420afc6f280eb038a230c67391d71a0d0b4e4f782c78cba1f4a162c2c519fa01cc553865d0b4219b43f787350fda1cfc2da91f313dd0b1667e8073154e19742d0866d0fde1cd404091f31452256c89e8a1480e701cc67e865d0b422a9c15f8de522ba2712042c86b04e101ce67e865d0b421f4433687ef0ff21cd43aa807310a62a9a039ccfd17d217740398cfd0fa219742d0866d0fde1cd45c782d70cba168433687ef0e8a04a41628cfd0e6a2e3c3c587f10cd2192c4d382d318e6021430b8d0706fe2e4a042cb2d02822fe2039ccfd0fa219742d0866d0fde1cd45c787f70ea6219c03982c717aa23ec54680850d121a2c3108bce858f177416340858bd219742d0866d0fde1cd45c787f90eaa1fdc3a9878b0e8a0c442528aa7151207a464587bb05c22cd460d891901090b86231850b12090b1e43380730bd219743e885a10cda1fb439f87ef0f1633f41638c251396126c4828ba306f620445538c57151247c417081e91ef22d0c24484dd02822b1a163c5e90cba168433687ef0f1633f433484a5154e2a248f8861703d20dec1bf84bf17260ba41f28db480e7219c32e85a10cda1fbc3c5814f19fa192c20988f917b62f2454688f708c624141c3837d00e61a4429c853706920b1c3f240738cba168433687ef0f162f5468980eb154e2f5447d8bdb0cba168433687f70ea647c441f868b00e618860428b248827219c32e85a10cda1fdc3a987ef0f1633f441784a50c4224e46168d1301d6280c74b8412905f30944178c5094072d240428a0290cf33f4600845917791f4667e8b7a8f7712942328c1d0a171f441bd851f09110b267408e4d01d6142a163c2c9058e1eea1a4c78b0cba192c23183490fca0b24079449f90d6260c1384319950e29d424f8a7885c72fbc43340ff863203fc1714dbb8ba61af24d3c4e1038a)) (q (ReplayFast.packedGroup 6 0x3a634c85e9083e17bc04180870d9e282c0a5863f0c7a0a7405b83f91332043c08a80e880171a6c04386cf0bd203dc041800b06ae04f409fc68f10d643b42d680730bf61dcc6e8413d8d9e465c34686990a9a107c84b814b07d6182c2f78d951a36364c1a28d8f02c201541af83bf0dda35543b888da80171a3434c854d083e425c367814b07d604f4103800b050a04fc6ca8d1b0f0e364c6aa8565018611ba09fc60b040d04f614d81c681ef17a434c854d0d1a02cc07b802b080e107a07bc5e90d32153450580870d361a344cc80f70d9e04f409f8357034a291c28c90ed106e1f443058d9e827f1b3c09e835d02961a3409f81970a9a102429a886b021a05841de90ed0b5a01cc0ea41978296065c3478329034d065e34684f4827f02943bc8ebe827b04f40df868d023e01cc52390ed0b5a1fe209ec1970d362bd207bc54d0d3217a421440878caa0c4404580f711be3a6c06e80871a9a150c19188a5111202cc2b8408781ee237c1888e9b01ba021c74981ff0279021e09f869501ee237c1888e9b01ba01ac0458655010e26641c884270a6621cc17d90f11a71021e07b88df06223a6c06e806b010e399c0f18a5d196623241c8802f046a06e20f1ce6705120c4407b8e9b027e1a5432a8141099a078a09fc0f711be0c4474d80dd00d618d409f8e6717c6260c46441b9a2be1d0209fc13f01ee237c1888e9b01ba01ac04589990722109c29981b921e21d020dcc0f711be0c4474d80dd140604fe31a8a5501ee237c1888e9b01ba3a4c09ec1fd191903de043808b09c60c442f481b914ba32dc1278343072203dc0bc8d4303fa266409e813f070e444405a8cef104d03de2f48cb70722138c1a180f7010e26646a143878fb6109c1c34087810e1e842a68cb68aeb1a3c8788c7c810f1e842ba83110bd2070c46f8e9b01ba021c65984890f6b0e4c24f47a18f4215d603785748f43070c3da433b846a047219cc6510d16177470b87a10d26443c0d4833a866f0ce4075914d0e661cd48878757066e1fca19cc4e301160c4446f817903520ce2308c64f0c210cee39e833a868f177c8f981f10e7205cc1a34a958caa122434b8646951b174c2ee8b848447088c6e44a879ad23fdc03d8e6e8f5f132c3d743ef8c9a0fba542c8050661299e38c90fd01b204c425d84f493a3054c737485790ae2742532c2031a9e28c65328ba5146129960fa8a94948f0084510c68f10d6017405490c70ae11ee632587b91bc1286e0d28d40942b19949034a03846a297464649ed8d26463464c44818cca12024d7c52b0b4e19948ff90c3016a0a641d990b48ceb164c153820b0cea47ca178c59305e1094e15382528c331684501425383e208f6129823d0c3126a6241848f1e05267615582a713d9266e066897a933307fc0fe802e92ef26744d449719f36121476c496d80aa019c21a90d890231a7c5cb45e18bc220424b5c6a30d3e0acc8af921104dd25a62d38c668fef1c142ca87f718610b662ed82d892cf17746bc496186a242fc20f495d8ca237c2381c9f50e0621ea12dc25b040515b62b68d6c902f1b143b4848f0876205c71d42239c3a088a4adc0b523c11eee00e87ba92a31a846d847f98bf613d438287f891733e1c21d8f8c8903169c24047b58a5a1ed447f478f862217ac04584e31171075627a85fb1a4a1c143c790211d8e3c9c7de8fa90072035c02981d505c923fe297802f03fe2f8a462c86b0841185634684db0c2922ee2e98c68914b138c2f388b885bb138c16e485d937e2a840778c0c906720cc2124857942e03bc4ae4087861e070c043484d95323ca453f48238d4223fa3dec64d0f791fd62528a808fe308d462d47ed80860e7a3f2c13d21291f6e88d874081f303e43f68eca81f3061c0c58eea810f03e4043433ba29a0cec53345e3833e21720f9c5e303e51f4e72b85651cf5175680685651f2916562ca87d30fb6175454247db8fa6175434389508fa725dc55347cf92b60fb450a47b18eb61ec23d9c64d0f651e561c2847c89831a242604657a27e2d721e1c3c3118917861f188a48b530c44714459d8d1a3b5229fc5970a7d0ade2ed82b68b0b1394719453183ea14c22b4c2a70bc9104e2098977022e148e5ef8bc11d9243ec6f04413822e2a842ce8a7315020e142f08e2f1abd0e562db8dbc871f03bc6ed42c795422c241638a32868f0a9c12c432d861e22ea191c31108250b16162849b1b8901ee05f807a85971a1c61b42c58ba617745e4426588c62992116cd2314b106ee22b8be48363072c2708b131d41045e08b837d0362168477a82c483630b2c039865509c206c42f48857144208b20d8ca09022e0b2c03981cb1dea16840d88c990cae46dc2d48b2a83631f5c59b8acc8287174c0a1411796920afc32e82cb0caa06c42f4811700e628841328dc10fde08b477281bb1192147c295832d0cba192c2528f79151a0d1a0ddc1170cba0cb408b82cb00e606c42f48655169228841168ee504ca0afc33484a50376383c23d41bb80e63de432e8dc10fde17a4510864b068e11943f2851f037509960d88323119214ac28f85a10cba19ac3fa871d0fde1f3c08b85e905960c4467382651b8a15a44298229226e34c2132c5a10cba19ac3f7864b16920afc0d883231192147c3f2852b022e11941328bcf150e2f321a3cc3d150e30ea191c1170cba) (ReplayFast.packedGroup 6 0x141c21881e3017200cc0ab81351f0a071c441807880fb12ec07380e51e3201f4729815304bd01f603e84bb01ca3c64073814f01923cc40a88ea901be22a2072c28900fa039c0a782f71f0600047c6819101720334798850701ca041a073c0e704bd04d620888830fd5039e0008f8d030a141c05c81af01cb00047c681850a0e10c438b87ad09d9001602a8f86800300140668f3100fa031c729800102a6055c78c8ea901ce01ee01f80fa800300047c280c71ca6001403e80cd1e6208e43f586d9014201ec07282f70e523b5c7358f1880f7033c00280cd03c6016c03d4005829e00047c2807d019a3cc411c80b9019e031c7bf8e530fd61b7c365860b1f222a149188f82800301f40668f310472078c05c80cf018e010c7bf8e5300c200047c58f0d07c23e1c02a842f000a04d408d8ea902e200cc0d980770db208c43ae8f8304f60cc47c84135819a3cc402180c71ca600047c5800507c2033c03e81e301720294053807b01ca0bdc76b8f190f5206fa03dcf7f1e623e0c096897e800b053c0a981571e323e747544001818e394c0678f7f00fa0334798823903c602e4052850903b6053c0a981351e323e240d98145085a01ec17582fb000200143758f7c83b7031c729807d019a3cc411c87e10e3e1be40ed822906d20dac7c38f89081a22ba0edc0cd1e6201f411c87e10e321b6c28480c71ca6033c7bf80b9135a01e40ed840d06d63e2211cc18303023e0c0728ed68453031c729807d0c7219140518d591aba00d40198f5d1d52037c51f413582ae04d20edc07d014e028c121824d048e3d747be81db009e488c11c41b380fa190c31c8645014e356412182470cae3df20d3c42d1f1104d60d38ea881973e2425d842d0f62343a03ec07d1f0e033c7bf860b0c1e3e447c783dd0ad901f60638e5300c2033479880cf1efe032c7c5807d017204d47c28229081210347c4836b164e1ebc25d8f1902a605fc0d9854702623aa406c824e836710bc02a85090e1202845678717054606ca114c42f019a3cc40638e5301963e2c03e81e3115e1e0c3c090c90eea1b6c6818ea90452001c1d4826f890e093e0868ed68453031c72980cd1e62340c75480b9014a01e4114814f02a612ec0cbcbb11e3104d60668f31018e394c20888af0f0643243b18a9d15063b5c0868ea8819701f40658f87018e394c09a8f850822065a09ac3e1019e3dfc0658f870c163e4430781351f1d065e0668f31085e078c05c87930a02117c3c086db032d08a605c80a51a0601e4497822884630c4c19a8b07025a232a0ffc60f1efd032e144807d1aba356405481ff07b20dcc401407d819601f20ffc60f1f1d032e7c6850704bd01f67c680cb1f0e031c729825f00c2015421881e3017202a403e83ab0efe117c204840d082208c47c4407d83fe10c40f180cf1efe09e413a8f831efa09bc3c1878121921dd436d807d1f120d942068a97178a0fcc2478f1909763b5c17c8d8480fb02e40538343017a3d740ec8c8317ce090c17c824f00f90d0e2048411068509be0f180b90152356422f860f081210347c7826f1f110d0e7c2836b1ca10b763058f90853b39447c8426f90d239441d7856b074108c69078f8481973e3411880cb1f1209bc144424f82a63c62065c43101961e043ba86db049e0a260678f7e849f09e413a8f831efa031c729824f14963e12127cd0f0fd612ec25e814f13fe3c62065c1e30172117c206840b1ca63e140658f7f04f6093a118c231050b031c729426f8c16183c7c886fd1f1d08c6118825f819a3cc2127c60f1f220f547c7423180c23e3421881e3014e08c41d58001019e3dfc1278f8900f6090c12682471eba320c7be424f80b60d42118c1e301721dfc22f8411081a3e147c483d706a1078e05483bd03c63e2c1e583c51f0a1c9c7c342299d52069c7c441e38152078c1188f8f079a08a2118c1e3077a15b40ffc1ff1f2108a65918f84840f055c4698a4083ff033c0fec60b1efd078e1de80b91f0e033c06380cd00aa10bc1df83c71efe394c7988f851f1e01840df86db026a3e4413d917d0302075209ac0cf1efe015421780cd1e62031c7298061037e1b645838f83026a304c7c641d582263b5a09ac0cd1e62061409a41c781521024206920f1f1106fe0218197081210346798f88832f340c08d8ea8826b010c0638e5300c2033479880cf1efe10bc02a80b9026a3e241b5811b02263aa476b815701aa065c36e86d90dbe43a458386cb1c763e0c0d68ab11f19065e0cb8a5b0a9a3d7209ac42f00aa031c729840d00c2033479880cf1efe02e40dc8f5d006a02f412686d90dbe04d458386cb1f06304c7c68507036b0a8c0da41b98a9a1f9a0d3c14f02a63c6406e8e46832f0e7468a84091a063aa20bcccc1197e1ac209fc65505b904f60bc8229190903f618a833681ef080c1598f6c81d319942a8409389322442005c63b14aa17a400584d7072621ac34d805d0c4e029c041c6bf04d9002e34c85e90016020c2a6825f0851020e34d863f0c7618cc31e85e90f6a2a52005c63b14aa1a6c04385e9001609bc04989830461002e34c85e90a9a10a400580870d9e1a6c041886b023e43b441b8353027d020e00580f702c217bc34686990a9a17a420f90970106021c367863b0d3618cc347858701fa03a408f886b0ef216b442983291a4a0bd449a84a51b6d))) (q (q (ReplayFast.packedGroup 6 0x3e0a03ec42f00a202fc0198061081a0d9403c88010dba1b6437990e90cfe1d6c0798a4105860fd424584910a52092a038c01502423cc40898ed7030201ec7548f0d1f1a04d42838f89081a202200ac07b1d5200cc6ab8d5b1f0a1fac36e86d90de643a43ad8015077a0efc1e583cd1f0e3e2c7c7807d0ada0d4407a80f31f223e242398c7f0b8216e409081131e623b5c0a485bf148100567c287eb0db21d6c36e86f3082201ec754803300e2356c0a28f8b002a11cc03e80f3029a3e1c1ed80d906a22e7c7c484210242343c5c0898b09ce05c40cb8f8c829b1fac36e876321921b64208806100aa0d7c5d4826b071619f432f81ef0b16176c16187bc80fb01ec75480d503a900563f586dd0de602fc019807d002a03d20a2c7eb0dba1bcc05f84750f92005403e413587a60d42099c06100f63aa400080d5031e34dc41582730df6332c36d8d031e61042e060923081f303546f740e7913a11343e440e181aa38ea06fc483091e07547c540d98002250406c80df02fa3e14280807b1d520f6c1a88f8900ce10b420581211e62044c06188091dae394c0288cd9029e33243e587190eea31fc2f9919f1f21037e06c812101b23cc41ed835103aa3e147c4840b085a019c061850100f63aa4000805103022024729806919b2053c66487cb0e3209cc3ba80b718fe11242f98f9081b301ec7548f8500723e2c23a83cb01b23b5c06a80e11e6214540c0844712b2054478c819f01bd03860e280e101b23b5c7c28f8b079601ec754847506a22e2c7c4848508163e345bf850f01cd03860e681a91f0a3e2c03d8ea908ea355c6ad83dd1f1e15642d08b610c1a352206cc10f1f0a3e2c1e5807b1d5211d401c8515088e068c06c84e10a3a1a8c0ba80df89fe12ec26588991f11036628a8f311f0a3e2c1e5807b1d5211d406c898d07ba3e3c2ac85a1134503660d1807b1d5200040ab81511ca63c6401e808f15562a3c07340cb9a423c6203dc07b01b23e1c6ac8d5d01960f747c780e10191032e06c8f870196046c08a8515088e202a03dc0df00f5036e0ff8f8e81b3037c07c8e5301b2036c76b40d98216000406f80f91ca6472c2f580cb09be046c7c580d91f0a0f042438b9f083e053478c811501ba341428d410b8002037c2cf80f91ca504166fa85d881f3046c7c580d91f0a0f0406f80cb0a0210bc0a280bf08be1e0c08690c9153a3b5a06cc11b1f16037c06580010266107426f84d91ca604d47c38165020a3e2420a88811f1a145445c8f91017e120c0ae810b1e3203e476b854901b217d42bd4165826a3e1c08d8153878a3e2a082c0df000204cc20e8e530196136408d8f8b0a0210d41b2810d1dae04542438f310752060405d82290ede108c0a9908f0d963c640828da717620c5c0ce8f82826704d47c3811b1f160f1421780cb0a02043408a8ed70ace3cc424380110302030c13981030e2e369c151816e81bf078c06580df1ca604cc0ed8f8502d63cc40b28f1902fe14040a780c3035e1c6c38f86f921920f2c11c82311f0e09bc5d442318462419422f840b1f1108e606f8e5302d63cc40b28f1902fe032c280814f018606bc38c90fd09762dbc1274231885a44947c4413383b63e1406f8e5302d63cc40b28f1902fe032c280814f018606bc38f86f90e3243f4204811b1f1614546b283cb115e117c7c384331f2220145488f831efa0bb409984bb212d076e0e38f87085e037c729816b1e62032c280814f0186046c7c583c50461071e0008940834f102420b81a708bd037e06f80cb03b63e140e3811b1f16053c28081a90a2a08347c383c5085e08c612782298302332424381030e2d08361eb87fc838f02ec0e341db83b602ec06f41e382363e2a0edc24f019600dc0a78501082201e436f86cb1992071e0e28f30837f0c6442641b58e2e06d206dc0db115106ce13980b68197046c7c580cb0a12037a09ac3d70269032e08a80cb1f0a046c7c58135077a3cc406183d707c604347c38f8f1dae121c2178011030209cc08187171b4e183c199816f9d063dfa081c7690d8a0ea400a81028197046c7c58135077a032c7c681151e62093c2188503090a083406186e70dfe1e1438f845f03663322065c0df01963b5c0d1880c8197046c7c58509018604d41de81bf028a05bc78c80dd033e3414065814682df071c08d8f8b0a12176472981290186369c0df8145026a0ef40ed8783115e117c7c38433085a0f747c88f891f1e201456985a102de34a458141db800206fc0e3811b1f1614242ec8e5300d204a40618da7026a43248748a9d0cf63e1c1ee8f8f02de22dc064416f9f1e00042cf837b1f060c5419a8f7f0d9e24ac0b78f5d18060c0429d8b40838f06fc0a2813502363e2c28480c3077a35646ae871b0e321c7c86486db0df22a7422f8f87086610b41ee8f911f123e3c3078f7f0e42470c12189791ca6038445441bf8302046c7c5814f0fc21c6436d87eb1ca605945338f188367053c0a24197888e17f40cf85771f1105367118ba8828b000420484110b3e394a09ac001144d041e000805c81cf10840a6912e81cb14242818f3121323e3206fc1151e6103263038f9080fb104457b4001850a00047c680cd1e620614283843103c602e406f845f0f0a1b2c0d780c91d520334798807d014a053c0a9819681bf10440e38f84819300047c680cd1e62) (ReplayFast.packedGroup 6 0x3e4200ac023000a3e24061807b1d5200e41b2843500aa019c00080d702a20054729860f0c0e02247bf8f911eba0a3c45b8c871f061d7c131867d1efa074412e823a8113000430786071efe3e44147916680570f6c22383b30042041a002c0051ca6022403e8f30800b00ac7c38101000900ae0448f31012a102403d8ea900563e146ab8d5b012e3c6403180d702fe054404d80a1011a023c037800104e602dc0d28f831b5609e47bf825d134e08ea050c07b1d52022479880971e3205440bf80d700c602340478095083210240158f8500de00046ab8d5b196e05d4185809b04e602dc0d28f83050e36ac3608f9081370efc217835f00aa030c01c875d21b21b24377875f219203cc1c5826b03de0b6204bc08f011a067c26584fe811b02540158f85077e10bc0448f31018610247c6850708be1e0c864808c811f02540158f85077e10bc0448f310186102403d8ea908860fec7c6808f030a141c0d7845f029e05443bf8f19102e43ac76b409581123cc406180970886025204bc0970112001403d89e313b6026c2868b510996199a04dc9db13c6025c044807b0bfa2d4426e8402812f022479880c3012b3e340c28507011e06bc0a789e2811f001404781011f0d023e0158f850e3643247c6808d81be2ea2044c121000901c61df842f1c76123c380877110c100ae002807b1d5200ac729801502ae00ce0908f30805700ac0028cf507be3e3c22280c88057105c907400580e2394c01e808d000a3e1420b83d719e50016044814f000a3c640158f8d031601ec75480d71f161f2437786c5154a3b5c4ac8032811302340388e53007a00ac7c680051e323e2c03d8ea90002023c20b8f850796140c23a8089095612bc242866901b23b5c4bb810f02a23cc2044c07b1d52035c3cd87990de21b143e48aa502a20222046c0711ca600f40158f8d1f1601ec75480011f0e120c046808f0812105c7c28ba919762a0a046c02b1f1a3e2c7c38483117201ec75480051e32035c0388e53029e039c7c28417025e140c5cf84eb07c612ec7c788810d2216042cd8c22805702540388e53082e3e142048f8b00f63aa40158f8715061d7c3b187690f062a7445780899dae00ce0878f30805702540388e5300560224045807b1d523e2c20b8f8508ea00e41e5841b0812001478c80d706de00cc7ae808d0f92263437b83dd0dd23e3c29d838c811b01ec75481511e62066404683dd18f2225c16e8f7e811b01ec75481511e623d747c58f8508ea00047c784bf132e14ec2d08c0a806702540388e530056022c00086cf0f2e036a015c07b1d523e2c0388e53012a105c7c2847500720f2c20480051e32035c000803d011a053c3e486f70dd20e3429a820300f601c47298095082e3e140008ea9000a3c6406b8409007a02340a7802b1e623e2c3e48039079611d437b86e907120d8c1c686ef014213941f48d571eba14f47478032812b02540108a10812b245c7c2844300f63aa40028f1901ae01c47298f8b0002023c0a787c90dde02840158f31080612ec019c131030e04d2015c07b1d523e2c0028f1901ae05fc4ac4005800a3e34019814f005500ce7c580711ca600147c684430996221c7c2807b1d5200cc76b80d50f921bbc3b48a9d12523e1a019c0051f1a038c846400d8ec61e0c457400580e2394c7c583e900f63aa42818095012e057c79881850136030c0d7871b0e2e43a43b08aa51dae066c0068f85082e04bc2008441000a00ca006c0c30a0606140d7871b0ec21bcc38b806f07d201ec754800107961f24004800d006606cc1d54097812a01c4729803d1f16140c272807b1d52278c20b84191f0a11d44cf851519ba144c359810f1302268c76b82ab0b4203e47bf8f8f18f23e1a04ac0711ca63e2c281843100f63aa40a789e30812105c7c2803908ea0f2c04a845f0f061d8c3b0838d0b2a12ba04acf8b00e2394c0a783e913c6105c7c283cb00f63aa401c8409225e140c2188129012e025406180c51e623dfc087825d0d9e3b5c7be8f5d090a074c1a6846902b1026e282807b1d520d741b5836f1f0a3e1c23a83c10906026a038c07b1d52032c0388f308197032c0e38f8508823e2c03d8ea9002a10440aa8f19021e3b5c09989291f1904ce05f8431090a04ca09ac10f1dad03e655290911139032e7c38f8b00f63aa400a814f02aa3c640878ed701f22a7c7c68503019503e603d8ea90a02032c7c6802b899634140159080819710bc0c780f880fb01ec754807182ae0052019c7ad0ed210c42818f89088211147c38f910906181c21e85631cfe12b42fa866d09d20d9c3cf90ae802b01ec754801501aa3b5c06b80ca802b0054000894100fa00541b580330812010c1cd83e31f1e181c14e40339f0e10bc00a80711f1601f409780bf00f63aa4019800100f21b7437090c90de61be407a845f115e140c24b8f311f1a0eb44a38b9f07c63e3c3078691051e3dfa097c3c503be3e1a03ec071002a02fc03d8ea9006600047c4840d00f21b7437980f500fa0ef4263407d802a01ec75480331f163e2420680bf00f21b8437c842d0002117c24b890912823e1a038c495002a0dec03d8ea91ab6010c1f081211e62044c76b80711f0e10bc03e8f8906d604bc0c08e4b101104be03780bf0a02141c7c684430bfa3c6422c805100f63aa4019800100f211ac09782731da6)) (q (ReplayFast.packedGroup 6 0x41c402c85ad08ba29a202cc6b506f203ac095813d04162a2c54d84970c661d4c8388aa10b622e6453983e300b2068409380011ac208541098edb016a00b449d813706a6216488c816c83431ad4690814f0ea6043c6cb912f061a18541aa84f5196a35847d1412b81d604f43a981f90256258a0a8c1cd1a66208c105815082570c6c69081cd041634cc26f882313c63584095413d949a3824075806b861e1ad41bc8639027a070c1ad812700d60a340678d210342007471882b51d6a35cc734406b8d6a01ac1aa41db916e0d5a01dc03b0596076c20981e9058a168432586bd0fde19b40ae8a448077126c1a081db058a00ea0edc93903b6174c343803a83b716840ed8bf10d0e174c6838adc83b72ee42538b9f17ea01ca0eac38519c5074e3158b4682d30c44355816883a3199451c41c78a4231040fa858d103106ce32581a78d0e36ea019c5d30b2600ca024c04915bd068e2708ee6833f384c43d40f38d6603ca085c1830215066e3468574832f1784707418b8a5625a20bfc68f229d05be1f1849e82d7046429b41658bbe326a07fc66301fd04f6173813c827f0c2c3478bf3027e2eb20afc5d702bb192c4f640498b4e26bc29680492179002e34a800a82b31944342861121520dec4ec82d482a7194469681f12165039615580e482a33584000414d8ba63c2a0a4c2e7090102263c58743011104f635a8dce826b194423841338a5a23fa098ce1f0c5504be685861b1c31041e2c98fc6820307d415582270c461c9207ac735188103ce35a886681d31f4c73e40e78b4e03a2072c6930eaa0cf40d48aea81c7137c65040df81de184206dc48f040d03661bf8b9e81973c8c4e88f4281933a745cf40a18d222b1204dc1f7146607c455040978caa3b8a04ac5e70d1a195404380811dca01ca047c20b0001023604689c90bb617445248ae115de41a424d8cd712de37a4075808b195a237c0e28afc811b01cc32e89c90bb60c34047808d09c6022c0e1817b0cde03ac3f78d770f1629ea046c5db011a023e1718bf51d15023670585d30bb626ea044c465059101f62718311011604f4749407ba22a2c32035ccdf024d013e38e89f4809317a46ff8adf18a6013c8d0403d8bbe27aa01dc5a11d3900e62ed81f51c2a187c47640338be20aac2fc402b8056165401985b7077a16bc2ad899d04060acc1f183dd05d23d9c7e08fc300762784135835f1cbe1dac3e689da8067267401982b305d23f1a019c5a100570acc4f8820314620ba47b340238b3226f200aca610f8100362e985df145100262c28b67069d00164178ae88007029c1478a5e800300040e380031f1600040028f8900f63aa47c2803906c20f2c2058475071222643b284bb0dc600241ee8f8f0b4212bc28080e4801301ec7548f85000a3e2420580031f1611d41e588c516fd000e004803280030024798810f1f0e00247988ed7001a000c76b80051f123e1c0008a9700123cc4090815280270be4149400180f63aa406a80051f120d9421a80010ed61dbc3ba908f07ea38ec5c38c951f1a3c647c1806b116e2d3c40e40039dae102403d8ea901aa00147c48f8706ca01540048f3100ce0004206840b1ca63e14024887d1b0e35c40a78f19030e004c0628f7f024209741308f8b1efa3d74243800303a61f62009c18700f63aa406a8f8700123cc40028f8900261bec87490fd12da04c413984bd1f1a066459e844b1f2209ec1408f7f04ba3df2009c18700f63aa47c380091e6220ac006c48702423e2a004c0230012141c06180051f1210dc03d8ea9077a00347c380131f0a00e41b0840b08be1e0c1ed876314fa3e2a009c00d07ae3e1a006c3bd00fa394c0048507018606140028f8900020d940068f8507c23e2c2418e7f0ede43243658783007a1f82006c0051f120d940048507018610dc205845f0f0600348648e7e801b037c004c0051f1210b400a8f8d0056004c7c8800d1f0600547c681a900f600040618009011236ac0478e44801300547c58f8d000a3e2403d8ea900a2002402a8ed71f0e08347c284750119023e0d1812681133e340098f91089600347c18183002a3e2c0028f8900ce01ec75480010eba1c5c03e8e5300d202240a88f19033e02dc1478f7f066a0fc2044c183000a3e24033875d0e2e1f82009c01300fa394a009c0151f1a00ac0098f85001a3e0c14380151f163e341068f8700aa060c0028f8900ce000406185090dda1f2c37c803d829e069c58c4013802a3e2c0028f8900f63aa423a801300a2002476b80891ca600f4046c40b000a3e241b0807b1d5200e41c4875f0eca1d6c37a83f301ea12ec0a7815121d63c62044c40f1001004e0028f8900ce00347c18183050e01ec7548013007a394c05d840f198a45f201ec3bd10d5004e00a8f8b001a3e0c06180051f12019c0c1828706c201ec7548475007243648be8b3f0de61d8c8848717071210242078e53007a278c4ed814f0486042c3e48f7f002635cc1178f7c801b01f472980151f163e340028f8900f63aa40448f87011e3e14205800d0119023e0008f8d00fa394c03488b71f22181c7c783e3004502362058a828113000403488b71f22069422380b7051a07f2015cf8b077a0f2c1e28f850ffa3e1a00acf8d002a008e03e886b1ca500561f0802b07ca3e147c38f8f002a3c640cf80230002183c3038f7f1a2e) (q (ReplayFast.packedGroup 6 0x1c3c0318061125a116406cc0d91062056c48740d9810e23e204ac6870ba63514032406780c601942ca87ef0e861d14387806700c2036442d8841027e045c41e884f1e2a056c5b58845101e025442a413f8fde1cd40f4872b107903662ef87ef0e5a329a009c0130295024e039806580ca0364436889101262124030834680cb0194049886480cb01940f8888a80cb222c32882a900c20194128861f02c9024e09f809300c6019c03089271072243c5b587ab0e2a05fa09fc88b01b2235c0e4813f12663114388890f0f1a03bc689891c827f059c4638309129a024c0a5813e8393024c41c416781261a2c0b388130ca23c543a686930126174c418416780c6018448781670e961c4c0bfc15b111504fe26c82552201024e4a680d9012604fc040813f00c2019446b8865118e078c445413f827e021c0338065127e3ebc4a441679e2a222a09fc93308b22402049c09300260c4409f401380ce0184032868f0d1a0fac0098c8f02fe325a009c3eb10421a34347808b2276059c0098241002e02d4201416787d6255c033806519a235f43c88e1b1b01024e359806700c2019404983eb227e323c6be913b1c36212a049c0d90392222c25a813f0d660184032830b10ca024c45888ad116612640b3866501ce154445e85890706244a049ca5309ca1acc03080651e2a1d1c3a4876d02e631dc0f688cf11a2232c466809301ce25120f6c06100ca078a0b3c30b115a22cc0318061128a0cac1d38e7902ce3c920b2c06100ca05942ef904a83c73c543a4817302c9036606c894d033712d402c417fa222066a0a5c14b07d504fe12a857281b3018c033806102fe24cc06c892312162dac3d387ab21521e3438a8885114e056c41a91f310be04fc0758d13123504fe0bf893301b2070c46f845911f90366493805904aa12dc17384950d6a194c031806700c2078c3d587150e9a07b478a81f3027e240c3c4815b01b221dc412413f921e139c23382e70d6a016425b81e30f561d3478a81f30e2a1e9c3b6878d092a018c03380610f12056c1bd813f128a124c473413f8ca637fc0fb881b027e116446e41f7a32a272c4168d5311e907b60f187a70eda1e3443c886f10ea119c2739195012607b443f41f383c61e9c3b6878d116222cc456846509ce465404988bd03db12044a241e380c6019c5b5903f120505fe0318061129a194c35a805903c607b454d84b7122a238c602825502fe0cb426d882911e2056c3d189ca83db078c35a865303da0954196883883db09540bf84db1116243c02c849500c60184077815b0e221e3423f8d13096e036606c88ea83c7231c35a8653121e0954196888b00c601840328f150e961c4c0ad882908b216f42ef881f0c2a203a0e6c1610001067e8c28270805f00bc9118302832b1fc4040416d93ee28ac04391da82a332bc65886b080b30b9c02c413d8f661c92095c2911db609a2029c05315f101ae2fb8a2080b30164526805900d61ad48388589025616b45508521027a0c1c1868a4f13a61a2c0f9413d80d6082c35a875302a104ae02c8a69027a11740958a9a827b0164534805915422a2c035853f150104ae0b681e280b301ac02c86b520e21d4c0f6819f032a04ac0e6812b032a04f46148499180904f609581ed00d61d4c24e84a3027907365cf8ba7092e2e52095c19503da04ac0354195832a05b635a9071039a34cc357816c83db1ad48388af303fa16b456681f700d61ad457990710b5a2b341d3875303d907f6584806b00b23aba0cac06b00b21ad48388589032a2bcc0fe8b090a42176c0ff8acd03ea3a643e2872f041a2c146898ae8841b07e44ba8ae9071e0e145fa8ada83ff14fc57441fd832a1ad4579806b0ea641c42d68acd074e07b40fbc49915d107b67f88d6d00f63ff20f1c6b506f218d40e68d3312a21aac1778488832b01ac02c86b520e21d4c0ca819f8b5a0afc1058675000204dc186870314e228ba0cac6b506f218d4838875300d6082c2d880011ac23a9c76d893b091101ae35a90710ea6065403585ad18b211745d9406b8ea62c340ca806b00b21ad483885890ea6067c0fa91030e721c2c68f8c5700d6067c35a90710b1207d402c91030e721c2c68f873b0e5e1d4c0f18d131821078e3a98c32833f01ac0ca80590ea6418c603419580d601643a986b520e20de432981e30ba217742ef85db032a07b45ec8ad5178e281c2d6830d17062cbc24c819f179906565dd81951425078e03580590d6a41c43a981e30b5a07be61a8b0d18222ecc231849921c9078e03580590d6a41c42c48753186a3044632846303da2f940fa81e283db073426f8d3280eb0a9c03a41e3870a07b43ca406b8ea62a8a02cc0590ea62a8c02c80eb0ea601ac0d0c9c301de30420b6c98313360d6a09ec6b514ea082c33a8001141e0c3409b40598342053c02c813d0d6a0de431c87530416000410b8d611d4e084c76d81371c7e007c096830d166205b450c831d045630520efc137011d0686075806b00b226920a8c001026f358476d835280b304f4075875300b203bc0d08151026d068603589aa826f016407780eb026e125c03589b8826f04f4095c6b506f218cc3a990710416000410b8d61042a084c76d80a7016202d400f8029005a04b449d813706a625ec27e83bb021244640b685b480b303ac02c806b12c5016635a812b1536) (ReplayFast.packedGroup 6 0x2e245da8651172608f42f2872b1642265485480571da205260a0803e812b02542f481d51759025604a869f0192074c0ea8bad159627ec33a8149175d075674a81d3954e025604a82eb14d2074c2f48bad0b32281204ac1d503d6164c58f81ef03da17a404a41ef8bce02520f6c9f91592298c8f9873902e6032402c8b8300ea264425a808083d707540648589140107560ea85e7019201645c48459096a2e9a0eacbad14d2173c56641d3976a29a4590825313f903265db8b930b4207540648d07161d03265db81d316ae03245d68a8d03c7002c03941d3976e074c064c5a117263bdc06441d383a62eb45db81d517462b2c2d08b931a0e2a340438993036a2e420eac5a11726174c06441d396ae2eda097c0ef025d06462928190837706ec5d941c985663d9a0ded1ed136906d62d084a5227a1b420a5c4a70295050e705862b028506c614f8669037e04c448c400d801a12945c641ad9c16174c0f887ce80cf273403341999c1624845964193890637320b8c223186a05c43df41918cbe09920c3caa302ff06840f74171918617520b3c645148505962d386650311036e74c86d301b5057e84286251985040e0c1827902161b2c081400b89be002c04b415d93a60b5c527415b8fd215c20aac15d0c26187c886414b89523012009c013117d051e00987ca828b004c1e1412d80260aea081c013159d03e6009875c806300c46d940f58896163a076cb1d168d038615382ab13e5036e70c81f51c790366753812a80af0afc15487e3236a015a06bc297051604b2069c5af012616c2065c6a120e101d60f88074817f07d40ea4057859e40f2029c033154d00fe5498057189a02fc57d82bf0ca2014c5d08bfd007e310c2d680cb0b8e358c6238c1f17a6118c2ee85bb1895032e5fe8a9315f630fc60f849722b603b407880cb0026118c57d866300a600fc54982bf0ca22494399873b21521cbc4828ce718961a0c34285270a52175c17240cb95f6198c02b8c4d00a62e8405f803f188616b454982bf0e5647cc0f48a25091a319c1bd8ce70a3e3a2205fc057189a014c25b8ba0812712dc02c40579526015c57d8bfd0126248202bc05703e2289202bc5a10a62310c5fe8057010e26c41f680938936307a02bc5311886045c0f48bd319ce057c625405395f602fc6218093189a1694029867100ae1fba05fc093189a169402986710fde1cd457d80bf03d21cac54940bf95f6024c62685a500a619c43f78735022e2a4c8f98a2517fa021c1f689b08127024c25a80be8127024c05f86b301ce00fc62140bf88ba30fa049cc4708ba30fc25a805915f62db40198c4a80af03d4549405397fa126460f403f9526386401bc61b0c3e07d43bb4031803232ba00ec36f06ee161a003c86b1cde007405280a90172033c0668fc70062015c029811b021a00fc0098f431dda06040288ffb0a1239bc01b814f01962ec41a884bb1fee10b420680070e3245f41518da6800f1dd436d83f3000e381201bc181135a00dc3938fec80a7007402b8031019a3d0c0678fc710d639bc75c8053193e294436f86cb02163f9405f8eed024e0604049833303f502fe7378eb914a21b7c36581131ff614243f081851ffe1ff41a88fed07962a1a018cff3003a10bc0668f43019e3f1c05c886b00ae00c47fd8509078a02fc0868eed090e00440c08103036902fe7a185091f8e39bc75c8053193e294436f86cb05560262018c013003a015c2178055019a3d0c0678fc7017221ac737811302363bb475c818100623ffc029809314a20ccc19a86d91fca1d7467b827b2005014e7e38e6f007f090c12681bd22fe3dd2018c1810a0e036a00ec01310d639bc02e831f098e00fc7ba8fed1d7200c47ff801d1fe610ec05f86dd0e36014c7fd811302423bb471b8f43193e035424780bb14b629440d68d371f8e090c19982730561014e1af8475078203e45ff8eed021e3d0a00ec0311ffe017401f801d098e21ac02980d71fda3ae47fd84751cde034c0878eed154a1bec3ba86f11c4a3c8c0c9814706a212ec7fb840f06c210dc1f940d39d723fec7378f43030a1414310880880a700c47ff805d007e3ae42638fed0042007c4358e6f0242327c1d9835100a63fdc0698f2281af017401080d7076500c643584c700ba0074010803f00623ae47f68e6f029e327c0aa8121021e06647918ffb1dda051c68284bb1fee103c3fd8ff30782121c710403180ba008406c803107663fca06cc44701b1035e02e803f1d72131c7f6886b1cde053c0708f2302e2035c090810f038a3fec77684750f92061c38386ef09761b1465e8fff1c4e11ea070c14f00ba131c00f886b00a603660188ff2817f4324874889d1ff6044c0708eec8063004c2638fed06be015402e803f1d720c7c7ba803110d639bc20887eb077e1b740a287631ff60e2c0898e0303d6035433f4053802610ac05a8fed1cde110422484471fee3ffc3108361017e1fac36c875b07ea3a7c12082f91fca064402980d8827f067c72c40d98522000204ac5991759024e435811b1cde35a458d8eb880cf074c54d40658396138435b8b5f0bc606c2031c08b13ad01863278692802701940098dc100ca197432d889a8027024c3f7809500ca165449b80670fde025455387ef002601943258061027e025c26c8c930d790186387806300c2177406c413f8fde))))) (q (q (q (ReplayFast.packedGroup 6 0x1a41eb80c90262000c069860f1a7504c6001860f1b21034e32a865308ea14ec60540c98006183c6cc408580220214046401b9ace37dc31686290ca637742c1801a811b049406440858032004408f811900da0054651401980061aa43528cf9010a21ac0088119024a023402480690d4e1aa4329817b01a604c409d8d111912351c0ab88e9003104ee03486550ca628c2098c003194632ac126800e81a701243298a1710ae32e424c8a1c811b047c00840698022047c034808d01d6034c02dc05b0022044409280030d521a743298e0d121a076a069c0490b4a023402480d30022000c32a8653024a36646fb85b319f215bc6a382191acd034e2508018811b0234008811919721a9c34e851d17710236092801080d300440468069024a04645dc8cb88193046465c406981921a9c35480eb02f621ac0088125077a03240a7808d0006195403480d31b3234ac6f980c5030a10c478d8c05035e1c7c37c845f070a3152064c011024a004404680c91e36301454d80ef1371034e23a8f691809032608c86550ca632e47b480d3153501a60648f69180a01a454d86550ca6034e42180d08193000c6cc8dd307c6183c6fb408d80221a9c34e81250a2d00460018d89011a0324008860f1b7900c60088dbd000636246d98015043a073469f401187c636b41f28db307ba36bc0018d890d4e1aa434e86a5006234744a78509180a11d40a8810d19aa004424382a116c903260648dbd01a615b46d740d38092034c1df8dac81a71a9c32a86a500860e641cf836b10d61092064c08d0ca601240698daf0792032207aca411616340a069c08d0ca6012404e8dad079e032625c8db2813b19543d2408d8caa0234024809d079a0f1c6d687a51b5d027604686550ca60e52046c6a70d3a02346de83e500621472046c0030c1e362203ec3cb009101b6353869d07ed01a624d801880570a4413440218caa18b431486530afa2e6a00dc56118dd000e01580031286000c3168629003601a48ff802120d9006e03680030caa194c6b685b31bc621ac177801a80db000c02486550ca601b42d9827d019e189c02e8dd700420edc6f183c11bee04946de406d80d2000c31686290afe461c067805d0042083a034c00319f500ae00186550ca6324200dc0490d4e195435283bf1bae0e643dd8bed008620ca001c003003601b401280691142370a001c00300fa08240158589053e0a448a9808d013a0324787813d0449032614f86310ca607d469f8221067e1c9471f87350c562d5204ec08d0caa194c635408d80fa454c046854f007619542ca8ec9237101f603e802b00061954069407d805601f400186a70c5a18a404e83dd0b0e2fec354869d06aa03d431686290c6218bc09d8db90e4216740f6409d80561a9c5fd800307ba02740be802b067e01f400185890c6204441f281190186005409888ab019238fa061cce51a56359c6e38ddd19720b6c0618283085e004a098c29f0ca600540df81b102622b8a04ec02b067e027403e80030c5a18a4318862f02220f741f28bf70232161c222844b0b3a19840f68d2f1ad6372c6f98ce905060042068ce8b14f1027601580030caa18b4314828b051e0344069402b833a0a2c32986550d521a9401582df0139023632a808d08250676741828f0c5218b400186550ca616bc068c3dd0b0d01f603e8cef051a18c4354865305d236a406882fd022b01cc3b9407d8696000c018c10f07ba0f9408a8cd51b5e36cc2438030802b195432981bf107607d47458c2e8007033c0ce801500fa000c0ef82ad034a07fc3009186834b00540ef82ad00fa1a9c329862f034a08548c3844508962fec26787051bf9069600a807d0c5a18a42c181d48007067400a807d077a1a9c32a862d0c52194c3178b9b1a32156c2c19187000611142258bfb099e1c146f58ddf05e61dac36381a502c2352a0d2c6550ca6321c6ea83e11be607d453c400380fa194c32a8b9b230e067400a8003055a18020cec1f3002b01f400a80730d4e2fea00ac01506f60f9c09285a11b7900560d286550b2a3a2c2a7866f0fde1e2c0ce80151861069632a85951819067632a8c05120a308209dc6a70d521a743178355034a06741138db880fb01f401d85a107b637da03ec1fd0d4e04ec5fd807c8277195432983b103dd01f60fe80cf00060ab40ff807d0419008e32a8653004501f632a8653157634640ff8003055a02dc4fb862d0c5218c43548601144615fc861829111ee205416087371bce073c07588a3004619243298a230caa27dc68c86930e9a2aec354807d027607dc63587232335083631686290c0215fc1068e00844f13440f6420d8ca631ec32a89f70c920a446c186850ece31c42e18aa91d3231aa0ffc6550ca607ba001c6550c5a18a432991c323fa0ad40ef8003173507f606781f283ef195432986cc83e7256c8af86550c5a18a432980b7000607be5cd81d483db195432987f683d7165416341df8caa194c53241d58ca617ec6928e008193195412d40578be231a2027c7dd18c101260278bb300ae03240248bad1d2a29a20e9c7571cb902562ad81de809f29a45da85d3159a2e4c02783a280af29a404a80571d2a2eb4356869f0d2e1aac4838ab913d217445c989ea80af1aac35686971d2a2eb434f890713fa07c456686ab0d5a1a5c74a8bad0d3e241c4fe82a90bce) (ReplayFast.packedGroup 6 0xc401d800d00e6016c34385a10016382c54d87f50fad002e018800d00e6016c2f4800b03d216842e9815480b717a400581e90b424744553866d0fde1cd40aa8a8905aa2b941be80ef010e25ca005ce0f0015003601d85a1001a24f402d8075146a196203ac05b00ea00ec01885a10c96021c04c84390fde069c4e081b518ad016e03a800d127a00ec01885a100b6021c04c84390fde01dc55391eb18b901de2e98d4480b746dc03b805b147501de49e91b70b420b8203ac00d0062168421c87ef127a192c39a8096801b46dc01885a1001a01d4043811703d2030c1be8a891c1501d62d0803b08721fbc39a80990c96069c55391eb0379003601d85a108721fbc04085a10c9601d435e800d035a01da03ac73500e9016e02d8b328187168464c81551e1d02662d084390fde06cc60a4097822e07a40a186bc810b02a4347815a807700ec039d1d70c9601cc3f787350d7a01d630f86871476480478740738b420b4a01dc03b03c600c2025c1a7182900ee018811703d2168401d8adb151229ca01dc08509b200c43468073012e045c0f485a10132012c01d854f0cd61fbc39687350e5625d403a89dc8097021426c80310d1a01cc04b811703d21684025803b0a9e38d45448ab68133021426c80310d1a01cc04b811703d2192c78789d3149a2a9c2b48c1912c61fbc025872d02b90216018811703d2339c04285dd01323c2c52640998bba1ee2042cadb029a2fa202dc5f10c3100c601880730b2a07ac0158c550b2a2a842d08b0900b6306404285eb011630346568c30810b1654291404b89ba0504185804b0f8501de006819880cb133c01f404d8b46012201ac37f009100ae26180c300ca013401a802b038100d603280c3009a0e6435b84c303961404121830f029e0ccc64885b71ea2026438c86db10d6275c73b80bb00ee00d40b58f7680cb030c35b88b509c217a4191808510d60192061c4e117f5027e24c8048802b1a1c00a400380061e3a04ec0031dc902360018bf28113000c65040858006027a038c003173901b6001854280d3000c202406380060772020c0030d61005e0018646801700ac08b800b010e168402480170102052c49e91d70fad005e0018073061e045c27185e70b42027c77281cb165e18f4319863b0c7e00fc54a837b10a2010427785cd03f2005c4708f0d0af235d44298af10b0d010625386d51651002e01585a10092002c020868706910106574802b009233f4005caa7182a16848e8866d0fde1cd40398117094e0fb44b991f30f9e002c22e89b4805701cc020802b0cd232442ca805b9612026c544404180b60104015859519d5016e020802b0b2a012462a84a9208e1fbc39a805b0386303446f8eb5011203ac01f914d02822d3202dc04918aa11545ef404d800613840e586b7061a17ac00880630a86022c75a804d1042081466740418062168435b802b0b2a0124584865d0cda1fbc39a845717be00446bf8062806300ac2ca85a116120afc32e885d1bc900ae2ca8aa08047164402440218b32040200dc457009100661c18048802b174c0af401181c6000e010801b0032125400886a70caa18b4314869d0ca6000c08f81190a3a008c1ee85af0b0e00540b088aa8047000c08f86a70032125434e851d0caa194c02d859901a1000e00880031b7e182c6c440218036006424a8111021e01b4018401b8092006432a86530036027467d8c910796375a00dc0110092006432a865319f6461c13e83c51bc5006632a86530056004400180190036008c6fc401b8022010400883db0041006600c81130caa194c6488df68033004400d8018804736643048df68037004432a86530036008c8c38b9b00b70044020c0031c02182c6d0402387ca33ea00dc01b00061a9c32a86a90ca61a941ed8e411e1a0d44024841f024a0bd403983811b59006e32a86530082006c011805b0022195432983db1bc6461c5cd404180220e94020918700d237e46728df31bee123c2ae8c3480d3010402d83e1024a00440018dbf19aa36e46de8dad1b1209ec0c780c50289016e353869d0ca612e4090851880831954329802b8036008e1f285b68037004400cc0031bf2182c6cc40118022006408881250232016c00d83dd07c61984011808d19ca374c6f980d500e1008e00881250232044402d801900360f74330811f0d3a1a9c28b80690ca63da44478c268037006c02d80110d4a1aa408c812502221a9c34e81791bee33b44468dfc80371624008801b0caa080c08c8003023e058400c80690c5a18a43298b9b157634642c1844907ae010401588df004603bc652821d1955010602d80030d4a195400d82030d520104557819f0d4e107c04289e280b7004408c811f00b60062042c01b0082004455781d90d4a047c35486550406046435381750006067c0638ecd1bf618c431784cf233e02dc14d83048057006c0b086290c5a44942c1401b80220494042801900d21954329801b0056030c1ee83d71a9e375c23a898f14fd030e04280d30057006c034808509ee03ac00c80110006195435486530d4a351c6fb83dd07c637746e98a3104e209a4063811f02220a546958ce5030203540388df3116e030c2b78c2a803701a400186550d52194c3528589019204c46a3801b005628c2098c0850192034e07580110d4e1a7458a8015022222aa064c0850032)) (q (ReplayFast.packedGroup 6 0x1fe0d6804480f300dc0fd805c80ef488c11a86e480eb00dc07081c880e700dc101809b01c20acc7b5404580de01d46028a9b008a006c5eb404580e600dc5b88087145a0aa42048077029e194434983590eaa011203bc5df0bba28b40438bd680eb301454d8c550032055466d406f953626e402580ef00dd01ce3438c5c80df31742e9801500fa1842034c5d318b9012e01b8a8116c6016460281ab006e2d8c479865100950166540800b006e2ba45b18059181a059460880331829016601b802116c500de00582e7001600dc037819b00d2016424a8075180a00545804037801601cc037819b006e01a402c8495011e30d403a9157180901ce005803700b20484039407580ee002a037c00b00de00dc049806902fe002c03c8075061a1ad4037809512e901e60058075061a00dc03486b501de01fa03ac06900ea03bc03c407f826e0014000407580de01a403a895f0cea25d203cc00b0336301403bc093035901d60058093006e01bc0bf8068806f00dc00580791a7a14e403781ad00ee01fc76687e71d4a3adc00c807480ff002c02c811b1d4501e60058d3d0a7201a40fa8079181a06b40cd800b00d2016424a805a80f3002c03481f50a7201bc42e4077801614e40348059092a303400a8c6880eb066c6024037801614e4037806910ba00dc005853900de01a470c885c80e7035c10a406f8386002c037830f0d6a0d6c177800b061e1ad41ad8075055e01bc1aa8059023621ac02e807302f616a417c816880eb002c0cd808100160c3c35a850a80e721ac2f6406f8126002a034c00b0126002c0cd81ad153501965358aa680b700546284057842a084c05886d6805f002c1dd837115a60f74065806480572f941058ada804f002c02c8ae70c6e13140ce8ff0803b02c485c400b80b60474013800b0ca201fc349873d003a30140898a6d02050076328807f023a0072013c11d004e070403f806e803b1b0c3978091001700bc03f80570e6e06fc04380e3004e00bc015801d027e015c03f873701921944361872f03d21ffc06880d30016125c01a890480af00bc00e80d4805f009c03f81db00ae00bc08e81c103e20b5439e80610191011615281f1007f1944349873d0c5646bc01f40278192009c03f80770d0e01d201fc1830d7605cc4ae904d04b203c413f80bb00f20c843a786d8804f01cc013803f00ee1a1c02b805b0ca2011403f80c901c6385c03790b1038a03ac034407380b602ac32881d500e502ae080811501aa016c02280ab015a0cdc08b40ad8622011419c40ab862203f419c80e2813b03bc0ee400b8b92125c482800b06f6224c03b81910281011e02381d71dfd025e76e8c348123034c06481cd1a2501fe2e9807680eb016c06280ef00df1a0403a4069861601dc0e98174808b138c061806902c21a243ea87ff216201140e580c880d3138c071404589c206f40b04027804e1a24017809700ea27ac02d40418d1219443498245098100fe34f801d018100be00e8072804f05243478161005e01bc05180ab015a02bc0138193013a13ea017c01d061600bc32086430c6a01a2017c05700fe1a3c1858161008200bc0c9818f0a2219140bb82ff212a031c50d402f80ae01fc347809d06160584020801d016600fc09c851102ee011405b9095005e488c053817d012102de1858ccd214e05f46a092288167015c03f8161003a0c2c322816b212a1df48de8401046e0cec8538c9d001605dc13b848880ff1a3c04e830b02c202cc0bc8167007d015e040801d80ee016c00e800b0d0e386200ec08703be01dc343801d010e025c071805b0ca21b0c3a88057025204c48244057812e007403b81e30d0e016c32886930eaa040447781a918e642a42708b51236601d2017c30b064a0c0200ec1e3004e0c2c347814902c2015c48386b902da05e4288804502ee01fc05b823302864254180802f0c8a18e4609828d052e063c00e813b05d204f47e441e38056021c0efc0e308b2034202bc16102920c2c0c98057007e01bc32083750bd200bc4cc879d0911064e0a481610325074e09481d283bb118c23e41db80e60354129807683ab04fc080811506b1074e8178148839b016c07780c483972bfc03b41c18382066c062819b019203bc02d41c181d607e44eb84b310d506fe00581f500b506f606884e701a501261df8048836b0f1c02441b3889e01220d8c3c5009106be1e88048835b117402441a5874e01220cec49d009106662518048807f134401f419389a600fa0c7c4d5007d0616264803e82fb0ff401f417989e200fa0b6c4f3007d05ae236803e82c3137401f415d89b200fa0adc0bb040d050e185814282ab165c024415182aa056c0a88d5082b715744d4415583263544242902a82a325c4242855f2051053652b8b73162e28145bb414b9e7e19e47a9414587ce20fc0244143859a1f92005c00b18d505060058c6e827f002c4a5413d8016381a09dc00b1a4904c6005823e823b002c511411780162b62089c00b136d040e0058b028203002c5be40e380162faa06ac00b16a9034e0058c3881a3002c62f40c98016305a062c00b138d030e0058a2a8183002c08e91f918d50266536873503a5025e005816c80ef002c638407580162c42039c00b1479016e0058aa880af12c401f404f80ae013a01dc2ab158500c60608102801b21ac177813e8017) (ReplayFast.packedGroup 6 0x29c10880250002003c2a584c7015213e443580cd014a05bc13383110612009c0f781cb136604346908d9c804700240b080d10d3e18d403c855304020584351869f04da034431a855303d218e40e980a909f2002405382110c0a028c01289cf113e04a46908e1101ba3a94438813303260db4014802317a22394074840d03362f2a014c09717c20102012c1490a2a144c355811f019a05240b680cb13360c7c654401f80962692009c8c1020500260048d26801f03847e181b11f89002e7a081b11e7d002605280cd018e002c00986d7005200b400f8025244601dc0a5800900a2003c01881b10a1203b47158a9b180a06046808a40802700a405280cd005a007c012922300ee03ec0bc81948013014401480a5019a002c016801f004a488c03b80130062142407681b100fa002406380550fda3f642a68cb30202102404a85cb03ce05548fc805f1d0a3b640ab89b280bf060408280f500ce2d3c74840559df23b040c0815a80a3004c028817900bd0146009803100520294066800b005a007c012922300ee002406380cf017202a405387ed1fb215346598101081202540f385ff046a020407d80511d663f2c7328ee102ae340c5a787a91e3d01460288e4f04323952028c0510c163dea028c24d035a07aa018c009019e033401680311ea63cec0248f4f0fda153404a8f2f04323cd2018c02d00fa06c47a68f390fda1534796809504323cca009c0cd0012033c009803100fa06c47a6809501e500c600480c7019e033405c802d1ea63cec7678e4900aa01242178279031a3d3c07c87ed1fb2153436c8409017a3cba009c0cf018e00a405280cd001600b400f8025244601dc189819501f600240318031009202e40428095002500c677d8e791d8a3f440288157066a00c4229813c80c701f40d8850900c501de0bd86af189205da031c183062600a400f80ed153630140ca80fb00c6030c03b80951d81030e602818300c601dc7588eab066a0b6c06140778306056c0778c951cc6458c08540639df238ac7428fd908122022009c0131d0e38b477d80771dc1004e02880131f023ab472a80631f35004e0c1828305b6042473c8ec514ee06cc009410985b60a0c0c18049085e0214096801303721c3410c8eb281e701f40d88f4d1e723ccc0dc82191e5903b604f819d1809019e03380ed01e63d140d88f4681e703d440485091de503b675e81b11d75019e73881b11ce5002e05280a70226002406380cf019a02a401680670232002c08087ed0766017c0bf803b010a027c0e440859d86406c7e78f4f1cea01de02a8063885e055c018405f810a402402490068017007c0338111001200a408c8063014a029c08980c7019a02a40168025076a180c2d88cb300163afc0bd8d3503863f64624815d0912017c1ff81d9037a01dc042c07d0362401203bc5c51389002e05380a9014a044c27e811715ce05fc0f18199204e141c0054067803e018c06680a9014a00b401480cb076604240a0812701f6070c27e81ee80c7002406380cf005a1a7c351814902aa067c03181d30fda0fbc408839701da1a2c349873d035a019a031c00902aa033c35180c70d3e067c05280a7022616c410a8063037229bc0798b3480c7007c01280291966052434f8489102207a41b680ed14121cda004c171018e033405480a5014e00b40888179001207b41da8603042a05143f68fd917da179c0318ebf09fa0542031c179010a02a401686a1028610940318931030a0542004c1ed003e05e4016802500ee488c06680a9014a029c1da81451fb22fb40ea86a31d7e13f4022804d001105c606680a9014a029c016802902da05ac0b080d1076613f434f86a30c72051408487ed03ca07140f7415182e206440e4815111c907be8638027022d017e02f81b1043507b60a080250052007c12480a9014e00b41d986010af903ce079819902fd066e2738044829702a459c4117822e072c1118c28807705fc00c819a806f00dc01d400b8296002a0a6c0370299021601b808483d700dc42340e581ca002a0f1c037098905960b2800a81cf039c00541d183a2002a070c03701c106260c4800a81e703cc005418b8316002a0efc03712d507764d7800a81ef00dc07b41db806e256a0ebc03722bd075601b88fa83a7285400541cd806e08b20e5c03710cd072601b8636838b00dc19741c3857a002a0e0cc09001506fe730800a837b00dc4be41a998a6002a0cdc03711a9064601b88d8831f00dc91d417f806e1dea0bec03715a105ee575800a82f300dc0fd4177806e290a0bacdff001505ce678800a82db1564005416b8aae002a0b4c4b70015059e25a800a82c341c400541558cee002a0a4c6b30015050e339800a82831994005413f806e259209ec037130904ee01b8986827300dc5604137806e2622098c03716c5048601b8b58823b00dc5ad411b806e254a08bc0370651045601b82b8822700dc1934103806e2962080c5a7001503f62d5800a81e300dc4ea40e3806e2afa06bc037056503562d6800a81a719e400540d1887e002a065c3790015032601b89f2818b00dc4f740c3806e2af2060c037158502ee01b8b74816f00dc5bd40b3806e2de2057c03716e102b601b89de815700dc58b4095801625ec0538043043e08542d38554812725ec05487268123012c4d0408f806e2da2006c00d0405))) (q (q (ReplayFast.packedGroup 6 0xa601c8015800a0054550810302022a8c0298a4c802b001401480fd1546176c00a85890c9a2a9c015c6870be21f7a014c02900322a02014c0050b12019200bc0d5000900561558102801f005409c4005800a293454081030c9e0aac5538f0f0ba600cc551814103122a6c0078aa10b32005c53591ef08b20dec0d58a73196e258a007c00502062a9c52680331546009c073869f00523422002c031001e00ac0138005007a035c2979165007635bc76f403b807600aa01ec2ab0d0e366c6d185931dbe305461b8165092e3172018c0050d0e02da015c00500131a1c30d80db18d1001600280091c323032004ce1900620024002800f007a315405d8a33055646bc3ac8e97005626fa018c009000a003c04d81f518aa02ec1558759137e00ac22c8bde8057001405d800f117604d200bc0e1006100260c48005001e050470c80bb006e3192002c00f004e005c2f48009029206240b281730c6618d40f481bf15da01641bd872b0e721cec640872f000a00ac10582210556023c04e8136805730d404e89c2800b013400280470b2606844b34009802e003c01d80430012012401585930081012600b803b0012010c0438459008d00ae2c98c108013005c021852f0076084c0138009010e1edc02484971f4a1164015404988b22f2a021c03b001e02bc62c803318b9002600b852f0076084c0078027057e007c00489b900d2073a004c00f0082082c7d28497001226aa020cc350342456a01dc5e9031600a60d4817506d207740a08196802f003c01386510082010c02481410a56039c34f8695024634240ba801703d20dec230872b0e761cf43978693171a282423b803b0051012602491d713d5010e0208165009207c402140498b2628da021c1890c660104026803b1412010a023c59317c9010e007872b0e7a018402c4041804e01040a481650086011626f80008087003c0708a090a020afc32887ff0d7a1a144f587df0e7e1d5c8548a190192218c50f8a0d146e116c22885f501fe23bc53681468083035c0708da5001e009c7ed8029007628244f58a2d08b22832014c00f0052011201dc005198e190431a80708053066401e8a18801f3bd400785d3161d003e060800f1c322c245828651005214ac586807b05e100a622c8adb000a06b2007c1670312050431a8b0d1dea003c586859315e62ba40148adb0bba0304574865101ca05642708b428053179c26f800512c2027c0144037806631a2018c09b01ed00be0af861d0c3e390a004c0ef0011002e077800a805b06b400d8120805306948144001962a0002013c125000100960aa80008047034c000401d80962552009c11f0001003639a87570292137c044803b22a1001606a88948003001403f81690001002e0d6805a8013456c04c808e800f001c0d68c04800f07d400c8ce2800b059c000c00d0016001c004801302da3b6c000801d04162bcc58284970009007662c8c35161a125c4174013801603542c4800700123b6c00080230025003e526803916110036006800f0b1205b2007c00b1ff60354004800f002731945868c6d0b9e2a8a007c0070016002476d817d03b600a40db400b801636dc003800d029205b406581411db6076c06b817d0b620ee40d181b7030d002e005800700fa06c4067862700ba185c7f4400b803a001e005814102d603f40658149000d002e00580b3001e004c1558fc503623f0c67f886b012610840dd4013801e16240058aa30166035463282ab0bb6362c2a0400f801605b462c800d186a125c608400b804a02d4007816101a21a7c31a800b09ae154c5598ea70bf60282005c00f02c21a8c34f800b01b2009a007c01301aa003c013c0010047082c01140138026003e0128297053202d4109802d004e3f2401785b1076a003c7e1402f9f7e3f1410981e1005a085c06a800b0dca0eec02b81630391009e0128297016a084c01681e10532085c07086e50776015c3058ff51fce3bbc7fe84870391009610a80010416009401b8106804b0004105801301aa008e5268b0900420302009c0010416004c5378af3013e0012009c20b0b620c7c2a680a90c0a00942b283b9006e3f0a005c203013601d2004c0fd02d5001e0068009035e06c400380131336024c0058fc30a12006c1558120802700340d78007036201f47f48fc10ada182c012400990d6003400480230362004a011c3510841004e0068fc301da0aac0474009801a131c05480cd0f2606c4393800b0a1203b400487e7153637647b8400d801a095c009816b01fa00760a080cb03b6033c177886b03bd003600680cf031d0036009816b0ade00040a080cb0d461a7c07e81d31f8a003410c8f728027004c7fc8793003a008c08a82568027009c01881db002630d404b84e5005e3fc42478c591dd2043c2838f408063076c1dc8ff1036a01247fd89831fd5009e2fd8256802717ec0188ff1036e3ff40138ffb001e01042e8869f0d5a032c02786391ac2343403d8fe1038e004a020c073042e3ff402080cb0c7235847538fe10dca013c7b981f50025003e06a81a5001d0106351821700e604ac6c680468063009c7fd802903b6095a014c3dd0771009e01385fb1ffa15742af8ff1155a0002013c1db1f8a18242fd8ffc804b3ff403e8fee8047007463a400f8be230da004c04310d6131c313802303a6153405484f90012) (ReplayFast.packedGroup 4 0x7d400285890bb60044098800f056e15143e3873d005203f4055808d219a04ea014c015017600442ed80050b1207d42a287c70e7a004c01481f50262310416a80eb01de237c09f4029804a004c05d85db000a162400a81f50a8a1f1c39e8731056e0044204813101ae080c16a80ef005202b4046811a8053001409882a704b207047958199100d007600c801503ea00142c48ce2802302ec00285890262004400c8cdb0029004600285890262003c00a80fd017e0472007c011005202ec008801d001e021c00b806b037e00b2007c00f002200540e68703016d003e014800f0022038a007c015005600440988017007a04c4077800e805704fc008c0150ca200440028589006200ac018801100662712018c01d0062005c03581bf002e01fa015c2ab005625ca008c025002a00740188017000a16240a78651055600dc3ab8e5d003600ac587891f17d201bc0088b528057174c0154037804a012c07786510e6a1e2c0d38a6d05a245347b08625006a11e456b8199156a00445804031805200dc584401d807200c400e80150076046c07780f10e06031201ec09f011d00ee4ee8033147500c60128029002a0384018801700722774064891f13ce47e400d8a0c8073005407080050b12194433a85df00562c3a018ca330cea2c22012c0250009)) (q (ReplayFast.packedGroup 3 0x2c10180d7013628cc79585df007e0d62005c0eb11be2f7a001c01d0026001c00a801b02a628cc1888bdf0016000c2f5808b0162075c041401d9c32005200cc007035a070c6024007800e007a006c02503a1000e012800280030094000400b804a01b2003c01d0122001c00a89bf17be00d42ee80de800f001c4df80070122002c04f8c308017001c0488011002a03bc01780050046279403980ef057e38e4536800d0015001e0128007000a008c0224007800a1624003801480230094002858901760044098800f0052006407e802b011a0532015c005017604c4014801901fa003c00a812f027500a601280150176) (q (ReplayFast.packedGroup 1 0x346324003802e00060018001000a040400781ba800301fc26f807f000a008c0004003802a0024001801d0032004c003814f002a004432882ab0036) (ReplayFast.packedGroup 0 0x9c0018011002a003c01080010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31372 : (runProg 6 (evenMask 217) (s31372,get4 s31372 0) p31372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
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
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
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
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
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
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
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
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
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
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s31372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R Z7767 u28 28),(R u1 Z3 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5260,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R (R Z5770 u106 106) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6710,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z288,(R Z4292 u90 90),Z288,Z288⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2193,Z6032,Z2193,Z2193⟩,⟨Z3121,Z7038,Z3121,Z3121⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4551 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1497,(R (R Z5490 u91 91) u117 117),Z1497,Z1497⟩,⟨Z2454,Z6260,Z2454,Z2454⟩,⟨Z3430,Z7281,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),(R Z4981 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z5656,Z1724,Z1724⟩,⟨Z2662,Z6484,Z2662,Z2662⟩,⟨Z3690,Z7584,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4080,Z7816,(R u65 Z23 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5288 u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1972 u104 104),(R Z5796 u107 107),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2945 57),Z6899,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4344 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1187 20),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2250,Z6112,Z2250,Z2250⟩,⟨(R u126 Z3202 126),Z7078,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z4636 u117 117),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R Z1579 u63 63),(R (R Z5531 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2509 57),Z6316,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z7359 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z748 71),(R Z5015 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1763 u106 106),(R (R Z5686 u63 63) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6526,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3732,Z7622,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4195 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1075 u117 117),(R (R Z5315 u90 90) u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2016 71),(R Z5824 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),Z6934,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4405 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R (R Z5439 u91 91) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2316 u46 46),Z6164,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3320,Z7145,Z3320,Z3320⟩⟩,⟨⟨Z635,(R (R Z4692 u63 63) u127 127),Z635,Z635⟩,⟨Z1638,Z5566,Z1638,Z1638⟩,⟨Z2582,Z6368,Z2582,Z2582⟩,⟨Z3574,(R Z7449 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z795 76),(R Z5047 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1820,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1820,Z1820⟩,⟨Z2731,(R Z6568 u28 28),Z2731,Z2731⟩,⟨Z3778,(R Z7689 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4248,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5356 u90 90),Z1114,Z1114⟩,⟨Z2083,(R Z5853 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6983,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4480 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R (R Z5467 u91 91) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2390 126),Z6208,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3380,Z7244,Z3380,Z3380⟩⟩,⟨⟨Z681,(R (R Z4937 u90 90) u91 91),Z681,Z681⟩,⟨(R u1 Z1666 1),(R Z5615 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6420,Z2623,Z2623⟩,⟨Z3633,Z7501,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),Z5224,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),(R Z5743 u117 117),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u62 Z2789 62),Z6644,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3830,(R Z7737 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,Z7778,(R u1 Z9 1)⟩,⟨Z917,(R Z5264 u117 117),Z917,Z917⟩,⟨Z1924,(R (R Z5775 u106 106) u117 117),Z1924,Z1924⟩,⟨(R u56 Z2885 56),Z6886,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z292,(R (R (R Z4309 u63 63) u90 90) u127 127),Z292,Z292⟩,⟨(R u71 Z1158 71),(R (R Z5388 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2200,Z6046,Z2200,Z2200⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7055,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R (R Z4576 u106 106) u117 117),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u126 Z1535 126),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u40 Z2472 40),Z6281,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3446,Z7294,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4990 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R (R Z5662 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2666,(R Z6494 u28 28),Z2666,Z2666⟩,⟨Z3707,(R Z7591 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4095,Z7828,(R u65 Z31 65)⟩,⟨Z1023,(R Z5294 u117 117),Z1023,Z1023⟩,⟨(R Z1976 u104 104),(R (R (R Z5801 u63 63) u107 107) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2949 121),Z6905,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4364 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1197 56),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2259,Z6124,Z2259,Z2259⟩,⟨(R u126 Z3206 126),(R Z7097 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z599,(R (R Z4648 u63 63) u127 127),Z599,Z599⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5542 u106 106) u107 107),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u57 Z2525 57),Z6328,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3519,Z7399,Z3519,Z3519⟩⟩,⟨⟨Z758,(R Z5027 u107 107),Z758,Z758⟩,⟨Z1787,Z5693,Z1787,Z1787⟩,⟨Z2695,(R Z6534 u28 28),Z2695,Z2695⟩,⟨Z3739,Z7631,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5321 u90 90) u91 91),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z5833 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2965,Z6942,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4420 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1251 57),(R Z5449 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2332,Z6176,Z2332,Z2332⟩,⟨Z3324,Z7173,Z3324,Z3324⟩⟩,⟨⟨Z649,(R (R (R Z4719 u63 63) u117 117) u127 127),Z649,Z649⟩,⟨Z1644,(R Z5573 u117 117),Z1644,Z1644⟩,⟨Z2596,Z6387,Z2596,Z2596⟩,⟨Z3594,Z7458,Z3594,Z3594⟩⟩,⟨⟨Z799,(R Z5195 u90 90),Z799,Z799⟩,⟨Z1826,(R (R Z5721 u107 107) u117 117),Z1826,Z1826⟩,⟨Z2740,Z6588,Z2740,Z2740⟩,⟨Z3784,(R Z7696 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4256 u90 90) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1124,Z1124⟩,⟨(R u57 Z2100 57),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,(R Z6993 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z436,(R Z4516 u106 106),Z436,Z436⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R (R Z5472 u63 63) u91 91) u106 106) u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2422 u63 63),Z6222,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3386,(R Z7253 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z687,(R Z4955 u91 91),Z687,Z687⟩,⟨(R u65 Z1689 65),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z6436,Z2635,Z2635⟩,⟨Z3642,Z7513,Z3642,Z3642⟩⟩,⟨⟨Z864,Z5235,Z864,Z864⟩,⟨Z1871,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z6660,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3840,(R Z7741 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4056,Z7783,(R u1 Z14 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5269 u106 106),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u40 Z1937 40),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6890,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z296,(R Z4319 u91 91),Z296,Z296⟩,⟨(R u71 Z1167 71),(R Z5395 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2209,Z6060,Z2209,Z2209⟩,⟨(R u62 Z3181 62),Z7061,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R (R Z4588 u63 63) u106 106) u127 127),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u126 Z1546 126),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2490,Z6294,Z2490,Z2490⟩,⟨Z3454,Z7300,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z725 7),Z4997,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R (R Z5668 u106 106) u117 117),Z1744,Z1744⟩,⟨(R u56 Z2672 56),Z6502,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3713,(R Z7596 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,(R Z4107 u117 117),Z7832,Z35⟩,⟨Z1049,Z5301,Z1049,Z1049⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2953 121),Z6919,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4383 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),(R Z5423 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2285,(R Z6132 u28 28),Z2285,Z2285⟩,⟨(R u126 Z3210 126),Z7121,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z621,Z4668,Z621,Z621⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5550 u63 63) u106 106) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2547 121),Z6340,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,(R Z7413 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5035 u63 63) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1797,Z5700,Z1797,Z1797⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6548 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3754,(R Z7648 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4216 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5341 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z5839 u117 117),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6959,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4447,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5456 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2344,Z6188,Z2344,Z2344⟩,⟨Z3333,Z7200,Z3333,Z3333⟩⟩,⟨⟨Z653,(R Z4922 u91 91),Z653,Z653⟩,⟨Z1653,(R (R Z5580 u63 63) u127 127),Z1653,Z1653⟩,⟨Z2607,Z6400,Z2607,Z2607⟩,⟨Z3610,Z7466,Z3610,Z3610⟩⟩,⟨⟨Z811,(R Z5206 u90 90),Z811,Z811⟩,⟨(R u40 Z1835 40),Z5730,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2772,Z6600,Z2772,Z2772⟩,⟨Z3805,Z7714,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z247,(R Z4268 u90 90),Z247,Z247⟩,⟨Z1128,(R Z5371 u90 90),Z1128,Z1128⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7002,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z460,Z4527,Z460,Z460⟩,⟨(R Z1469 u30 30),(R (R (R Z5477 u91 91) u107 107) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2429,Z6232,Z2429,Z2429⟩,⟨Z3413,Z7258,Z3413,Z3413⟩⟩,⟨⟨Z699,(R Z4961 u91 91),Z699,Z699⟩,⟨(R u65 Z1700 65),(R (R Z5637 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,Z6444,Z2647,Z2647⟩,⟨Z3651,(R Z7524 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z875 20),Z5245,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1888,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1888,Z1888⟩,⟨(R u56 Z2826 56),Z6672,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3860,(R Z7750 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4068,Z7796,(R u1 Z18 1)⟩,⟨(R u20 Z971 20),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1959,(R Z5789 u107 107),Z1959,Z1959⟩,⟨(R u57 Z2941 57),Z6894,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4332 u91 91) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5401 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,Z6092,Z2244,Z2244⟩,⟨(R u126 Z3198 126),(R Z7072 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z4608 u107 107) u117 117),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1559,(R Z5517 u117 117),Z1559,Z1559⟩,⟨(R Z2504 u104 104),Z6304,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3470,(R Z7322 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z740 71),(R Z5008 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1759 u106 106),(R Z5674 u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6518,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3725,Z7612,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4119 u63 63) u127 127),Z7851,(R u1 Z44 1)⟩,⟨Z1070,(R Z5308 u117 117),Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z6923,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,Z4393,Z334,Z334⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5431 u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6154,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7135 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z628,(R Z4680 u117 117),Z628,Z628⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5558 u63 63) u107 107) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2566,Z6356,Z2566,Z2566⟩,⟨Z3568,Z7437,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5041 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5710 u106 106),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2722,(R Z6558 u28 28),Z2722,Z2722⟩,⟨Z3762,Z7683,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z4228,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R Z1102 u30 30),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z5846 u63 63) u127 127),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u57 Z3020 57),(R Z6972 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4468 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R Z5462 u91 91),Z1355,Z1355⟩,⟨(R u126 Z2377 126),Z6200,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,Z7220,Z3372,Z3372⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4930,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1657,Z5601,Z1657,Z1657⟩,⟨Z2612,(R Z6410 u28 28),Z2612,Z2612⟩,⟨Z3616,Z7486,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),(R Z5211 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1852,Z5738,Z1852,Z1852⟩,⟨(R u62 Z2781 62),Z6628,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3823,Z7727,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4279 u90 90) u107 107),Z269,Z269⟩,⟨(R u7 Z1137 7),(R (R Z5375 u90 90) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2159 u46 46),Z5930,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3117,Z7018,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z477 76),(R Z4539 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1487,(R Z5486 u91 91),Z1487,Z1487⟩,⟨(R (R Z2450 u107 107) u127 127),Z6245,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3422,Z7265,Z3422,Z3422⟩⟩,⟨⟨Z703,Z4971,Z703,Z703⟩,⟨Z1706,(R (R Z5646 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2656,Z6460,Z2656,Z2656⟩,⟨Z3666,Z7561,Z3666,Z3666⟩⟩,⟨⟨Z882,Z5253,Z882,Z882⟩,⟨Z1898,(R (R Z5764 u106 106) u117 117),Z1898,Z1898⟩,⟨(R Z2851 u63 63),Z6698,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3864,(R Z7763 u28 28),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R Z7768 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5261,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z5772 u106 106),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6712,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z289,(R (R Z4300 u90 90) u117 117),Z289,Z289⟩,⟨(R u7 Z1146 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,Z6036,Z2194,Z2194⟩,⟨Z3123,Z7039,Z3123,Z3123⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4555 u106 106) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1498,(R Z5492 u91 91),Z1498,Z1498⟩,⟨(R u40 Z2459 40),Z6268,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3441,Z7288,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),Z4983,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,Z5658,Z1726,Z1726⟩,⟨Z2663,Z6486,Z2663,Z2663⟩,⟨Z3691,(R Z7588 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4084 u106 106),Z7821,(R u65 Z28 65)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z5290,(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R Z1973 u104 104),(R Z5797 u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2946 57),Z6900,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4348 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1191 56),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2253,Z6114,Z2253,Z2253⟩,⟨(R u126 Z3203 126),(R Z7085 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4643,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1581,Z5534,Z1581,Z1581⟩,⟨(R u57 Z2512 57),Z6318,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,(R Z7360 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z749 71),(R Z5019 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u106 106),(R Z5689 u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6527,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3733,Z7627,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4196 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R (R Z5316 u90 90) u91 91),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R (R Z5827 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z6937,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4408 u117 117),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u57 Z1244 57),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2318 u46 46),Z6168,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3321,Z7148,Z3321,Z3321⟩⟩,⟨⟨Z644,Z4704,Z644,Z644⟩,⟨Z1639,(R Z5568 u117 117),Z1639,Z1639⟩,⟨Z2585,Z6374,Z2585,Z2585⟩,⟨Z3589,(R Z7451 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5050 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1821,(R Z5717 u107 107),Z1821,Z1821⟩,⟨Z2732,Z6576,Z2732,Z2732⟩,⟨Z3780,(R Z7690 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4249 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R Z5358 u90 90),Z1116,Z1116⟩,⟨(R u57 Z2086 57),Z5855,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z6985,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4487,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R (R Z5468 u91 91) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2394 126),Z6212,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,Z7246,Z3382,Z3382⟩⟩,⟨⟨Z682,(R (R (R Z4951 u63 63) u90 90) u127 127),Z682,Z682⟩,⟨(R u1 Z1668 1),(R (R (R Z5616 u63 63) u106 106) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2630,Z6424,Z2630,Z2630⟩,⟨Z3635,(R Z7502 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z854 65),Z5227,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1860 68),Z5745,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u62 Z2790 62),Z6646,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3833,(R Z7738 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3879,Z7779,(R u1 Z11 1)⟩,⟨(R u20 Z926 20),Z5266,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u40 Z1925 40),(R Z5777 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6887,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨Z293,(R (R (R Z4311 u63 63) u90 90) u127 127),Z293,Z293⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,Z6048,Z2204,Z2204⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7056,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4583 u106 106),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1536 126),(R (R Z5499 u91 91) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6284,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3447,Z7295,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),Z4991,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,(R (R Z5663 u106 106) u107 107),Z1735,Z1735⟩,⟨(R u56 Z2667 56),(R Z6495 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3708,(R Z7593 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4096,Z7829,(R u65 Z32 65)⟩,⟨Z1032,Z5296,Z1032,Z1032⟩,⟨Z1977,(R Z5802 u107 107),Z1977,Z1977⟩,⟨(R u121 Z2950 121),Z6910,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4368 u63 63) u91 91) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5419 u91 91),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2264 u12 12),Z6126,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3207 126),Z7100,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z609,Z4656,Z609,Z609⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5544 u106 106),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u121 Z2535 121),Z6334,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,Z7400,Z3524,Z3524⟩⟩,⟨⟨Z774,(R (R (R Z5028 u63 63) u107 107) u127 127),Z774,Z774⟩,⟨Z1788,Z5696,Z1788,Z1788⟩,⟨Z2700,(R Z6536 u28 28),Z2700,Z2700⟩,⟨Z3741,(R Z7633 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4208,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1083,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1083,Z1083⟩,⟨(R u71 Z2023 71),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6947,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4423,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R (R Z5450 u91 91) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,Z6178,Z2336,Z2336⟩,⟨Z3327,(R Z7178 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z650,(R (R (R Z4720 u63 63) u117 117) u127 127),Z650,Z650⟩,⟨Z1649,Z5575,Z1649,Z1649⟩,⟨Z2598,Z6390,Z2598,Z2598⟩,⟨Z3595,Z7459,Z3595,Z3595⟩⟩,⟨⟨Z800,(R Z5197 u90 90),Z800,Z800⟩,⟨(R u40 Z1829 40),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2741,Z6590,Z2741,Z2741⟩,⟨Z3789,Z7701,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4260 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,(R (R Z5363 u90 90) u106 106),Z1125,Z1125⟩,⟨(R u57 Z2102 57),(R (R Z5862 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3092 u64 64),(R Z6995 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z440,(R Z4519 u107 107),Z440,Z440⟩,⟨Z1447,(R (R Z5473 u91 91) u107 107),Z1447,Z1447⟩,⟨Z2423,Z6224,Z2423,Z2423⟩,⟨Z3388,(R Z7254 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z689,(R Z4958 u91 91),Z689,Z689⟩,⟨(R u65 Z1692 65),Z5625,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2644,Z6438,Z2644,Z2644⟩,⟨Z3644,Z7518,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z868 20),Z5240,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1873,(R (R Z5752 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u126 Z2818 126),Z6662,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3854,(R Z7744 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4059 u90 90),Z7791,(R u1 Z15 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5272 u106 106),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R Z1949 u46 46),(R (R Z5784 u106 106) u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2938 57),(R Z6891 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z298,(R Z4325 u91 91),Z298,Z298⟩,⟨(R u71 Z1169 71),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,Z6068,Z2210,Z2210⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7064,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z4592 u107 107),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1553,Z5509,Z1553,Z1553⟩,⟨(R Z2501 u104 104),Z6296,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3456,Z7303,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z733 71),(R Z4998 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1750,(R Z5670 u106 106),Z1750,Z1750⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6504,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3715,Z7598,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4108 u117 117),Z7839,(R u1 Z40 1)⟩,⟨Z1051,(R (R Z5302 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5807 u107 107) u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2954 121),Z6920,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4387 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5426 u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u76 Z2286 76),Z6136,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3302 126),Z7124,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z623,(R (R Z4671 u63 63) u127 127),Z623,Z623⟩,⟨Z1606,(R Z5552 u107 107),Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z6342,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,Z7416,Z3563,Z3563⟩⟩,⟨⟨Z782,Z5037,Z782,Z782⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z5701 u63 63) u127 127),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R Z2716 u84 84),(R Z6554 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3756,(R Z7650 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4220 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5343 u90 90) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z5841,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R Z4453 u117 117),Z387,Z387⟩,⟨(R Z1312 u28 28),(R Z5457 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2345,Z6192,Z2345,Z2345⟩,⟨Z3335,Z7203,Z3335,Z3335⟩⟩,⟨⟨Z654,Z4924,Z654,Z654⟩,⟨Z1654,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1654,Z1654⟩,⟨Z2608,Z6404,Z2608,Z2608⟩,⟨Z3613,Z7470,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1846,(R (R Z5731 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6614,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3806,Z7716,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z261,(R Z4272 u90 90),Z261,Z261⟩,⟨Z1129,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1129,Z1129⟩,⟨Z2145,Z5902,Z2145,Z2145⟩,⟨Z3104,Z7005,Z3104,Z3104⟩⟩,⟨⟨(R Z461 u12 12),Z4528,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5480 u63 63) u91 91) u107 107) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2431,Z6236,Z2431,Z2431⟩,⟨Z3415,Z7261,Z3415,Z3415⟩⟩,⟨⟨Z700,(R (R Z4962 u91 91) u117 117),Z700,Z700⟩,⟨(R u65 Z1701 65),Z5638,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2648,Z6448,Z2648,Z2648⟩,⟨Z3661,(R Z7527 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5246 u63 63) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1893,(R (R Z5759 u106 106) u107 107),Z1893,Z1893⟩,⟨(R u56 Z2829 56),Z6690,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3861,(R Z7752 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4075,Z7799,(R u65 Z20 65)⟩,⟨(R u20 Z974 20),(R Z5278 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1960,(R (R Z5792 u107 107) u117 117),Z1960,Z1960⟩,⟨(R u57 Z2942 57),Z6895,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4335 u91 91) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,Z6100,Z2245,Z2245⟩,⟨(R u126 Z3199 126),Z7073,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z4615 u107 107),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1564,(R (R Z5520 u63 63) u127 127),Z1564,Z1564⟩,⟨(R Z2505 u104 104),Z6308,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3471,(R Z7333 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5011 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u106 106),(R (R Z5676 u107 107) u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2680,Z6519,Z2680,Z2680⟩,⟨Z3726,Z7614,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4120 u63 63) u127 127),Z7852,(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),Z5818,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z6925,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4396,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5434 u91 91) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2295,Z6156,Z2295,Z2295⟩,⟨Z3317,Z7138,Z3317,Z3317⟩⟩,⟨⟨Z629,Z4688,Z629,Z629⟩,⟨(R (R Z1630 u30 30) u64 64),Z5559,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2576,Z6358,Z2576,Z2576⟩,⟨Z3569,Z7440,Z3569,Z3569⟩⟩,⟨⟨Z788,(R Z5043 u117 117),Z788,Z788⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5712 u106 106),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2725,(R Z6560 u28 28),Z2725,Z2725⟩,⟨Z3763,Z7684,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z4231,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1103,(R Z5352 u90 90),Z1103,Z1103⟩,⟨(R u56 (R u40 Z2046 40) 56),(R Z5848 u117 117),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u57 Z3021 57),Z6973,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4469,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2382 126),Z6202,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,(R Z7228 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4933 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1658,Z5603,Z1658,Z1658⟩,⟨Z2613,(R Z6411 u28 28),Z2613,Z2613⟩,⟨Z3619,Z7489,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5218 u91 91) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),(R Z5739 u117 117),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6632,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3826,Z7728,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z270,(R Z4284 u90 90),Z270,Z270⟩,⟨(R u7 Z1139 7),(R (R Z5376 u90 90) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2160,Z5947,Z2160,Z2160⟩,⟨Z3118,Z7020,Z3118,Z3118⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4540 u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1490,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1490,Z1490⟩,⟨(R Z2451 u127 127),Z6248,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3424,Z7274,Z3424,Z3424⟩⟩,⟨⟨Z704,(R Z4975 u117 117),Z704,Z704⟩,⟨Z1712,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1712,Z1712⟩,⟨Z2658,Z6468,Z2658,Z2658⟩,⟨Z3668,Z7563,Z3668,Z3668⟩⟩,⟨⟨Z883,(R Z5254 u117 117),Z883,Z883⟩,⟨Z1899,(R Z5766 u106 106),Z1899,Z1899⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6700,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3866,(R Z7764 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,Z7769,(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5262,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R (R (R Z5773 u63 63) u106 106) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6884,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z290,(R Z4307 u90 90),Z290,Z290⟩,⟨(R u7 Z1148 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,Z6040,Z2196,Z2196⟩,⟨Z3124,Z7046,Z3124,Z3124⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4556 u106 106) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1499,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1499,Z1499⟩,⟨Z2461,Z6272,Z2461,Z2461⟩,⟨Z3443,Z7289,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),Z4984,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R Z5659 u117 117),Z1729,Z1729⟩,⟨Z2664,Z6488,Z2664,Z2664⟩,⟨Z3692,(R Z7589 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4087 u107 107),Z7822,(R u65 Z29 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R Z5291 u63 63) u127 127),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R Z1974 u104 104),(R (R Z5798 u107 107) u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2947 57),Z6901,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4356 u91 91) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1193 20),(R (R Z5413 u90 90) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2254,Z6118,Z2254,Z2254⟩,⟨(R u126 Z3204 126),Z7088,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z4645 u63 63) u127 127),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1582,(R Z5538 u117 117),Z1582,Z1582⟩,⟨(R u57 Z2518 57),Z6322,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3509,Z7379,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z5691,Z1765,Z1765⟩,⟨(R u20 Z2686 20),Z6528,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3735,Z7628,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4199,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z5828 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z6939,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4416,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u57 Z1248 57),(R (R Z5444 u91 91) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2320 u46 46),Z6172,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3322,Z7154,Z3322,Z3322⟩⟩,⟨⟨Z646,(R (R Z4707 u63 63) u127 127),Z646,Z646⟩,⟨Z1640,Z5570,Z1640,Z1640⟩,⟨Z2586,Z6380,Z2586,Z2586⟩,⟨Z3591,Z7454,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u40 Z1823 40),(R Z5718 u107 107),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2735,Z6580,Z2735,Z2735⟩,⟨Z3782,(R Z7693 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4251 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R (R Z5359 u90 90) u117 117),Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R (R Z5856 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z6988,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4488,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5469 u91 91) u106 106) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,Z6218,Z2401,Z2401⟩,⟨Z3384,Z7247,Z3384,Z3384⟩⟩,⟨⟨Z683,(R Z4953 u91 91),Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z5618 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6428,Z2632,Z2632⟩,⟨Z3637,Z7503,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z856 65),(R Z5231 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u68 Z1864 68),(R (R Z5746 u63 63) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u62 Z2792 62),Z6648,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3835,(R Z7739 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,Z7780,(R u1 Z12 1)⟩,⟨Z943,(R (R Z5267 u63 63) u127 127),Z943,Z943⟩,⟨(R u40 Z1928 40),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u56 (R u40 Z2890 40) 56),Z6888,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨Z294,(R (R (R Z4312 u63 63) u90 90) u127 127),Z294,Z294⟩,⟨(R u71 Z1163 71),(R Z5390 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2206,Z6052,Z2206,Z2206⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7058 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z4584 u106 106),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u126 Z1541 126),(R (R (R Z5502 u63 63) u91 91) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2481,Z6288,Z2481,Z2481⟩,⟨Z3451,(R Z7297 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z722 7),(R Z4992 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1738,(R Z5665 u106 106),Z1738,Z1738⟩,⟨(R u20 Z2670 20),(R Z6496 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3710,(R Z7594 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4099,Z7830,(R u65 Z33 65)⟩,⟨Z1044,(R (R Z5297 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5803 u107 107) u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2951 121),Z6913,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4375,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5420 u91 91),Z1210,Z1210⟩,⟨(R Z2267 u12 12),Z6128,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3208 126),Z7103,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z615,(R Z4659 u117 117),Z615,Z615⟩,⟨(R Z1603 u127 127),(R (R Z5547 u106 106) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2541 121),Z6336,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,Z7404,Z3528,Z3528⟩⟩,⟨⟨(R Z779 u12 12),Z5031,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1790,(R (R Z5697 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2706,(R Z6538 u28 28),Z2706,Z2706⟩,⟨Z3750,Z7634,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4212,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R (R (R Z5326 u63 63) u90 90) u91 91) u127 127),Z1088,Z1088⟩,⟨(R Z2024 u104 104),(R (R Z5837 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6950,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4431 u106 106),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,Z6180,Z2339,Z2339⟩,⟨Z3328,Z7185,Z3328,Z3328⟩⟩,⟨⟨Z651,(R (R Z4731 u63 63) u127 127),Z651,Z651⟩,⟨Z1650,(R (R Z5576 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2602,Z6392,Z2602,Z2602⟩,⟨Z3596,Z7461,Z3596,Z3596⟩⟩,⟨⟨(R u76 Z803 76),(R Z5201 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u40 Z1830 40),Z5727,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2743,Z6592,Z2743,Z2743⟩,⟨Z3801,Z7704,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,(R Z5366 u90 90),Z1126,Z1126⟩,⟨(R u121 Z2126 121),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6997 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z450,(R Z4520 u107 107),Z450,Z450⟩,⟨Z1461,(R (R Z5474 u91 91) u107 107),Z1461,Z1461⟩,⟨(R Z2425 u63 63),Z6226,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3390,(R Z7255 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z692,(R Z4959 u91 91),Z692,Z692⟩,⟨(R u65 Z1694 65),(R (R Z5631 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z6440,Z2645,Z2645⟩,⟨Z3645,Z7520,Z3645,Z3645⟩⟩,⟨⟨Z869,Z5241,Z869,Z869⟩,⟨Z1879,(R (R Z5754 u106 106) u107 107),Z1879,Z1879⟩,⟨(R (R Z2821 u117 117) u120 120),Z6664,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3858,(R Z7746 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4060 u90 90),Z7792,(R u1 Z16 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5273 u106 106) u117 117),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1955,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),Z1955,Z1955⟩,⟨(R u57 Z2939 57),Z6892,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4327 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),(R Z5397 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z6076,Z2242,Z2242⟩,⟨(R u126 Z3195 126),Z7069,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R Z4595 u107 107),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1554,Z5513,Z1554,Z1554⟩,⟨(R Z2502 u104 104),Z6300,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3458,Z7308,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5001 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1754,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1754,Z1754⟩,⟨(R u56 Z2677 56),Z6508,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3718,Z7603,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4115,Z7842,(R u1 Z41 1)⟩,⟨Z1054,(R Z5303 u117 117),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z6921,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4388 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5427 u91 91) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u76 Z2287 76),Z6142,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3303 126),Z7126,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z625,(R (R Z4672 u63 63) u127 127),Z625,Z625⟩,⟨Z1614,(R (R Z5555 u107 107) u117 117),Z1614,Z1614⟩,⟨Z2560,Z6348,Z2560,Z2560⟩,⟨Z3564,Z7419,Z3564,Z3564⟩⟩,⟨⟨(R Z783 u12 12),(R Z5038 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1814 u67 67),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6555 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3757,Z7656,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4223,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5346 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 Z2041 40),(R (R Z5842 u63 63) u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6967,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4464,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5459 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2346,(R Z6194 u28 28),Z2346,Z2346⟩,⟨Z3337,(R Z7205 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z657,(R Z4927 u106 106),Z657,Z657⟩,⟨Z1655,(R (R Z5586 u63 63) u127 127),Z1655,Z1655⟩,⟨Z2610,Z6408,Z2610,Z2610⟩,⟨Z3614,Z7472,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z823 1),(R Z5209 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1847,(R Z5734 u117 117),Z1847,Z1847⟩,⟨(R u62 Z2777 62),Z6618,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3809,Z7717,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4275 u90 90) u106 106),Z267,Z267⟩,⟨(R u7 Z1132 7),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z5910,Z2151,Z2151⟩,⟨Z3114,Z7012,Z3114,Z3114⟩⟩,⟨⟨(R Z462 u12 12),Z4531,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1472 u30 30),(R Z5483 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6240,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3417,Z7262,Z3417,Z3417⟩⟩,⟨⟨Z701,(R (R (R Z4965 u63 63) u91 91) u127 127),Z701,Z701⟩,⟨(R u65 Z1703 65),(R (R Z5642 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z6452,Z2649,Z2649⟩,⟨Z3663,(R Z7529 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z879 20),Z5247,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1894,(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),Z1894,Z1894⟩,⟨(R u56 Z2832 56),Z6692,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3862,(R Z7753 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4076,Z7801,(R u65 Z21 65)⟩,⟨(R u20 Z977 20),(R Z5283 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1968,(R Z5794 u107 107),Z1968,Z1968⟩,⟨(R u57 Z2943 57),Z6897,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4336 u91 91) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1177,(R (R Z5404 u90 90) u117 117),Z1177,Z1177⟩,⟨Z2247,Z6104,Z2247,Z2247⟩,⟨(R u126 Z3200 126),Z7075,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1565,Z5521,Z1565,Z1565⟩,⟨(R Z2506 u104 104),(R Z6310 u28 28),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3472,Z7342,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5012 u106 106) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1761,(R Z5678 u107 107),Z1761,Z1761⟩,⟨(R u20 Z2681 20),Z6520,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3727,Z7615,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4191 u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1073 u117 117),(R (R Z5312 u63 63) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1996 7),(R Z5819 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),Z6928,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4399,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z5436 u91 91),Z1235,Z1235⟩,⟨Z2310,Z6160,Z2310,Z2310⟩,⟨Z3318,Z7141,Z3318,Z3318⟩⟩,⟨⟨Z631,(R (R Z4689 u63 63) u127 127),Z631,Z631⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5562 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2579,Z6360,Z2579,Z2579⟩,⟨Z3570,Z7443,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z790 76),Z5045,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1818,(R (R Z5713 u106 106) u117 117),Z1818,Z1818⟩,⟨Z2726,(R Z6562 u28 28),Z2726,Z2726⟩,⟨Z3775,Z7686,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4240 u117 117),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1105,(R (R Z5353 u90 90) u106 106),Z1105,Z1105⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u57 Z3022 57),Z6974,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4471,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1360,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1360,Z1360⟩,⟨(R u126 Z2384 126),Z6204,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3375,Z7235,Z3375,Z3375⟩⟩,⟨⟨Z679,Z4935,Z679,Z679⟩,⟨Z1659,Z5606,Z1659,Z1659⟩,⟨Z2619,(R Z6412 u28 28),Z2619,Z2619⟩,⟨Z3620,(R Z7491 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u68 Z1854 68),Z5741,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6638,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3827,Z7729,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z271,(R Z4288 u90 90),Z271,Z271⟩,⟨(R u7 Z1141 7),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2161 u46 46),Z5950,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3119,Z7036,Z3119,Z3119⟩⟩,⟨⟨Z493,Z4547,Z493,Z493⟩,⟨Z1495,(R Z5488 u91 91),Z1495,Z1495⟩,⟨(R (R Z2452 u107 107) u127 127),Z6252,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3425,Z7276,Z3425,Z3425⟩⟩,⟨⟨Z705,(R (R Z4978 u63 63) u127 127),Z705,Z705⟩,⟨Z1720,(R (R Z5652 u63 63) u127 127),Z1720,Z1720⟩,⟨Z2660,Z6472,Z2660,Z2660⟩,⟨Z3677,(R Z7568 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z897,(R (R Z5257 u63 63) u127 127),Z897,Z897⟩,⟨Z1902,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1902,Z1902⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6702,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3868,(R Z7765 u28 28),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,Z7772,(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5263,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R Z5774 u106 106),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6885,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨Z291,(R Z4308 u90 90),Z291,Z291⟩,⟨(R u7 Z1149 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,Z6044,Z2198,Z2198⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7049,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z519,(R Z4564 u106 106),Z519,Z519⟩,⟨(R u126 Z1530 126),(R (R Z5495 u91 91) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u40 Z2463 40),Z6280,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3445,Z7292,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),Z4986,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,Z5661,Z1732,Z1732⟩,⟨Z2665,Z6492,Z2665,Z2665⟩,⟨Z3696,(R Z7590 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4088 u107 107),Z7827,(R u65 Z30 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),Z5292,(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1975,(R Z5800 u107 107),Z1975,Z1975⟩,⟨(R u57 Z2948 57),Z6902,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4363 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2256,Z6120,Z2256,Z2256⟩,⟨(R u126 Z3205 126),Z7091,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4647 u63 63) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1600 u91 91),(R (R Z5541 u63 63) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2524 57),Z6324,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3512,Z7396,Z3512,Z3512⟩⟩,⟨⟨Z754,(R Z5022 u107 107),Z754,Z754⟩,⟨Z1773,(R (R Z5692 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2694,Z6532,Z2694,Z2694⟩,⟨Z3737,Z7630,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4200,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R (R Z5320 u90 90) u91 91),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R (R Z5831 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2964 121),Z6940,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4419 u63 63) u127 127),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u57 Z1250 57),(R Z5446 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2323,Z6174,Z2323,Z2323⟩,⟨Z3323,Z7171,Z3323,Z3323⟩⟩,⟨⟨Z647,(R (R Z4708 u63 63) u127 127),Z647,Z647⟩,⟨Z1643,(R (R Z5571 u63 63) u127 127),Z1643,Z1643⟩,⟨Z2589,Z6386,Z2589,Z2589⟩,⟨Z3593,Z7457,Z3593,Z3593⟩⟩,⟨⟨Z798,(R (R Z5056 u63 63) u127 127),Z798,Z798⟩,⟨(R u40 Z1824 40),(R Z5720 u107 107),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2738,Z6586,Z2738,Z2738⟩,⟨Z3783,(R Z7695 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4252 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,(R Z5361 u90 90),Z1123,Z1123⟩,⟨(R u57 Z2095 57),(R Z5858 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6991,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4511 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),(R (R Z5471 u91 91) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2402,Z6220,Z2402,Z2402⟩,⟨Z3385,(R Z7249 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z686,(R Z4954 u91 91),Z686,Z686⟩,⟨(R u1 Z1674 1),(R Z5623 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2634,Z6434,Z2634,Z2634⟩,⟨Z3641,(R Z7512 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z859,(R (R Z5234 u63 63) u127 127),Z859,Z859⟩,⟨(R Z1865 u104 104),(R Z5748 u117 117),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u126 Z2815 126),Z6652,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3837,(R Z7740 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4055,Z7781,(R u1 Z13 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5268 u106 106) u107 107),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1931,(R (R Z5779 u106 106) u117 117),Z1931,Z1931⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6889,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨Z295,(R Z4316 u91 91),Z295,Z295⟩,⟨(R u71 Z1165 71),(R (R Z5393 u90 90) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z6056,Z2207,Z2207⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7059,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2484,Z6292,Z2484,Z2484⟩,⟨Z3452,Z7298,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),(R Z4993 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R Z5666 u106 106),Z1741,Z1741⟩,⟨(R u56 Z2671 56),Z6500,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3712,(R Z7595 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4100,Z7831,(R (R u65 Z34 65) u67 67)⟩,⟨Z1046,(R Z5299 u117 117),Z1046,Z1046⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5805 u107 107),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2952 121),Z6918,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4380,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R (R Z5422 u91 91) u107 107),Z1222,Z1222⟩,⟨(R Z2268 u12 12),(R Z6130 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 Z3209 126),Z7116,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z620,(R Z4660 u117 117),Z620,Z620⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5549 u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2542 121),Z6338,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,Z7407,Z3531,Z3531⟩⟩,⟨⟨(R Z780 u12 12),(R Z5032 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1791,(R Z5698 u117 117),Z1791,Z1791⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6542 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3752,(R Z7646 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4215 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1095,Z1095⟩,⟨(R u40 Z2031 40),Z5838,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6955,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4435 u107 107),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5455 u91 91) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2342,Z6184,Z2342,Z2342⟩,⟨Z3331,Z7198,Z3331,Z3331⟩⟩,⟨⟨Z652,(R (R Z4732 u63 63) u127 127),Z652,Z652⟩,⟨Z1651,(R Z5577 u117 117),Z1651,Z1651⟩,⟨Z2605,Z6394,Z2605,Z2605⟩,⟨Z3606,Z7464,Z3606,Z3606⟩⟩,⟨⟨Z808,(R (R Z5204 u90 90) u117 117),Z808,Z808⟩,⟨Z1832,(R Z5728 u117 117),Z1832,Z1832⟩,⟨Z2744,Z6596,Z2744,Z2744⟩,⟨Z3803,Z7708,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4267 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,(R (R Z5369 u90 90) u117 117),Z1127,Z1127⟩,⟨(R u121 Z2128 121),(R (R Z5868 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6999 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z459,Z4524,Z459,Z459⟩,⟨Z1464,(R (R Z5475 u91 91) u107 107),Z1464,Z1464⟩,⟨(R Z2426 u63 63),Z6228,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3412,(R Z7256 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z695,(R Z4960 u91 91),Z695,Z695⟩,⟨(R u65 Z1698 65),Z5636,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z6443,Z2646,Z2646⟩,⟨Z3647,(R Z7522 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z873,(R Z5243 u117 117),Z873,Z873⟩,⟨Z1885,(R (R Z5755 u106 106) u107 107),Z1885,Z1885⟩,⟨Z2825,Z6668,Z2825,Z2825⟩,⟨Z3859,(R Z7747 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4064 u91 91),Z7793,(R u1 Z17 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5275 u106 106),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1957,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z6893,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4328 u91 91),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1172 71),(R (R Z5399 u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,Z6080,Z2243,Z2243⟩,⟨(R u126 Z3197 126),Z7070,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4596 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1558,Z5516,Z1558,Z1558⟩,⟨Z2503,Z6302,Z2503,Z2503⟩,⟨Z3469,Z7309,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z739 71),Z5004,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,(R Z5673 u107 107),Z1757,Z1757⟩,⟨(R u56 Z2678 56),Z6512,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3719,Z7604,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4116,Z7849,(R u1 Z42 1)⟩,⟨Z1060,(R (R Z5306 u63 63) u127 127),Z1060,Z1060⟩,⟨(R u7 Z1992 7),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z6922 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4392,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5430 u63 63) u91 91) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u76 Z2288 76),Z6148,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3306 126),(R Z7129 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z626,(R Z4679 u117 117),Z626,Z626⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5557 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2563,Z6352,Z2563,Z2563⟩,⟨Z3566,(R Z7424 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z784 u12 12),Z5040,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5707 u63 63) u127 127),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6556 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3760,Z7671,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4224,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R Z1101 u30 30),(R Z5347 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5843 u117 117),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3018,Z6969,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4467 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1353,(R (R Z5460 u91 91) u117 117),Z1353,Z1353⟩,⟨Z2347,(R Z6196 u28 28),Z2347,Z2347⟩,⟨Z3341,(R Z7217 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z663,Z4929,Z663,Z663⟩,⟨Z1656,(R (R Z5597 u63 63) u127 127),Z1656,Z1656⟩,⟨Z2611,(R Z6409 u28 28),Z2611,Z2611⟩,⟨Z3615,Z7484,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),(R Z5210 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R (R Z5737 u63 63) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u62 Z2780 62),Z6622,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3820,Z7722,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4276 u90 90) u106 106),Z268,Z268⟩,⟨(R u7 Z1135 7),(R (R Z5374 u90 90) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u46 46),Z5918,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3115,Z7014,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z467 76),(R Z4537 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1485,(R (R Z5484 u91 91) u117 117),Z1485,Z1485⟩,⟨(R Z2449 u107 107),Z6244,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3420,Z7263,Z3420,Z3420⟩⟩,⟨⟨Z702,Z4968,Z702,Z702⟩,⟨(R u65 Z1704 65),(R Z5643 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,(R Z6456 u28 28),Z2651,Z2651⟩,⟨Z3665,Z7544,Z3665,Z3665⟩⟩,⟨⟨Z881,(R Z5249 u107 107),Z881,Z881⟩,⟨Z1895,(R Z5761 u106 106),Z1895,Z1895⟩,⟨Z2837,Z6694,Z2837,Z2837⟩,⟨Z3863,(R Z7757 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4079,Z7813,(R u65 Z22 65)⟩,⟨(R u20 Z983 20),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1971 u104 104),(R (R (R Z5795 u63 63) u107 107) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2944 57),Z6898,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4340 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R Z5406 u90 90),Z1182,Z1182⟩,⟨Z2248,Z6108,Z2248,Z2248⟩,⟨(R u126 Z3201 126),Z7076,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z4624,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1574,Z5527,Z1574,Z1574⟩,⟨Z2507,(R Z6312 u28 28),Z2507,Z2507⟩,⟨Z3475,Z7349,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z746 71),(R Z5014 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u106 106),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2683 56),Z6524,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3729,Z7621,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4192 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1074 u117 117),(R (R Z5314 u90 90) u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z5822 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z6933,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4400,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u57 Z1239 57),(R Z5437 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,Z6162,Z2313,Z2313⟩,⟨Z3319,Z7143,Z3319,Z3319⟩⟩,⟨⟨Z632,(R (R Z4691 u63 63) u127 127),Z632,Z632⟩,⟨Z1637,(R (R Z5565 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2581,(R Z6362 u28 28),Z2581,Z2581⟩,⟨Z3572,(R Z7446 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5046 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u40 Z1819 40),(R Z5715 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2729,(R Z6566 u28 28),Z2729,Z2729⟩,⟨Z3776,(R Z7688 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z194,Z4247,Z194,Z194⟩,⟨Z1108,(R (R Z5354 u90 90) u107 107),Z1108,Z1108⟩,⟨(R u40 Z2052 40),(R (R Z5852 u63 63) u127 127),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z3032 57),(R Z6982 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4476 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1361,(R (R Z5465 u91 91) u106 106),Z1361,Z1361⟩,⟨(R u126 Z2388 126),Z6206,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,(R Z7238 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z680,(R (R Z4936 u63 63) u127 127),Z680,Z680⟩,⟨(R u1 Z1663 1),(R (R Z5607 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6416,Z2620,Z2620⟩,⟨Z3632,Z7497,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z849 65),Z5222,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1858,(R (R Z5742 u63 63) u127 127),Z1858,Z1858⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6642,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3829,(R Z7734 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z287,(R Z4291 u90 90),Z287,Z287⟩,⟨(R u7 Z1143 7),(R (R Z5380 u90 90) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2162 u46 46),Z6031,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3120,Z7037,Z3120,Z3120⟩⟩,⟨⟨Z512,Z4548,Z512,Z512⟩,⟨Z1496,(R Z5489 u91 91),Z1496,Z1496⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6256 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3427,Z7277,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),Z4979,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R Z5653 u106 106),Z1723,Z1723⟩,⟨Z2661,Z6480,Z2661,Z2661⟩,⟨Z3689,(R Z7578 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z909,(R Z5258 u106 106),Z909,Z909⟩,⟨Z1919,(R Z5768 u106 106),Z1919,Z1919⟩,⟨(R (R Z2874 u117 117) u120 120),Z6708,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3873,(R Z7766 u28 28),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31372 ok31372)
