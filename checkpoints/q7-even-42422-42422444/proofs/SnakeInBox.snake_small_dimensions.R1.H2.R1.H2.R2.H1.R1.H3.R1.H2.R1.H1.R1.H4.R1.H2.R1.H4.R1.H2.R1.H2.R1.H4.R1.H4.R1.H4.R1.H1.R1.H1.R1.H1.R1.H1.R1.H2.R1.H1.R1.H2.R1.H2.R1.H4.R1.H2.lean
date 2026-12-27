import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s30505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 8043555121041219354652) (lf 15235080355) (lf 15235080355)) (node (lf 15638143113) (lf 981890278997311552) (lf 15638143113) (lf 15638143113)) (node (lf 7449960551) (lf 7305577262904345001996) (lf 7449960551) (lf 7449960551))) (node (node (lf 1663115) (lf 85769020735499) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 1008900880973873196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 9150593986731289870426) (lf 16040714443) (lf 16040714443)) (node (lf 136904835801273) (lf 6272631660065350516762) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3422724115) (lf 9328820278) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 918839882200645684) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 134702523777060) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 1044936280029069354) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539944263818) (lf 119856096297044) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526449) (lf 125351037141046) (lf 12953526449) (lf 12953526449)) (node (lf 13134604255219359170596) (lf 7010393326728413020168) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3440961))) (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 1035913683047727132) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 1035940071327055948) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 202317119488048) (lf 828752500785184780) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 6346382602072256233604) (lf 94567328825388) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 8043699245025388494892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 1117019159479009382) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 7305658340891777351716) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122309) (lf 136347495350283) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576050203) (lf 119852807913524) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 1103492970520854566) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195163) (lf 1044943977549987910) (lf 3195163) (lf 3195163))) (node (node (lf 10537312397) (lf 123154631229526) (lf 10537312397) (lf 10537312397)) (node (lf 14161633475) (lf 1035951066443415606) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 6493992579054663139336) (lf 56631493189671) (lf 56631493189671)) (lf 3162443))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 2617548809) (lf 1008892084881113116) (lf 2617548809) (lf 2617548809)) (node (lf 114912724082829) (lf 7114244180) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 7453376395475658784780) (lf 2007267) (lf 2007267))) (node (node (lf 1302673) (lf 112159246352436) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 1116987273641639980) (lf 16040468655) (lf 16040468655)) (node (lf 65427317923927) (lf 1103492968507588616) (lf 65427317923927) (lf 65427317923927)) (node (lf 140753998954686) (lf 7231979450987862016036) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 10134659209) (lf 1116994971229945914) (lf 10134659209) (lf 10134659209)) (node (lf 12685107373) (lf 1026943867054456884) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018385) (lf 1103489672657010736) (lf 53332690018385) (lf 53332690018385)) (lf 3162411)) (node (node (lf 12819095707) (lf 1117012563684425818) (lf 12819095707) (lf 12819095707)) (node (lf 15369609413) (lf 102261695610938) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394278) (lf 8560036922513145774088) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490133))) (node (node (node (lf 319495) (lf 85771235524636) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 837764092583641132) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1008926169741606998) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 6125057705276382412822) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 7113965579) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 105557411676212) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549304248486510676) (lf 1103509461987557396) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3449251) (lf 909828290939273254) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 1116998270033264704) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 918839882200645686) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 134706147819630) (lf 6913040483) (lf 6913040483)) (lf 3522869)) (node (node (lf 15101075613) (lf 125353654567012) (lf 15101075613) (lf 15101075613)) (node (lf 15637995717) (lf 8486421113790339317824) (lf 15637995717) (lf 15637995717)) (node (lf 136904835916005) (lf 1071957875511640072) (lf 136904835916005) (lf 136904835916005)) (lf 3244383)))) (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 3557072931) (lf 85765531271196) (lf 3557072931) (lf 3557072931)) (node (lf 1044953874766020744) (lf 9150593972437638709312) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16040911055) (lf 8191020978444014092300) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143932933) (lf 1116978478823964700) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390292645) (lf 8264979109117012951084) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1035947768177016922) (lf 1712209) (lf 1712209)) (node (lf 9187586568371679461560) (lf 7010510430214329516058) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013707411) (lf 119855827861558) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 1008911876090232884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999920078253801626) (lf 1103500666968145956) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178773) (lf 999900284157935664) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 123154631229524) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 119852807929910) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 6493920521460625080328) (lf 125909316706469) (lf 125909316706469)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 9150422815860589019164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 9150566957436944203852) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 7010510422517748121612) (lf 1007735) (lf 1007735))) (node (node (lf 7527046286980775231620) (lf 1035922479140667403) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 9150503889449974857772) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 1103464381204840456) (lf 6107586579) (lf 6107586579)) (node (lf 1153055660864929980) (lf 8560036937906308562980) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10537312403) (lf 918836583665713163) (lf 10537312403) (lf 10537312403)) (node (lf 11585104749883086422042) (lf 7114227764) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913153249393756520526) (lf 1103512761730449446) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3375389) (lf 999913478834339920) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 9329000534) (lf 1302559) (lf 1302559)) (node (lf 46734412128323) (lf 125351439925302) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563847118798886) (lf 7969732104954111623176) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375437))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 7046750217) (lf 981870487788011548) (lf 7046750217) (lf 7046750217)) (node (lf 130305886871693) (lf 119853881704532) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023635) (lf 6125057704176870785044) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 9060401204) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 981879283881033772) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470535) (lf 1103503963624030216) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105569) (lf 6494019617145101828134) (lf 2105569) (lf 2105569))) (node (node (lf 1777815) (lf 105562176651328) (lf 1777815) (lf 1777815)) (node (lf 12684992669) (lf 1035953265466703924) (lf 12684992669) (lf 12684992669)) (node (lf 193520556769360) (lf 936845487771353136) (lf 193520556769360) (lf 193520556769360)) (lf 3309867)) (node (node (lf 14966841503) (lf 1035951066443415563) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878448541828) (lf 981886980462428218) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 7305676339897124077576) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178841))) (node (node (node (lf 1368199) (lf 864776899422322716) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 94563771777068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 1026943867054456918) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 828753600967917590) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 136347495333899) (lf 1187981) (lf 1187981)) (node (lf 864788446912544912) (lf 119852807667764) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1843417) (lf 101165137092630) (lf 1843417) (lf 1843417)) (node (lf 3383707) (lf 1044936279760633894) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 1026932871938015243) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 1026926274868150326) (lf 1581121) (lf 1581121)) (node (lf 7181459523) (lf 1103496271203270726) (lf 7181459523) (lf 7181459523)) (lf 3522871)) (node (node (lf 15101075601) (lf 126450951569419) (lf 15101075601) (lf 15101075601)) (node (lf 14027382921) (lf 1008911876090396736) (lf 14027382921) (lf 14027382921)) (node (lf 136355080093924) (lf 8560181037701221892104) (lf 136355080093924) (lf 136355080093924)) (lf 3408225)))) (node (node (node (node (lf 548899) (lf 3506539) (lf 548899) (lf 548899)) (node (lf 3557138469) (lf 837755296490635292) (lf 3557138469) (lf 3557138469)) (node (lf 58829979607107) (lf 1035933474525855808) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449944113) (lf 6051225687487578062860) (lf 7449944113) (lf 7449944113))) (node (node (lf 81000834017446539126980612) (lf 94567328563244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 864785692092792876) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396644407632502292496) (lf 1026943867457142880) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007675) (lf 7453250302382673575962) (lf 1007675) (lf 1007675))) (node (node (lf 12013756563) (lf 123151745204235) (lf 12013756563) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 1116998268757737524) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832853197) (lf 792724801734443046) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 7674755358550294872112) (lf 3326229) (lf 3326229))) (node (node (lf 156132597465100) (lf 126450682986507) (lf 156132597465100) (lf 156132597465100)) (node (lf 5033746499) (lf 7114244150) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229092) (lf 828744803935240200) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260741))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 9150449837458353291292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 1026932872340865100) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007715) (lf 7453250294686092181516) (lf 1007715) (lf 1007715))) (node (node (lf 647185) (lf 1116987274916986924) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 1026915279752036396) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 747672312786239496) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248936127) (lf 7010555471708161441828) (lf 17248936127) (lf 17248936127))) (node (node (lf 47832446984211) (lf 981886979388424203) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015911211163) (lf 125351037157428) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 1103490771766001706) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490077) (lf 8781623065464292442182) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 1008926172627337306) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021381) (lf 136347495776310) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777095) (lf 6494001586253917896712) (lf 131407277777095) (lf 131407277777095)) (lf 3490125))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 7046832137) (lf 9150593952646429409308) (lf 7046832137) (lf 7046832137)) (node (lf 130305886822541) (lf 123152416637012) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 828753600833699860) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 119852807651339) (lf 1695879) (lf 1695879)) (node (lf 3288719405) (lf 1008900881645305900) (lf 3288719405) (lf 3288719405)) (node (lf 103367511405016791359471638) (lf 1103466580496564236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248821441) (lf 7305703377987562766374) (lf 17248821441) (lf 17248821441))) (node (node (lf 1515669) (lf 1008911878707740736) (lf 1515669) (lf 1515669)) (node (lf 34638576148511) (lf 1117019159478976564) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321433) (lf 1103512762401538096) (lf 15101321433) (lf 15101321433)) (lf 3457325)) (node (node (lf 1581215) (lf 1117015860944044039) (lf 1581215) (lf 1581215)) (node (lf 12027736550504384708614) (lf 1008908578226700346) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274597) (lf 7453277314084833198088) (lf 7047274597) (lf 7047274597)) (lf 3359067))) (node (node (node (lf 1138699) (lf 85767544340491) (lf 1138699) (lf 1138699)) (node (lf 837765199679471754) (lf 1035922479140732972) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731143) (lf 1035953265466703958) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 7010555464011580047382) (lf 2040055) (lf 2040055))) (node (node (lf 11879456905) (lf 105562176487478) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 136347495350324) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 765696607303057434) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 7674755353052736733222) (lf 3260681) (lf 3260681))) (node (node (lf 120407194837147) (lf 1117004866834595916) (lf 120407194837147) (lf 120407194837147)) (node (lf 21475369008) (lf 112155958018102) (lf 21475369008) (lf 21475369008)) (node (lf 15369789603) (lf 1103509466014089296) (lf 15369789603) (lf 15369789603)) (lf 3473723)) (node (node (lf 2885984291) (lf 1117019159478976523) (lf 2885984291) (lf 2885984291)) (node (lf 14564335813) (lf 1116998268757901376) (lf 14564335813) (lf 14564335813)) (node (lf 13355992209000575549482) (lf 5682263784414951669772) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 85767678771228) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 1008918473160163404) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317522337840) (lf 828747003226963980) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 95118293049477) (lf 918828887084204043) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 8486367059599694495788) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432081) (lf 1117015860944126048) (lf 14027432081) (lf 14027432081)) (node (lf 2105565) (lf 999900282681540634) (lf 2105565) (lf 2105565))) (node (node (lf 29139004465171) (lf 126453166161974) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503480342) (lf 1035940071326974004) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832738461) (lf 134702523793446) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 999903583229689918) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 136348502523988) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1035947767908483126) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 6125012661583527231496) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 126455045701766) (lf 85767679016988) (lf 126455045701766) (lf 126455045701766)) (node (lf 1495239061920055308) (lf 1117004865827848268) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811059) (lf 891813890684928012) (lf 811059) (lf 811059))) (node (node (lf 647215) (lf 102263909990452) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1008900880974135340) (lf 7449468967) (lf 7449468967)) (node (lf 102762974708232082422267924) (lf 101164197568520) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577716415) (lf 8191147092427720228900) (lf 16577716415) (lf 16577716415))) (node (node (lf 10256777044239291965446) (lf 1035930175722176523) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855787295844155546) (lf 1026940568519524404) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070927) (lf 134702523875376) (lf 14967070927) (lf 14967070927)) (lf 3227943)) (node (node (lf 1302679) (lf 119853881704459) (lf 1302679) (lf 1302679)) (node (lf 11953940565911115702276) (lf 918836585679126586) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 131407143526599) (lf 7453232278088559411208) (lf 131407143526599) (lf 131407143526599)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 136348770959367) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 1035913683316555804) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898132620) (lf 1117018059967332436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958565) (lf 7674755343157132083220) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 126450682724363) (lf 1187857) (lf 1187857)) (node (lf 401453) (lf 9150611975841031946284) (lf 401453) (lf 401453)) (node (lf 66526963769431) (lf 1103512759985618956) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260675) (lf 8781442903887011250214) (lf 3260675) (lf 3260675))) (node (node (lf 1777801) (lf 105562176831552) (lf 1777801) (lf 1777801)) (node (lf 106115691405487) (lf 981886979388424246) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101272273) (lf 114361558327376) (lf 15101272273) (lf 15101272273)) (lf 3391797)) (node (node (lf 1581213) (lf 1035953267681312868) (lf 1581213) (lf 1581213)) (node (lf 15503843527) (lf 1035930175990972474) (lf 15503843527) (lf 15503843527)) (node (lf 8121032805) (lf 891813890416492552) (lf 8121032805) (lf 8121032805)) (lf 3490139))) (node (node (node (lf 614411) (lf 981870490002604060) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 918828887084285996) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 1117019159478976598) (lf 14966989007) (lf 14966989007)) (node (lf 13872496543863466164312) (lf 999900282413105174) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14027202705) (lf 112155286749195) (lf 14027202705) (lf 14027202705)) (node (lf 3691405347) (lf 1026922976333217844) (lf 3691405347) (lf 3691405347)) (node (lf 12765696389844702937114) (lf 999883787524096026) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244301) (lf 7010555475006696325162) (lf 3244301) (lf 3244301))) (node (node (lf 120409073901723) (lf 5772050443) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575601) (lf 1117004865827602486) (lf 12953575601) (lf 12953575601)) (node (lf 1876069) (lf 1103509466953613406) (lf 1876069) (lf 1876069)) (lf 3309887)) (node (node (lf 12013838499) (lf 136348770959466) (lf 12013838499) (lf 12013838499)) (node (lf 14564237449) (lf 105560230510656) (lf 14564237449) (lf 14564237449)) (node (lf 15906676909) (lf 6493920523659648335884) (lf 15906676909) (lf 15906676909)) (lf 3424613))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 8412490002516081475612) (lf 12013887651) (lf 12013887651)) (node (lf 972891882010476680) (lf 9150566950839874437184) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7449960495) (lf 7453151215494289850380) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 85771235967004) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458380) (lf 1026915279751790636) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972615) (lf 8486529214475047567450) (lf 14966972615) (lf 14966972615)) (node (lf 9445854497302812360920) (lf 6493992588950267789338) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1812127763) (lf 9060401206) (lf 1812127763) (lf 1812127763)) (node (lf 102266595197074) (lf 105558753935412) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610245001371) (lf 1103489671851704356) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 8781541985277836836906) (lf 3260687) (lf 3260687))) (node (node (lf 8043618171440365453450) (lf 123151745449991) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197695665) (lf 126450682986550) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604253569890156580) (lf 7969624018563054534664) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473729))) (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 85769020948508) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300426) (lf 112157300277324) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958563) (lf 7010501415318493364236) (lf 958563) (lf 958563))) (node (node (lf 7526974222789667537028) (lf 981879282806915083) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 8265060173910305767468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 16443179131) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 7453232293481722200100) (lf 1941725) (lf 1941725))) (node (node (lf 10182836931262867980292) (lf 136348770959414) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11585104751532957909034) (lf 123151745450036) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034719) (lf 1103496269055787046) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244315) (lf 1071965575314260038) (lf 3244315) (lf 3244315))) (node (node (lf 12684861581) (lf 125353386082390) (lf 12684861581) (lf 12684861581)) (node (lf 15235375299) (lf 123152416636982) (lf 15235375299) (lf 15235375299)) (node (lf 65428391780423) (lf 828752500516749320) (lf 65428391780423) (lf 65428391780423)) (lf 3195211))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 7046750245) (lf 1026906483659030556) (lf 7046750245) (lf 7046750245)) (node (lf 130305886871749) (lf 136347495612500) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007251) (lf 7969903243938975268876) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 112155286732811) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 8265123224305089069100) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 1103496267042521096) (lf 52232775720983) (lf 52232775720983)) (node (lf 140753462083774) (lf 7674755351953225105444) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 12416376981) (lf 1116994970222805003) (lf 12416376981) (lf 12416376981)) (node (lf 12685107357) (lf 1035951066443415604) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401457315920) (lf 1103490772168654896) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195179)) (node (node (lf 14966579355) (lf 1026943869403299936) (lf 14966579355) (lf 14966579355)) (node (lf 13758931077) (lf 1116994970223018042) (lf 13758931077) (lf 13758931077)) (node (lf 8781695141208057757862) (lf 8781397851398063046664) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539285))) (node (node (node (lf 581639) (lf 85770967105564) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 864785690750517292) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 1035947767908483158) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 6493992586751244533782) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 9329000500) (lf 5435957257) (lf 5435957257)) (node (lf 864788446912544912) (lf 112155286749236) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1549304248956297302) (lf 747680009770287126) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3482023) (lf 936849888703545382) (lf 3482023) (lf 3482023))) (node (node (lf 32437673631771) (lf 981896878013235276) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 105558753935414) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 1103496271069052996) (lf 7181475939) (lf 7181475939)) (lf 3359031)) (node (node (lf 1581201) (lf 1117018060974129252) (lf 1581201) (lf 1581201)) (node (lf 13356277897) (lf 918839884214009920) (lf 13356277897) (lf 13356277897)) (node (lf 15638257893) (lf 7305766411889671651336) (lf 15638257893) (lf 15638257893)) (lf 3277151)))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 6778298403) (lf 85767678754844) (lf 6778298403) (lf 6778298403)) (node (lf 1044953874766004360) (lf 8486529200181396406336) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16040911023) (lf 8559955859918876213260) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217805837) (lf 94561490010123) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 837764095804915756) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223439) (lf 9150621008329054142554) (lf 6510223439) (lf 6510223439)) (node (lf 9445854496202495295672) (lf 7305658335394219212826) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14161191059) (lf 119852807667723) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461588500) (lf 1026926274868150324) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 990912328639266970) (lf 1103503965503078436) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195157) (lf 1044936280431722544) (lf 3195157) (lf 3195157))) (node (node (lf 156132597514260) (lf 125353386082388) (lf 156132597514260) (lf 156132597514260)) (node (lf 4765294659) (lf 123151745466422) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 6051207670890045292552) (lf 130307766132901) (lf 130307766132901)) (lf 3178821))) (node (node (node (lf 1597579) (lf 3391859) (lf 1597579) (lf 1597579)) (node (lf 125355869642884) (lf 8412580074508629049372) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 1008918473831350348) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 7305658327697637818380) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 94565113888779) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 94563772039212) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 675614719150833672) (lf 14698569923) (lf 14698569923)) (node (lf 17249001695) (lf 6494019616045590200356) (lf 17249001695) (lf 17249001695))) (node (node (lf 10537312389) (lf 918836587893719098) (lf 10537312389) (lf 10537312389)) (node (lf 105016045559979) (lf 136347495596084) (lf 105016045559979) (lf 105016045559979)) (node (lf 105784551419033653416149022) (lf 1103478677137915946) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391773) (lf 1044953873154637912) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 136348502523990) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150531) (lf 1117018059967332406) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214755541699262988326) (lf 8191093033839028895752) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391821))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 3288637449) (lf 9150566931048665137180) (lf 3288637449) (lf 3288637449)) (node (lf 114912724033677) (lf 1117012562409111636) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 6493992585651732906004) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 5771788299) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 9150566939844758159404) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 1103509461182251016) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105537) (lf 828755801064947750) (lf 2105537) (lf 2105537))) (node (node (lf 14563860617) (lf 105558753935371) (lf 14563860617) (lf 14563860617)) (node (lf 1564735) (lf 125351439925300) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 1103500667773452336) (lf 123710025212113) (lf 123710025212113)) (lf 3375405)) (node (node (lf 1302685) (lf 123154362876000) (lf 1302685) (lf 1302685)) (node (lf 1630279) (lf 9150566947541339553850) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 828759097586614280) (lf 1908841) (lf 1908841)) (lf 3227993))) (node (node (node (lf 1630343) (lf 864776894657298443) (lf 1630343) (lf 1630343)) (node (lf 783720904639398026) (lf 981879282806980652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1035951066443415638) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 7305658333195195957270) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 136348770959412) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 123151745204276) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711950553) (lf 1103509462121775126) (lf 16711950553) (lf 16711950553)) (node (lf 3178761) (lf 1071957877524906022) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 1035940071326973963) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 105560230330422) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459491) (lf 1103509465343000646) (lf 7181459491) (lf 7181459491)) (lf 3359035)) (node (node (lf 1008911880251736208) (lf 126453166194790) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15638143175) (lf 1026926274868314176) (lf 15638143175) (lf 15638143175)) (node (lf 61030076604459) (lf 7969930263337716285448) (lf 61030076604459) (lf 61030076604459)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 864776894657511452) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 9150620994035402981440) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449747505) (lf 6125012663782550487052) (lf 7449747505) (lf 7449747505))) (node (node (lf 81000834017453136398098442) (lf 837764092583575563) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915728511141) (lf 864785692227010604) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448525) (lf 9150612004428334268512) (lf 14027448525) (lf 14027448525)) (node (lf 25502367860) (lf 7010555466210603302938) (lf 25502367860) (lf 25502367860))) (node (node (lf 14161240211) (lf 123154631229494) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 112155823800372) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853149) (lf 1103478676869480486) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 7969930285327948841008) (lf 3162391) (lf 3162391))) (node (node (lf 10537361557) (lf 7114227723) (lf 10537361557) (lf 10537361557)) (node (lf 5570617411) (lf 136347495612470) (lf 5570617411) (lf 5570617411)) (node (lf 9003056068993060733092) (lf 7010438362724686807048) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 8486421093999130017820) (lf 127005338427555) (lf 127005338427555)) (node (lf 1495239061920104516) (lf 9150611993433217990732) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1007699) (lf 828759097855049740) (lf 1007699) (lf 1007699))) (node (node (lf 385035) (lf 9060139060) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 1035922479140995116) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 1103473177297993736) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248805055) (lf 7305703376888051138596) (lf 17248805055) (lf 17248805055))) (node (node (lf 47832447049751) (lf 1026922976333217803) (lf 47832447049751) (lf 47832447049751)) (node (lf 102816351084699) (lf 126450683002932) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321435) (lf 1103503965905731626) (lf 15101321435) (lf 15101321435)) (node (lf 3522845) (lf 8191291228506517274698) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 1026940568519524363) (lf 6375596055) (lf 6375596055)) (node (lf 11953868503918561476612) (lf 8265006138411358617658) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407277777063) (lf 828753600028393480) (lf 131407277777063) (lf 131407277777063)) (lf 3539277))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 1333122667527847972) (lf 8486529180390187106332) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 8707854109071898132676) (lf 1117015860944044116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1108019663920054450) (lf 7305658332095684329492) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433759) (lf 123154362794036) (lf 1433759) (lf 1433759)) (node (lf 401455) (lf 9150593961442522431532) (lf 401455) (lf 401455)) (node (lf 1777753) (lf 693631316683603980) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 7453277330577507614758) (lf 3162371) (lf 3162371))) (node (node (lf 1777813) (lf 1026926277217255488) (lf 1777813) (lf 1777813)) (node (lf 96111964126363120197550110) (lf 136347495776308) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490641) (lf 134703329247300) (lf 141302345490641) (lf 141302345490641)) (lf 3506477)) (node (node (lf 1843359) (lf 1117015861950873696) (lf 1843359) (lf 1843359)) (node (lf 12027736550504854511622) (lf 9150593969139103825978) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8121032807) (lf 7969786148149640167432) (lf 8121032807) (lf 8121032807)) (lf 3391835))) (node (node (node (lf 106507) (lf 85771235786780) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 94565113954348) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 125351439925334) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 7453277321781414592534) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940553) (lf 105557411676171) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 918836583665713204) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 101165405528090) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 7969930279830390702118) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 1117004865827602443) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575613) (lf 1008918473160097846) (lf 12953575613) (lf 12953575613)) (node (lf 15504007363) (lf 1103512764549021776) (lf 15504007363) (lf 15504007363)) (lf 3506491)) (node (node (lf 2886000675) (lf 1117019160754192486) (lf 2886000675) (lf 2886000675)) (node (lf 15638077637) (lf 1008911876090413120) (lf 15638077637) (lf 15638077637)) (node (lf 13355992209000575352874) (lf 6051198665889813790732) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 55528894275589) (lf 981870486713974812) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410282221763) (lf 112157300260940) (lf 120410282221763) (lf 120410282221763)) (node (lf 1657385142991847472) (lf 7305604284502109274124) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 112710479093893) (lf 94563637493767) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 864785693569187884) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206673) (lf 1035953265735155812) (lf 15101206673) (lf 15101206673)) (node (lf 2105533) (lf 6494001601647080685604) (lf 2105533) (lf 2105533))) (node (node (lf 46732801122323) (lf 9060565046) (lf 46732801122323) (lf 46732801122323)) (node (lf 16711688377) (lf 112157300195380) (lf 16711688377) (lf 16711688377)) (node (lf 1008927827197264028) (lf 101166210834470) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3293463) (lf 1044939579503476798) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186389) (lf 136347495596043) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624729795) (lf 119853881704502) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 7010456377123196321800) (lf 61029942616135) (lf 61029942616135)) (lf 3260743))) (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (node (lf 126455515504774) (lf 1008892084881096732) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912724082885) (lf 123151745466452) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 972878683977744396) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 105562176487476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1026915279752052780) (lf 11879702699) (lf 11879702699)) (node (lf 12544308434414017740820) (lf 1103489669972656136) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16040845503) (lf 8560081973902582349860) (lf 16040845503) (lf 16040845503))) (node (node (lf 84023517546408279781031942) (lf 1035930178205564986) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846779546229620890) (lf 1035947767908483124) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070879) (lf 101166881923120) (lf 14967070879) (lf 14967070879)) (lf 3260711)) (node (node (lf 1564831) (lf 119856096428122) (lf 1564831) (lf 1564831)) (node (lf 13758931139) (lf 9150503897146556252218) (lf 13758931139) (lf 13758931139)) (node (lf 135805726941383) (lf 7674593206973476683784) (lf 135805726941383) (lf 135805726941383)) (lf 3342673))) (node (node (node (lf 13221798021) (lf 774704900767711243) (lf 13221798021) (lf 13221798021)) (node (lf 58827831861283) (lf 9150620974244193681436) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854107422429315212) (lf 126450951569492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958549) (lf 6051225692985136201750) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 126453166161972) (lf 1140957193) (lf 1140957193)) (node (lf 4362477613) (lf 1035922479409578028) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769429) (lf 1103473178103300116) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 855785095410728998) (lf 3318163) (lf 3318163))) (node (node (lf 1777849) (lf 105560230330379) (lf 1777849) (lf 1777849)) (node (lf 106115691405471) (lf 1008908577555300406) (lf 106115691405471) (lf 106115691405471)) (node (lf 17248821457) (lf 134704671424600) (lf 17248821457) (lf 17248821457)) (lf 3424565)) (node (node (lf 1843357) (lf 1035953265466703883) (lf 1843357) (lf 1843357)) (node (lf 1035941177349128326) (lf 9150620990736868098106) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 860261) (lf 936849886690279432) (lf 860261) (lf 860261)) (lf 3539291))) (node (node (node (lf 1155211) (lf 1008892087766876188) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 94563637575724) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 136347495776342) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583272) (lf 1044936278686892054) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1204243) (lf 112159514787894) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 1035930175722176564) (lf 3959840803) (lf 3959840803)) (node (lf 12765696388194831515674) (lf 1103473179177041956) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326221) (lf 909828291207708714) (lf 3326221) (lf 3326221))) (node (node (lf 120409073868947) (lf 9328836692) (lf 120409073868947) (lf 120409073868947)) (node (lf 17248559295) (lf 5772050486) (lf 17248559295) (lf 17248559295)) (node (lf 55531981545509) (lf 1103512766159634536) (lf 55531981545509) (lf 55531981545509)) (lf 3350935)) (node (node (lf 15235063971) (lf 774704901304713244) (lf 15235063971) (lf 15235063971)) (node (lf 15637979273) (lf 1116998268757917760) (lf 15637979273) (lf 15637979273)) (node (lf 15906480301) (lf 828743704692031500) (lf 15906480301) (lf 15906480301)) (lf 3457381))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 774704904928591900) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476048404616) (lf 8412724209487914467392) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7449927727) (lf 7674512144379207122956) (lf 7449927727) (lf 7449927727))) (node (node (lf 24740957921293) (lf 1116978478555529244) (lf 24740957921293) (lf 24740957921293)) (node (lf 1351104630041640972) (lf 94565113970732) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 1026940568922259546) (lf 16040714439) (lf 16040714439)) (node (lf 9445854497302812360888) (lf 6272640667264605274138) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659219) (lf 5771804683) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703204) (lf 105558888153140) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999920078253867210) (lf 1103490771363348516) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 855785096081817648) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539877081226) (lf 123154362794068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17248559281) (lf 7114227766) (lf 17248559281) (lf 17248559281)) (node (lf 13134604255219358924836) (lf 6051198663690790535176) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3506497))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 1116978477548355612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 1117004865827684428) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958547) (lf 6272640659568023879692) (lf 958547) (lf 958547))) (node (node (lf 7527046280383705464964) (lf 1008900880973791243) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 8486421102795223040044) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 1103458883646619656) (lf 6107619411) (lf 6107619411)) (node (lf 1941693) (lf 7969741127546529169444) (lf 1941693) (lf 1941693))) (node (node (lf 10182981046450943836164) (lf 864793392096739386) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104751532957909018) (lf 125351037141044) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690001999) (lf 972868787232243750) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277083) (lf 936859785516154954) (lf 3277083) (lf 3277083))) (node (node (lf 14832345229) (lf 126452897726550) (lf 14832345229) (lf 14832345229)) (node (lf 8338874188302428700867) (lf 1117015860944044086) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 7305649318299359805448) (lf 61029808136231) (lf 61029808136231)) (lf 3244363))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 3288653833) (lf 1035913683047989276) (lf 3288653833) (lf 3288653833)) (node (lf 112713566560397) (lf 1008926169741606996) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 8781559983183671934988) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 9060384820) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 8412697176895033917484) (lf 12819226795) (lf 12819226795)) (node (lf 65426915254343) (lf 1103500665089097736) (lf 65426915254343) (lf 65426915254343)) (node (lf 135255903944894) (lf 7969930278730879074340) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1237129) (lf 1116994971498381370) (lf 1237129) (lf 1237129)) (node (lf 12953559213) (lf 123152416636980) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818520) (lf 1103492971191943216) (lf 193520556818520) (lf 193520556818520)) (lf 3244331)) (node (node (lf 12819095703) (lf 1026943867054456843) (lf 12819095703) (lf 12819095703)) (node (lf 15369543813) (lf 1008908577555529786) (lf 15369543813) (lf 15369543813)) (node (lf 9076843046387410583718) (lf 6494019600652427411464) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359063))) (node (node (node (lf 1122439) (lf 85771235541020) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 918828887084269612) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 119853881704534) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 7231862349700968775702) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 136347495333895) (lf 5436219409) (lf 5436219409)) (node (lf 105564995961004) (lf 5637586996) (lf 105564995961004) (lf 105564995961004)) (node (lf 1549304248956297300) (lf 1103478675795738646) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3514795) (lf 972878685722574886) (lf 3514795) (lf 3514795))) (node (node (lf 32437539397651) (lf 981896878281670732) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819325087) (lf 105558888153142) (lf 12819325087) (lf 12819325087)) (node (lf 7181492323) (lf 1103509465208782916) (lf 7181492323) (lf 7181492323)) (lf 3408183)) (node (node (lf 1843345) (lf 1117018059967332363) (lf 1843345) (lf 1843345)) (node (lf 14564335815) (lf 9150503900445091135552) (lf 14564335815) (lf 14564335815)) (node (lf 16712016103) (lf 7453340364479616499720) (lf 16712016103) (lf 16712016103)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3441003) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 1026906483658752028) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 1026926275271098432) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 8781316788803793485836) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 80999653353768227677749252) (lf 94567328546860) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 9150422824656682041388) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223437) (lf 1117012562409242714) (lf 6510223437) (lf 6510223437)) (node (lf 1007723) (lf 7453232287984164061210) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 119856096297014) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 1035933474257109044) (lf 30239992635415) (lf 30239992635415)) (node (lf 999919527894007962) (lf 1103509463061299236) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227925) (lf 7453340386469849055280) (lf 3227925) (lf 3227925))) (node (node (lf 156132597514252) (lf 125351037141003) (lf 156132597514252) (lf 156132597514252)) (node (lf 5033730115) (lf 125351037157430) (lf 5033730115) (lf 5033730115)) (node (lf 128108474179749) (lf 6124994647185017716744) (lf 128108474179749) (lf 128108474179749)) (lf 3195205))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 3691372583) (lf 8486367050803601473564) (lf 3691372583) (lf 3691372583)) (node (lf 44535388921869) (lf 9150593979034708475980) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 7453232280287582666764) (lf 974931) (lf 974931))) (node (node (lf 139271) (lf 1116987274648551468) (lf 139271) (lf 139271)) (node (lf 4228259887) (lf 981879282807242796) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1103466580228128776) (lf 14698569875) (lf 14698569875)) (node (lf 17249001663) (lf 828755800930730020) (lf 17249001663) (lf 17249001663))) (node (node (lf 85771907383428) (lf 102263641767994) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276715) (lf 119852807929908) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393488019486) (lf 101166479269930) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3440925) (lf 1044957171689521246) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 136347495612427) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 126450951569462) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118569510) (lf 8560027915313891016712) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3440973))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 7046832165) (lf 8486511165991677591580) (lf 7046832165) (lf 7046832165)) (node (lf 130306155323533) (lf 1026943867054456916) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 6272640663966070390804) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 119852807651335) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 8412724198492798189612) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 1103512759717183496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018081) (lf 828759099599880230) (lf 17249018081) (lf 17249018081))) (node (node (lf 14564139159) (lf 105562176667712) (lf 14564139159) (lf 14564139159)) (node (lf 35738356244535) (lf 1117018059967332404) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321437) (lf 1103503966308384816) (lf 15101321437) (lf 15101321437)) (lf 3391789)) (node (node (lf 12953313437) (lf 123152416636939) (lf 12953313437) (lf 12953313437)) (node (lf 12027664488512300269574) (lf 8412724206189379584058) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274597) (lf 7010555456314998652936) (lf 7047274597) (lf 7047274597)) (lf 3277145))) (node (node (node (lf 1122313) (lf 918820095219302428) (lf 1122313) (lf 1122313)) (node (lf 837765199746654346) (lf 1008900880973856812) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731147) (lf 123152416637014) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 828755799991205910) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 102263641554998) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 125351036895284) (lf 105564995944592) (lf 105564995944592)) (node (lf 2040025) (lf 765696606900404250) (lf 2040025) (lf 2040025)) (node (lf 3211529) (lf 7969876236634862157862) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 112157300195339) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369022) (lf 1116998268757737526) (lf 21475369022) (lf 21475369022)) (node (lf 15504023779) (lf 1103512763877933126) (lf 15504023779) (lf 15504023779)) (lf 3391803)) (node (node (lf 1335331) (lf 1117019159478976519) (lf 1335331) (lf 1335331)) (node (lf 14564253833) (lf 1035933474257272896) (lf 14564253833) (lf 14564253833)) (node (lf 58830516477995) (lf 8560262102494514708488) (lf 58830516477995) (lf 58830516477995)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (node (lf 6778429477) (lf 918820090991263772) (lf 6778429477) (lf 6778429477)) (node (lf 99740291179273090748661770) (lf 1116998268758081600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047094321) (lf 6272586616372495335436) (lf 7047094321) (lf 7047094321))) (node (node (lf 95118293082253) (lf 837764098019508268) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 8043645201829859950636) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 1035951066711900256) (lf 15101206735) (lf 15101206735)) (node (lf 2105589) (lf 855785094605422618) (lf 2105589) (lf 2105589))) (node (node (lf 7748434236364146507923) (lf 125353386082358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 1008918473160097844) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305037) (lf 792724802137096230) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 8560262124484747264048) (lf 3211543) (lf 3211543))) (node (node (lf 10537361549) (lf 9329000532) (lf 10537361549) (lf 10537361549)) (node (lf 6644359235) (lf 1008926169741606966) (lf 6644359235) (lf 6644359235)) (node (lf 9003074083391570215076) (lf 7305586267904576503816) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 95668720124038) (lf 918820093004709916) (lf 95668720124038) (lf 95668720124038)) (node (lf 1495239061920104460) (lf 1035940071595622476) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1007667) (lf 7010555458514021908492) (lf 1007667) (lf 1007667))) (node (node (lf 385031) (lf 9328574516) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 94565114216492) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623812) (lf 1103478674856214536) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577847519) (lf 7453277329477995986980) (lf 16577847519) (lf 16577847519))) (node (node (lf 10256632915856606773254) (lf 1026922978950807610) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844221098) (lf 7114244148) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321423) (lf 1103512761998884906) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 8560262138778398425162) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 1035947770123173978) (lf 6375858207) (lf 6375858207)) (node (lf 11953940561512599404548) (lf 8486367067296275890234) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135805324288199) (lf 7010510420318724866056) (lf 135805324288199) (lf 135805324288199)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 9328574471) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1026906484061798428) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 1035953265466703956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 7453232284685629177876) (lf 2007157) (lf 2007157))) (node (node (lf 1695919) (lf 125351036878859) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 8486529189186280128556) (lf 4362477615) (lf 4362477615)) (node (lf 53332287348821) (lf 1103473177566429196) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 7969786164642314584102) (lf 3195139) (lf 3195139))) (node (node (lf 14563844233) (lf 1026926274868150283) (lf 14563844233) (lf 14563844233)) (node (lf 11732417495893935505438) (lf 102260219002934) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321425) (lf 134703463465030) (lf 15101321425) (lf 15101321425)) (lf 3522861)) (node (node (lf 15101075615) (lf 1117015860944044043) (lf 15101075615) (lf 15101075615)) (node (lf 98531217821735768159698950) (lf 1026922976736215098) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 860263) (lf 8560081958509419560968) (lf 860263) (lf 860263)) (lf 3440987))) (node (node (node (lf 221195) (lf 981870489734168604) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 1116987273641361452) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1117018059967332438) (lf 14027448523) (lf 14027448523)) (node (lf 2023655) (lf 855785094336987158) (lf 2023655) (lf 2023655))) (node (node (lf 1450129) (lf 112155286749191) (lf 1450129) (lf 1450129)) (node (lf 3557187619) (lf 102260219002932) (lf 3557187619) (lf 3557187619)) (node (lf 12765696389844703002698) (lf 909811794976522266) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178765) (lf 8560262118987189125158) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 1117004867103031372) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389105) (lf 1026932871938015286) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 1103509466550960216) (lf 15504007331) (lf 15504007331)) (lf 3522875)) (node (node (lf 11208532131) (lf 136348502524010) (lf 11208532131) (lf 11208532131)) (node (lf 14027366537) (lf 1026926274868330560) (lf 14027366537) (lf 14027366537)) (node (lf 13355992207350703931434) (lf 6124985642184786214924) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 1008892084880850972) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 1117004865827668044) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317522141232) (lf 7453178237092054122508) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 112711552835717) (lf 94563637493771) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 9150449846254446313516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322190992) (lf 9150621013826612281444) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007277) (lf 828753601907441700) (lf 2007277) (lf 2007277))) (node (node (lf 46731190509573) (lf 9329000502) (lf 46731190509573) (lf 46731190509573)) (node (lf 16644571321) (lf 1117004865827602484) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 1103489671985922086) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 999906881764573252) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186381) (lf 136348770959444) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161600707) (lf 1117012562409111606) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 7305604282303086018568) (lf 61029942616103) (lf 61029942616103)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 85769021194268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301387) (lf 125351037157460) (lf 121510062301387) (lf 121510062301387)) (node (lf 111830139851395718072385586) (lf 999900281742016524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187979) (lf 105557411659787) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 1035922479141011500) (lf 11879702695) (lf 11879702695)) (node (lf 48934106587207) (lf 891787500862357512) (lf 48934106587207) (lf 48934106587207)) (node (lf 140753999085790) (lf 909828290805055524) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 86871553228934) (lf 102261695397899) (lf 86871553228934) (lf 86871553228934)) (node (lf 855786745484361882) (lf 119853881704500) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008928926708908190) (lf 855780694075883568) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309863)) (node (node (lf 1826975) (lf 1117012563415990362) (lf 1826975) (lf 1826975)) (node (lf 15369543875) (lf 102260353433658) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 7969741112153366380552) (lf 131407143297191) (lf 131407143297191)) (lf 3391829))) (node (node (node (lf 73735) (lf 774704907143184412) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 1116978477548781596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 1117019159478976596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958517) (lf 6272586621870053474326) (lf 958517) (lf 958517))) (node (node (lf 3288473613) (lf 7113965575) (lf 3288473613) (lf 3288473613)) (node (lf 532529) (lf 1116987273641803820) (lf 532529) (lf 532529)) (node (lf 12691900407449987498068) (lf 1103478675661520916) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3326211) (lf 882806693175001126) (lf 3326211) (lf 3326211))) (node (node (lf 14564139145) (lf 1116998269764829248) (lf 14564139145) (lf 14564139145)) (node (lf 12953575611) (lf 102261695397942) (lf 12953575611) (lf 12953575611)) (node (lf 9445746397716005191888) (lf 118759604838488) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473717)) (node (node (lf 12953297041) (lf 1035953267949748324) (lf 12953297041) (lf 12953297041)) (node (lf 14027382981) (lf 1116994970223198266) (lf 14027382981) (lf 14027382981)) (node (lf 8121032805) (lf 972878683709308936) (lf 8121032805) (lf 8121032805)) (lf 3162463))) (node (node (node (lf 1269899) (lf 1035913685262712860) (lf 1269899) (lf 1269899)) (node (lf 11068262641749675245580) (lf 94563771793452) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893198023) (lf 8486511200076538052698) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583256) (lf 8781623039076013375510) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675923) (lf 9060384822) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 102261695397940) (lf 3959840787) (lf 3959840787)) (node (lf 122610379350219) (lf 1103478676735262756) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 936849888971980842) (lf 3162383) (lf 3162383))) (node (node (lf 6862900449933387776138) (lf 119855827861588) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557171377) (lf 119852807913526) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139018789) (lf 5460866824533992112136) (lf 57731139018789) (lf 57731139018789)) (lf 3375425)) (node (node (lf 11476983971) (lf 774704901438930972) (lf 11476983971) (lf 11476983971)) (node (lf 15638143185) (lf 8412697187890150195264) (lf 15638143185) (lf 15638143185)) (node (lf 130307430383788) (lf 7010429357724455305228) (lf 130307430383788) (lf 130307430383788)) (lf 3506533))))) (node (node (node (node (node (lf 548871) (lf 3457383) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 9150359765465805717532) (lf 1351717) (lf 1351717)) (node (lf 1044953874094915720) (lf 1008911876761583680) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13503516619794991923246) (lf 7969660049559096819724) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 24740957888517) (lf 1116978477548142603) (lf 24740957888517) (lf 24740957888517)) (node (lf 1351106279510409228) (lf 1116987273641377836) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040845519) (lf 9150612001129799385178) (lf 16040845519) (lf 16040845519)) (node (lf 9445854497302812229816) (lf 828753601236353050) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403094675) (lf 9328836662) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703188) (lf 981890277923356724) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 999920078253867162) (lf 1103496268921569316) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326223) (lf 909828291610361904) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 123151745449995) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545776) (lf 136347495596086) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474425509) (lf 6124985639985762959368) (lf 128108474425509) (lf 128108474425509)) (lf 3522881))) (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 837755299711893532) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982089117834) (lf 981896876067078220) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958515) (lf 828753600296828940) (lf 958515) (lf 958515))) (node (node (lf 7527046286980976582794) (lf 1026915279751708683) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 918828889097732140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586627) (lf 1103463281693196296) (lf 6107586627) (lf 6107586627)) (node (lf 1810621) (lf 8191102056431446442020) (lf 1810621) (lf 1810621))) (node (node (lf 10182981059645083369476) (lf 918836587625283642) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11585104751532957843482) (lf 126450682986548) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690001951) (lf 1103509463195516966) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293467) (lf 1044946176573243466) (lf 3293467) (lf 3293467))) (node (node (lf 8117414155484147122316) (lf 126450683002891) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 1035953265466703926) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 7453223270889304653832) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342667))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 7046832167) (lf 1116978477548617756) (lf 7046832167) (lf 7046832167)) (node (lf 121509793849485) (lf 1026940568519524436) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 8560262104693537964044) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 5637570571) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 8486484153190006341676) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 972852294557827080) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105593) (lf 8560262117887677497380) (lf 2105593) (lf 2105593))) (node (node (lf 1515671) (lf 918839882200645643) (lf 1515671) (lf 1515671)) (node (lf 12953559197) (lf 1117015860944044084) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818512) (lf 1103496269726875696) (lf 193520556818512) (lf 193520556818512)) (lf 3260715)) (node (node (lf 14966579351) (lf 1035951068658057312) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 1116994970223034426) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266164902) (lf 7010528434717234380808) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424599))) (node (node (node (lf 1237127) (lf 837755301658050588) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 94563637559340) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 1117012562409111638) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 6494001593950499291158) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 136348502523956) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 5771804724) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711950553) (lf 134702523662358) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 999900283486847014) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 1008918476045942860) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299262110) (lf 981890277923356726) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913024035) (lf 1103512763743715396) (lf 6913024035) (lf 6913024035)) (lf 3424567)) (node (node (lf 1843393) (lf 1117018061242564708) (lf 1843393) (lf 1843393)) (node (lf 15638077639) (lf 105558888316992) (lf 15638077639) (lf 15638077639)) (node (lf 16712016101) (lf 7969876220142187741192) (lf 16712016101) (lf 16712016101)) (lf 3342687)))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 1116978477548339228) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 9150611986836148224064) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449944145) (lf 828744804203675660) (lf 7449944145) (lf 7449944145))) (node (node (lf 81000833945388945089052676) (lf 94561624227851) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 7527136367765052981292) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223377) (lf 8486529217773582450784) (lf 6510223377) (lf 6510223377)) (node (lf 1007707) (lf 828755800259641370) (lf 1007707) (lf 1007707))) (node (node (lf 14161207443) (lf 123154362794038) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 105560230330420) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 1103512761596231716) (lf 15101305051) (lf 15101305051)) (node (lf 3277077) (lf 7969876242132420296752) (lf 3277077) (lf 3277077))) (node (node (lf 1279038238836817932) (lf 126452897726548) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5570601027) (lf 126450683002934) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041039229124) (lf 6493929528659879837704) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227973))) (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (node (lf 6912663591) (lf 864776897476165660) (lf 6912663591) (lf 6912663591)) (node (lf 42336231399437) (lf 8486529206778466173004) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 828755799320117260) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 1116987273641295883) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 1008900880974118956) (lf 7449485359) (lf 7449485359)) (node (lf 119860928987282) (lf 1103472077786349576) (lf 119860928987282) (lf 119860928987282)) (node (lf 17248936159) (lf 828759099465662500) (lf 17248936159) (lf 17248936159))) (node (node (lf 1237015) (lf 102260219002891) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 123151745466420) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913148743045081579550) (lf 1103489672254357546) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3473693) (lf 1071984267011932264) (lf 3473693) (lf 3473693))) (node (node (lf 6375596059) (lf 136348770959446) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 1117019159478976566) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643271) (lf 6272640657369000624136) (lf 128108608643271) (lf 128108608643271)) (lf 3457357))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 7046733833) (lf 1008892085552283676) (lf 7046733833) (lf 7046733833)) (node (lf 121509793800333) (lf 1035951066443415636) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 6494001592850987663380) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 119855827861556) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 8486511174787770613804) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1103463281961631756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018049) (lf 7010555472807673069606) (lf 17249018049) (lf 17249018049))) (node (node (lf 1220745) (lf 981890280943468608) (lf 1220745) (lf 1220745)) (node (lf 34638576148527) (lf 126450951569460) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025179345) (lf 1103509463866605616) (lf 123710025179345) (lf 123710025179345)) (lf 3440941)) (node (node (lf 15100797085) (lf 123154631311456) (lf 15100797085) (lf 15100797085)) (node (lf 12027736546106338197510) (lf 8486511182484352008250) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755045) (lf 7305703361494888349704) (lf 66527500755045) (lf 66527500755045)) (lf 3342681))) (node (node (node (lf 1188959098322862084) (lf 85770967351324) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 837764100167843978) (lf 1026915279751774252) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989319) (lf 1117015860944044118) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 828759098526138390) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187977) (lf 102263909990454) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 7113982004) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1103475377529241626) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 7969885243834116915238) (lf 3227913) (lf 3227913))) (node (node (lf 102815008792731) (lf 112159515033676) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028272) (lf 112155823800374) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 972891876976427088) (lf 15369789635) (lf 15369789635)) (lf 3440955)) (node (node (lf 2617548835) (lf 1117019160485757030) (lf 2617548835) (lf 2617548835)) (node (lf 15637995657) (lf 105560230494272) (lf 15637995657) (lf 15637995657)) (node (lf 13355992209000575549514) (lf 5534689831825006821388) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 85767544553500) (lf 29140078338053) (lf 29140078338053)) (node (lf 99740291233317385788735498) (lf 112155958083660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317522337872) (lf 6493947545257412608012) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 112711552868493) (lf 864785690750451723) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 8412580083304722071596) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206733) (lf 9150621011627589025888) (lf 15101206733) (lf 15101206733)) (node (lf 2105581) (lf 909828290133966874) (lf 2105581) (lf 2105581))) (node (node (lf 1220629) (lf 126452897726518) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 1026932871938015284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101304989) (lf 101166210785318) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 891817192172601406) (lf 3227927) (lf 3227927))) (node (node (lf 12684861595) (lf 136347495596039) (lf 12684861595) (lf 12684861595)) (node (lf 13356277955) (lf 1026940568519524406) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041038983332) (lf 8559964864919107715080) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211591))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 9150503880653881835548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495237412451287052) (lf 9150621000632472748108) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811091) (lf 855785093665898508) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 102263641554996) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1116987273641623596) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486623764) (lf 134702523547656) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577847487) (lf 7969786163542802956324) (lf 16577847487) (lf 16577847487))) (node (node (lf 10256777031044682629126) (lf 1035930177937129530) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844221082) (lf 136347495612468) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321375) (lf 101166881873968) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 8560262142076933308496) (lf 3211559) (lf 3211559))) (node (node (lf 1302683) (lf 1035947767908483083) (lf 1302683) (lf 1302683)) (node (lf 11953940565910645915652) (lf 9150449853951027707962) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608413863) (lf 7305658325498614562824) (lf 128108608413863) (lf 128108608413863)) (lf 3211601))) (node (node (node (lf 11074183301) (lf 126452897726475) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 9150611967044938924060) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707800064226900869260) (lf 125351439925332) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 991349) (lf 828759098391920660) (lf 991349) (lf 991349))) (node (node (lf 7600842271574581133446) (lf 126452897726516) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477613) (lf 1026915280154820652) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882133) (lf 1103478675124649996) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 8560081975002093977638) (lf 3227907) (lf 3227907))) (node (node (lf 1515657) (lf 1035933476472012864) (lf 1515657) (lf 1515657)) (node (lf 11732417495893667069982) (lf 102260353220662) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305041) (lf 134704134553680) (lf 15101305041) (lf 15101305041)) (lf 3375413)) (node (node (lf 1286289) (lf 1117015862219309152) (lf 1286289) (lf 1286289)) (node (lf 13893165251) (lf 9150611983537613340730) (lf 13893165251) (lf 13893165251)) (node (lf 8121032807) (lf 855785093397463048) (lf 8121032807) (lf 8121032807)) (lf 3473755))) (node (node (node (lf 352267) (lf 981870486713761803) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 864785690750533676) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 126450951569494) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 891813891356016662) (lf 2039929) (lf 2039929))) (node (node (lf 1712273) (lf 112159246352438) (lf 1712273) (lf 1712273)) (node (lf 3959873587) (lf 1008908577555300404) (lf 3959873587) (lf 3959873587)) (node (lf 12765696389844703002650) (lf 909811795379175450) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195149) (lf 8560289140584953397286) (lf 3195149) (lf 3195149))) (node (node (lf 120409073885339) (lf 9060401236) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575609) (lf 112157300195382) (lf 12953575609) (lf 12953575609)) (node (lf 1035953273856082082) (lf 1044953869060997208) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3162431)) (node (node (lf 11476967587) (lf 136347495776267) (lf 11476967587) (lf 11476967587)) (node (lf 15638143173) (lf 1035933474257289280) (lf 15638143173) (lf 15638143173)) (node (lf 15906676941) (lf 6272559594774731063308) (lf 15906676941) (lf 15906676941)) (lf 3391845)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 1026906483658768412) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 1008918473160179788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657385142991847472) (lf 8781343810401557757964) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 112711552966797) (lf 94567328809004) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 918828887621337132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 1117018059967381604) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 7231871364596804927524) (lf 2007261) (lf 2007261))) (node (node (lf 46732801187861) (lf 136348502523958) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 5772050484) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 1103490771497566246) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 999907981276201030) (lf 3162395) (lf 3162395))) (node (node (lf 121506572230797) (lf 123154362794070) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235342531) (lf 1026943867054456886) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 6125057697579801018376) (lf 57731273252903) (lf 57731273252903)) (lf 3342663))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 3288653861) (lf 1116978477548601372) (lf 3288653861) (lf 3288653861)) (node (lf 130306155323595) (lf 126450683002964) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023669) (lf 1071957875780075532) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 105562444922932) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 94565114232876) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 1103490769484300296) (lf 52232775721031) (lf 52232775721031)) (node (lf 140753999085758) (lf 1044936279626416164) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1237141) (lf 102263910383674) (lf 1237141) (lf 1237141)) (node (lf 12953559227) (lf 1117012562409111604) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 1103486374122078256) (lf 1843297) (lf 1843297)) (lf 3457321)) (node (node (lf 10671579287) (lf 1117012562409111563) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 1008908577555513402) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 8191102041038283653128) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424597))) (node (node (node (lf 188423) (lf 85765396856843) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 94561624293420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 136347495776340) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 828747003898052630) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 9060565044) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 102258474139700) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549291054346977364) (lf 134702523645972) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3350935) (lf 891813892429758502) (lf 3350935) (lf 3350935))) (node (node (lf 972878684649324680) (lf 1116998268757737483) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953575599) (lf 1116994970222805046) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 134705745166440) (lf 1859683) (lf 1859683)) (lf 3506485)) (node (node (lf 15100780689) (lf 125351439925259) (lf 15100780689) (lf 15100780689)) (node (lf 14564253893) (lf 8412634137495366893632) (lf 14564253893) (lf 14564253893)) (node (lf 991337) (lf 1044936277747367944) (lf 991337) (lf 991337)) (lf 3211615))) (node (node (node (lf 1400971) (lf 1035913683047514123) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458404) (lf 981879282806997036) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972619) (lf 1008926170412744794) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988130267224) (lf 6125057707475405668378) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1812111379) (lf 5637586955) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1116994970222805044) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350171) (lf 792723702625468452) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 999900283755282474) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 119852807913483) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559217) (lf 123151745450038) (lf 12953559217) (lf 12953559217)) (node (lf 13134604255219359170628) (lf 6124949611188743929864) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3408193)) (node (node (lf 12013854883) (lf 7527046286976412385308) (lf 12013854883) (lf 12013854883)) (node (lf 15638077577) (lf 8486484164185122619456) (lf 15638077577) (lf 15638077577)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999)) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p30505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8e211bc069046d09c603f827084d301fc134426b80fe09aa7a8c07f1ea109be03f826e8d07197c341413d80ce04f2051c07b0145028603d80a0814f01ec053458f8cc2163a2cbc6610b2d164e33085928b2b19842ca46858cbe1a12343c65f0d0d3d1603e8f4482ff01f40bf417d80fa05f20c1c07d030508f6034823ca0d31b2435450678bee1aa2832c75d0ea320943a85063889a154a830c5fb053d407e2fd84529eeb06b4030830f203d39562aa8f7484c301d413047258312054472a43db80d60f6a130c16d0e4a09823a3c34106711c963a387248ef31f943bc505f8d321a9c1c347a78ef61e9a38fc8410e3d08d6034802d0469417615280eb05d5416e10a8f4c9f6f01a47db50598372035a82bc03107913d4e0fa82268e0701fc7a944f389e63d5205dc7030175415607c847701ad414e2528f5aa0a303e4827c47901ad3f967f28090a09b0b04175470f902e1c3a825c0771fd941263ca86ea8dbf017403c86df2069411e3c4878706e141163908796a08713a42ae44178722105a820c7970f47210c3d1503f80fe0aec06b44238102108a7eec0bb1fba04da213c081084d40f603482bd01ad40ee06280d505cd08ee034823aa07300dc0485037818a0baa81ac46100ba0e441e747078e0e02ea819c0c101a60b9a20bc5eb082d40c637787b88dfb1bf405d482b909220ac31e502f80ba00f4037502d84e60b8a815c7170e451cee00980bb0e761b523a4c7e50e913f3e03f8fce8f1f20c43c7502983ee0a8a3cfc77b0f3d3f967f280baa04f014c14781f704411bfe37f80ba9f9b0c8405d8fcd02d140968048370a047017406d808d00de408637786f8a03f040c09a425d8642097280ec4a50a3e13da7fec0691ff9404e0699012a03701dc12e5019857e0a7a80bc2d706e1405607a838120191db6424876c8e8f205c3a3501381820baa808c0f505d5403e3dd877b0df5403615e82eaa017047c5f74fe780f603ac14a8fe6a01320dc3c05007857a08d2802c67b20071a4c41a8849108d40063ae873f904a1cfa7ffc11f17091b9637287c09ffb0af47db4ffb8fd615127fcca27023e2f023e9c8490fa53fde16e836a906f20e441b47058e0a02ea3dec8490f791dae32e82f3060d1ba6374876a9feb0bcc1824fc581d23f12385c70b10861bb27f9c4a31ea93fc623d80d68f3b039c3ce42018cba0bcc100474190821d027f7c1f30b4a08c239cc8310e711bbe41886ee9fdb017c05d8fdd02750806182820106493fae429876a9fd319741828fb90cf51bde42186f69eab18f43498f5510513df62c0863d1efa1fd27f3c05301411d0e42187429fcb1bf442086f48f3b01ec02580a08dbf1e7c05d86df0e0d1c0638080ba8f3320c43cc473d8e7a1f943ce4fe38722132c1ea4fe181023f7e23a80d69fb73f6c05d471790621c5a7eec71710621c027edc7031f0a04d27e2c07b03423f12389c8410e253f1e05d8fc70dd53f661648fd780d208d27eac8170e493f4e0d581349fa3178c113473590821cd2390c8430e413f3e0fb82708f2b21043ca4fcd8e421cee42186fe830301f40c047198e32205c39d4fcb8e2621043754fc990861c2a7bec853105108ae03f822a901702047be46db8db61cf2136c849101508ae162826c8447088c00d822a9f8f210437e4fc580a202827e1c06905923ede0fa823490471864371c6e31045211600e803104411da64228692830b01f40c246e78dce1da2100cfb70ed507fe0ff82010ca51b96372883c9f7320d43acc8490eb11b8641b86e10f020daa3bec6930a8e3ee442346e98dd21df27e0c1f700a608927dfc77d0ec7214c3b14fbd85ba3d827ddc7bd1f7321243f4475b8eb60db437087809f6f214c3ab4fb5860e07ee34981fb0eb519f632b867c9f670bc41178312905b20b431e4fb18e5a1efe41c87be8fa31f4442987289f5f19c435f4fad8fb21fc43b94fab90a61f427d4c7d110a620ca3e2c8530f893e9e19b833905fe09aa7d2c72d1f4720e43ad4fa1840a0b1c1354f9f868e1aa27cec2c504d13e6e161826a9f33128c25483b300261e2c42086d29f2f150c3f5c83710721faa7cac6c70d093e4e19b833b00fe07dc162826a9f23120c7b94f8f86ba0cda2adc39b0ab53e36040847d0736109a345c6cd0d153e2e1a0833a8eef21043bb4f898d9600161a286a880030014001800108c6131c1e681371f0f1e6c7c2c8170e31071e0e3813c9f07032c06880329f0319642c28f7f8d261fe40fdc839109507e60fc81fb0ca53df623f84269ef701ac341867307b53de624380d69eef145422c4f7588f23dce0de853c9ee31b3c34546898ce61a227b7c02f02591f7642087dc9edb145422e4f6b817e03340f54f698cbe19c43434f6781a607aa7b2c0f507020baa2adc08108fa107a2a9c55b0aae1aa22a5c5530a961aa27b1c081073210ec23a841e9ec31a4c1b5884710921dfa7afc51906921aa27aec5190d513d6e347840f1eb313d47abc6930fa23d5642988449ea70b1c1364f5183fa09a27a7c68f081e17ca7a6c6570cf616047a5c8350fef21243fb4f4984fe3d1e3498751104a213224dc68f081e13ea24ac4950936035a7a2c11302fd3d0e32b86690cf93d0632b867d0c5e0c1279fc69105ee0d34191423d83fa0b0c11e4f3d8d1e147c25284f49e770b6c13f4f39845e094a33cc6570cf1) (ReplayFast.packedGroup 6 0x73c06b485785b60a0a408c6271392204442b89b70a6624e428286490d821af4166860d08f6410a49cc9910c4e2724299893899a3047c0c7493980f201dc4f489390bfe12042f9860d101a0b3441b86c10cc619c44d389f112d7135c33e49398d1a196c35e86630ce2269c4f888d989ae435243fc80f105d215e03a807921b9204603a80790a1e43744db472f86960db2321cfeb0e51189e408885700ea01cc03b896b0c4e26dc86d89390e5e1aa432186550cbe19144c889f109b62364866887f02ee33442838cef066e14ec29c82c5217d23663968733106e22a634986290cf91cbe039807721960d0439788a911b21d441088284a1b7436c348807500ee2364873c76905e63fac19450e5a00619e2313c62710fe1a3c03a807921ca437c27d50e58c4a438e34987332199189e347896b102201d403c862721bb430c4c8462780ea01dc3ed8fab0eea1da4313865506521aa41a1893892d743744b5887ea1bb01d403c90cd0e5e1ca439987af1f5643744db868f09f6189434950e1909e436286fc7d921b6212a4b5c07500f2144c28c8991136e25ac86190d90f5e1f5a86ed0d90a2225aa86dc65b1321435e179832893b707dc13548119022435c86c896b0bee27a486989daa1b301e403990d0a1af01e403b87af13d21a342fa8623105d434e03c8077218d204603c80731022203c3d890d30bee27a44ed868d0cb220ba86ad0030cf9434e4b590d1891a10d2867c6b9066d433603a80730319432e03a80730686063443f50c9a03a1f5441b867ca18f158c2fa50c589021832861c4a309f543063d7872ea17f01ec07480d6a17b006411050bb8a22142a31ec5a9100e18f285cc055014542de02b8226a12f03dc84b50b58dee1e5a827c1bd01ee413a859c05f099620e47c3813aa16319841134e45807a0f3c824806e9c8339142d28e40a15f012c05150ad858211ec30650ab837e04340be50a98bf6116a7a2c5011e891a2e7b8868b03d5429e0d8830f0269429608381b7032605f2851c0df008610c404845bb82fa060408985048b7313bc29e4109805e042408583db073f16e42dd8652873b0e7c1ce86529f9b01dc1598fcc8aa70afc1ba8f98870b06942a9837f870a0dfc35445538346154c17582ed01aa027c24e4fe585323f92418c03710613e6607c82ea9033015c7cc881886fb0df435450a1806e10c484fc06f213b4084047509b806e01ba001c00300dd42667df836aa0b3019c82c50978aaa07aa84ac03b00dd424e0e48366a1230dd415f82ea86b70d6c06b508f857e07248284f7983923de2846c38b0799422e00883cca113120c1ed4f79859a3de2843c2f306454216218808ea107030c0608366a1030c143ac877f06d541fe2d883daa0fb04dc7c286d8a0f70bdc19290799fd61da283bc4cb027541d62598124a07340e41b350738e1e1b62838c39707b541be0118220a0db0c7c1b3506b8b320f6a82ac6dd0ead40e616686bca0470e2c1e74fef88ee0f6a7f2c44d01490a8624280d6853b0a84352829c9fc71bac0374f99805a04b27bdc78706d90a6e029829b08a202927b7c1af0df93da63638f6890a7212c428c7ef0a85213e3d8884a909b00747b7484980e63f92423c4a71f311b7e23486de84bb01dc12e484381c6124220bc079082d21060318fee907311ac7f1483180e6408a416c65f1ef520960359054903701cc81c42018d22080240cc0570441071e03381c680df017403745f38d1a17ca2fac68d0be917c634685f08bdf1a342f744f98d1e13e227ac68f09e9160e32c858282d301d40b4409180e6024212fc07704bd05ae03a816a82db01d40b643d180c60f421e7c063079d0236039808c882b01e420a43cd80c60f321eac06307a90f4e03183d284630184118413b80be04ea09bc05f026d04e602f8138826b017c09a441380f2104a047c073011d024e0398092902f123421943098cba0c22183c65d060d0c2e32e830a8973196c25c44bb8cb612ea25bc65b096d0c1632e83048cf7195c33d43238d220c8a27dc68f09f513de34784f686531a4419443278d220c9a192c691064919fe32b867e896b196c25a45858cb216122bfc6590afd160632c8580900b20e441647f9907220123e3c8390f8d1d9e41c87668fe320e43fc47cb9092211a3d5c8490f551d36424874c8e57212439546d790621b5a3d0c8310f951c36418870c8dfb210437e46d390821b4a3c4c8410f411e1e3c487868eeb1e243ba47618f121d823aac7890ea91cce3c487328fdf1fc43f747d98fe21f623e0c7f10f811ec63f887b08e631fc4398480f904a203a403c825100d1ebe41287ae8ff720943fd46dd90a61b72404c8531011200642988008ef71dec40d47e78ef61f9a3e7c77b0f9d1eee3bd87ba8f271dec3c947e58fca20623f1c8170fc51f3640b87cc8dab210c36a478d90861e32349c8510d25212e4278692908f211c349482f909a1a4a414c84b0d2518f6417863c8dbb20a431e40138dba004a36cc6d900251b5e36b80128dab1b5400946d38da6004a1a9c321035a0acc1a94fd38206017c7e9500780d2401a7fac65d1fe94076347901c9f4301fc7d04f9b80fe3e6a7cec07f1f393e5632f8f948d17197c34546898cbe1a227b8c65f1ee1107e040841e815301ec05440a580f602922c8c6610b2110860408420884b0204212423980d2)) (q (ReplayFast.packedGroup 6 0x273a43cc51d0bfe1b0a436c20110ba21cc0ec808100fe21ec28785151106095c4b288791d6221b24b2c2f70cae095c348914f0d2633b41a5875513522592441c85d10e608040ec887b0a2a143c441807b00fa25bc4dd8e2290f721ec4b385111362059c4e782f72329259e100887b12ce022c03d807f00fa38bc4ca8e189d63103c77d489f8f8212d2439c89f03b221ca450c51908b121ce45086690cae1a44171887291430764432489f913e240442e820122f62282736c53d0d8526a682f808b059e0a0a450c6690cae1a44040807b00e201fc03e884b0f961fbc41a867d09b222844d44e2381163862450c2f704ae453c7478e6d1c5e3bec1a8834f010a4524230846b0a8d227e32b869109b644cc26d86570f9620d433e8667120d2236287918c85c7136c86a4201863608041718e231d62217644881d905ee19a444f885d111a135c450488d911a047c8b2c3070ec220fc33e4eb18d223ac4167838306ea177c32b918b0f96198c40f86190bfe1afa758c3451d5701ec03f82a3053a17e48b64e5b8b0238d63fd875c9c470c6c10088ef0cd2388c41a91889c470b8c44a831b04020d1403d807f0fee396c103917d0bf224fc8b289349c230bc418342e38636080417188ef0cd222e46e2c21105e2465c18242e39c2200a41398017044237141398eab01920b8a6e2c0c900523f5c13980bd00fe055c6e28daf04960b9c7644dc5819201fc1718dc49c23032413980bd05ce38420c7c18f0d25265612b8994923319a43328918932b1a4432b891d137619a4287899521a93846139807b002e00a41bb8e11064238d41108e229c2309cc00b80291c213716120823f1b8938d613c82751c6907ee0fd8ff49d5701fc16c8eaa92cb21b40b389649c2f20d43ac8ff49c23385c1108e109c2f01ec03e827904ea385a711ce2304ee3ac2430c8610cd208447fa91978ec220fc8c4519584ae33b28c9c6692315464641b9188a31f158c2c0518d810201f42998508a317195c80191898bbe19ea4ddc9bb1105461e20785eea30b176c2c05183881e13d28c0c4a3096d08068bd8945124608040ec888902ce27048c0850f13ae267447582f7023e0c1c3af87c1220e26ba8c0c94522f608040ec888902ce270449182f7010201f428489af133a23ac08f83070ebe1f04883853313ad45f61c082a29d07103c2fa4e81896e0c1c73fc7610f85384603d807f00fa384474082771d05396e03d807f07020a72100ce5b1cfe23ac10882009cb739fc49180c9005201f48be8fd71cb60844475517d84e6005c01482209cff248c17b8691019200a4458834522fa3f5c475865d1cfe081c8bfc1fb060939fe03d807f00fa0a942fc89e7042a396e73f830f1cb545f61a2807b00fe23ac1008207042a0a942fc89e6a2f7031c013813c9d2b059c74a5179905e1b8c30b4ced8d2201fc03e832919da41e28bbd0b1054945d612b83290be2203c3b84823904620ba8b9c82f0ff615fa8b8c14720bd45be064916ea2cb158c8b2516f817a0baa8b6c0170052089a881c5e3220545ae43f85f08dcf1b9c33d5169905e1b8c30e49bb82ce26ea8b3c6910f9545962ec8580a29f1a448a751618cd245828b1c29705cd454e3b09152a2c30c5433e86e78dce20fa8afc2f31f69408601b806f2042206a4cac99509b6273a8aec6e5096d456e06480bd05cd4566371882e934f269c4145157a1ee12d28aac6570cf220d43fb87cb0c6216028a9c83f0cf53f2e8178fcb0269454602a80a4a29f095c3b48feb0645080e10182050ca51a6e34d869505fe194c102833aa29b07d411b514b81f21272171c0f507020b8a8a4c1031fb9451e1288ee8a28b03d48a1c1bb01ad45061c082e4a27f03d489ec1bd01ad44ee15d82e684d307dc1345139894613da89bcf4b0cf5160e2b18582a26b447c06b807d067544ce8018f42a2630b6c7b0512f8c3244b6371883aa25715842b28ba8863303dc0748e0486230c443178318a25310b404751278b7a08da892c1ab020605a2891c4a31eb544863f7884aa0eb011c83a511f80fe0b1406b470b89661c2c037511d81fa040c6f8470b8e160492226c44d0939446e2a681a503d5446608881849fbb017c7ee502b835605a48158136a22f016c2c68226a22b07c413c901aa2271b2435e409785c20d142fd809705454446238859b079d06fe0df810d02790bb60e08331058a0d9a14cc29901d703ac05242e585da030c172510f9f461e02886c5df0bb62d32885c5d50c3144262b08580a20f128426a84b69efb15847be51058d9e1aa2881c3c10b1d440632d882ea1ff0c6c343418f8e66063a87ec7f1101943ee41786e30c4143e61788761060943de3e0884aa1eb1ef43fb857f0c6e12d2879c07300ee215a878c511013e43be0bb81a6a1db1da440485f2a1d720bc40785f48edf1dbc7d1876a936f135c4db84b6a1bf144c4f449f18fd2150a4f4c1770a0d27262b88032936f1f0441e867c934f1efc25b4991906a19f249cc5710ade00ca408c4db096a0e9c22e84890a91189e4f486270d1a1b1c4f886570d92272403c80770ed21f2c40488350bea18ac33e89a709aa2642313c9e910221f5c40786271392437c4db850f0a6601e403b85f30bfe24e435e90e98c92141286fc68f21be204286ec07300ee0b6414150db86821aa2865c67d19df40241b641cf83be) (ReplayFast.packedGroup 6 0x19c47ca519f807a01bc1da878d0dd925462768950a16b42d4047519d8bf23e227f7c2271d8b17e4354495192a23da4338831b0d8e3b143414f5d894212d2762c0cf017e01a403280150046179c1138ec51b7a36a411f8f5c9d8b033c05f8069002a008c1138ec51d4a092c7f74ec5819e02fc120824505d63ada4a8c95113b30c6c7b449519d8a12240358065002a008c4a884090bce2762840c2f12101466e3bf919985ba0dc2730c4c71cc139161c58e44a32f22ec10a89529dfb01ac03480651b6e3a86750824b1da13b1627686711df61b1c3418ec51dfa25464a886710d8e1a0c2f380150046089c06780bf00d20bac4a488c513160b744d1c2151d35254633886c70d063bf42f380cf017e0bac4d182dd12a213544a649a3802a008c113806b00d2019c7688e671d36131c46482151345465682a83049dfb179c00a802313b3089c06780bf00d6019c17589d9048209147598e63098e3bf24ecc0bf019e0bac03280150046089c4ec8da10bca463411782dd12ad463616e88f093b317948c68215122a08bc4ec518d9166417e11788d69d8b19c427686c70d063bec06780bf00ca005401185e705d6089c82f8ec522fb08fc1208dd2a2ef4424881ce35060921464288826a0bf00540118227017e033c175806900ca3ce66de8f391d493b160328da91d8a0914067801500463e642f382271d6d3fbe1758ed49ebb0bac6e94f3984963b52793c98f045e23f2782c78d07653bee18d8efa9e03243c11789c69dfb179476c4efb89da3da276cc9a5045e240a764c2310e3204ea6eac23f1ba93af606780bf05d53ac628986a89d5b09141208eae9d1f01ac0348e818ada1712737c0150046089a72ec6a122ed38be1a083369c471184215841307661e3c3d24e218b6e453270cc4451a5b0e6420f4cf98a020612679c1ff1fad33b61a18f5c99d313c40b649eb8356040c09d49bb8746194a4d8c2b10461043e087813c9353015c2ca499589020e8c2104981905e203c2f7496b901e1f5a4b3c16722e925964048756927f0584192493b80d208dc01480d6926b20d43fb857e8fa31f440c6492b867e1aa248cc6750d79244e3328678800b1b44002490d880e3fbc20548fb8ac615fa477c62d0c5e3a0246dc1bb223d22e632c84391f021f2c13d881f0c4122d62b6890c887320bc3d78438909f213c40b48958c0215942f746cf869217ec04f82a28d0b0ef41e280328c070154054446b8cba07ea043c201010e11ac33880878c0603240438085068a0804065807b00fe1a142f485f90c1a0a8c15282cf040e1b3a448cecb1dc217ac77546cf819200a47eb86cf13e6248c4fc822f0c023baa367c9190cf620d441d87590e7e3fd445a8f3911b51a16301820101960324040807f0d0a3c04793860d13d617ac79746858c06032410080cb0c1a03240148fd70d0a1b3c79748618fe22082367c60112391a161178ee88c3717544f946038bbe180c2e582010baa27cc2768f708c0719d42ef82010b9609840438691010a0d1403d807f12460bdc2ed89e70bf20a9447582070cba45fa130c6cf0d09021e04283450402020403d807f1172021c14e82a5059e17ec2fc892b127e24d42ed8563042a160475e8e211d5a1fdc21685eb103e186a043c8ef127e1a3404391931289021e1008087126a1b3c2f386710d09021e00b80290af2089a042c085010e251410088ef0cd245ec301834b231219a432b807f00fa20d441987630f961a3c31a868d1a5a33a46798313056207cc0d5810304c1180e042820111de22548bd80c9017a00a416c8fd705ce39bc766830f1e090bee28e8546810f021447782010d9e218433886850bca24ec44a80cb019202f4040807f05ce0b641178ed31d9224fc30685eb1db1021610086030da202143388086810b180c0f082fb010a080445888891122145447d918d138123ee45881e111120bdc0b3919513f122464ba808b1122095c4fc489180f601fc7174603810a180c45882fb05ee1a444ce865b112223ec417880f13f2095c8a7834b0d96241c4f986750d7e17fc2f8855f0ac6279c2fb9102921b178c2c749078cda15947aa490186961afa47dc08100fa127c25190bb1381224606580bd093a080404286031162275c4ba807f091a27e412b8efc910719b443dc22f0c7921ce2b086591ea921b6040807d0a261422432c2b10df92186064885d80523f5a42ac48d10a5180e100867108d71b3c276868685fb0c0c32942fb8d22020403e82fb12260bf448689010cb6212c3e0890708d6441c28e85090a26219408f88b488d71a4432d84d5082344842a242fd85fa21941a389130d2201ec03e89010cb6241c20881a7022e43dc88344119226241c28f89010946196c28c88fb1eb6247217ec167122613bc34880cb018e01f429e8907203a147c3ec8cf910950bee042892304020bec0f0886502ce21b444842fb8d9e0804040807d121a143c2858649010f13ac3434085a2f6217443981d910c221944898085111a2432042c9010cae1a440b384a30ed23eac40490c309ee11ac0b3885500f601c403f807d123a095c2088e151cba33b40428087036618e417e82fb0be21b5430186fe90db01fc03e8e8f04ae2472430c85d10e60764436886110f6220c4c4825705ee33b40b3918d1301220e0f386570d221f2c41a866912d6268243dc87303ce))) (q (q (ReplayFast.packedGroup 6 0x6b47e6511b808e47da49ac5cf1269397634e8e5c9c470e3471150b3836642ca084c48502111b7e07186dea217193c8f950f181ea47c2871c66723bd010602091be99d306bc674444d81da1132842c0df210943660de911aa1830afc8a2502b820640aa850c34321e1425e06f90a084bb0acc12e441788d2105a420c2b5108120e603188389253144c494422580b608927f2c46123653ebe0e191c89f1f14648d44f5185823d927a2c5cd22113ad60de90969ba303b47f2481b81b6206a6d3c33f1f1d33e60e18cf899e31b1c8d84cd383863d124f4c6c71f5d27161618f508a8f151c4ad80a484df108c2108031074227a4137495b8036007413580d50841255635186970d7a1b0c32483310a0d24f631b84fa925305dc28448a58d4a1a8c451c1770fdb141c328833a8ea701d403b90d68a8f030c062826b00621082194c487058e035a142c2851b4e091475a4285847e09046e84281850224a445287af065201d403c851d0ea6228c27c89b9138a1fb428e8285091a151a455c48d0a852296194807500f214743a988a309f226e4885828491470ca4142807500e61f5c3ed87af0e6643644e681e111491d4e3a98329050a2204451868f137214cc86048a38cba438a3a9c329050a197403c80730ea6228c455882f0f5e10dc1d78992915701d403980770d1e1a444dc893d02ee33c41488cd28ea7256c1948285115643cc3a987510f622554885d0d9138b14cc4e6495b8652256a494c2812216271419482850d461a5c03c80731252436421a89cd0912410a494c7af1251442e19482851102442c860c9cd21b24304866510b850a1a8c34b807500f201cc274855d091210d4860818c938b0a1421486a30d2e27140bb85070a121924255842121db120435e49c58652197403a807913721a3c42587d912d3430c4c949558cba26e4347882e928f1974348882e9253197441786911279230e3258334914b063444048a38bf2277a409c5d30cf517ce41b867a86530a14194865d0d2e01e403b881321a617cc44a85f50bfe189c31b891911461474346882f1eb61ebc4d990d90a662712451c6971232147434685f9105e3d6c3d788a321b214cc45248998bc21a0c2e085bf05920f7c7db859290271a343c1c65d10fd0ca6346865d00f201dc876807900e601dc7a382830c2620bc3d78434850b197434b807900e601dc14285f90bee25b444c868d10fe17cc44a85f50bfe189c31c86750d7e0ca43a7cf4705050ca61a582db128e453c3c14285850a197434b807300ee25a42fd88a713be1a343a7828305b6255443f868d00ea01e403b85f3112a17d42ff86270c721da433a8feb0d7e0ca41ae89328e9f1a347a34285850a230c2fd881312d90a1603b807304320a143a78fa30eaa197418286350d25230e4558813a1a6158c40687f10f5308548c2478386ba24a2140c2810f06230c2fd88128f07480488588d500f201cc21a87a910121e0a900d10b11aa0a04309865900f201dc47091ff8d1a43b2885c2810bf2204e16c888a8f07434c470428191c2480c40987550f060a043134783a40609b440f860122150a06901880d0fe20a0444585f90bf6235446185630bb648042bf4281a3fe23a403980770f060a047ca82130bc22352901d1ff11d201e444a90d30c4e23542f085f91f2a1e0c4455201875e231a8ffc8e123fe203441b91890cce232a8ffc07900e601dc86985f511aa18ac2fc918923fe222a3c1c07900e601dc3c188e905061d3c3a588371012462431585f4a3ff20d43a68282a3fb0d7435f47838d2e01e40398077063622f414191fd0e961d444048783112a0dac313834b0ce61afa8fec07900e601dc2ff91fd11160a0c3a588090be623828fec5f911aa238486985db04da207c30c51fb8ba2084c88451f9857a08ea8fbc4b3024d47d60168019044d47ce19b833d06823e828f8c38103d547be0fa8238a3db193c2e251eb8c4244b433f51e987160f428f3c481058e18324d8c1f31361479636486c0a3c7015c09651e1875e160a8efc4d70942134261ad1090b02158c61a51dd81e20baa8edc33b05123e4a8eccc5d075e30da857c58510c3218430c4cf9822633e2073c0e7215d0896144858d03ee08928ebc5750065455626d9154a3670e3421584129f3707f47cd4ea19d4209148d94a0d8b6608ea4fdca0d13f608545014a0d8422084c50651d5a3aa2fa426b8c08a3ab135426c8bf0926b19942b089350cf5267e4cf898509b225da4cfc4db09ae267a8e9c2f11ea947460ca80a2a39f128c25a51cd8f7a1fa42a451cba24215222a7c54f0b714726281817ea38f08842ca51b7899646dc83751c58fde15228e1c55902bd41be0d984cb026d0a4e149906ea383068c35448758a3221d2781c2b905623c0a837c01520dd46fe13d8090a37b15b42c751bb907619fa3f3c52b0fce1c72296c79b0fc614b2725c2451bf13926122824b1c910e0e1208e4a86fb3af41c1837c8dcb1b9433f51b98ec20c2a8dbc71d0fce14b28dac6670cf93ee633d8fb9060d46ce1208eb29b9f08fc6e751b18ce21a0a8d7c0cf017e0b9a8d6c62f060d46ae33c86dd1065375633a85c89b8315b42c845c79baa37022e1c5c70c8e170a8d4c5fb013e11728a4c3910825278e0d59148915b22b4473821913c5469e41a91a58eb20c128d1c2151fe9468610c85849f2b) (ReplayFast.packedGroup 6 0xd2c1b18481132a2e8c600d0810c1a081c2f085928a4319742fb90c51932495464a85d30cca19ec41a8759261a1f2a21aca9b05c62f8a1c4cadd18720b8e246808b08690a0e7088ba2800f0d0c003851302ee141c32686511f2616542fb88a4800f47c432e840d1f1a4c6c0038423084a03540628475090200c41d182e9249a4abc1c487691f564b9c32e828318ee0b8a1c4c68f1592300461382db091a3522141cab518922fbc60d8c5b0d1e0b6c24685d321f5001e2fb90c5263647c432e840d000e4c3c64640078bee0d0c91a84db000e2b2460082db071218a431986350cfa20d441f88110e9a1d643c38083060a0dac14182070696095497f859487134a1c33288b51911001e26d85f708523e341a181870af2197418f8081081a1a3c25188290ed21f2c8ab88370ece1efc7d5877f24ae12dc79e90c309ea048408d816100ea40ac290852302d21c8c7ea87990f1e472c24783d3076a0e240038427017603542408fa724460d2c781836d06222daa91ac65d081a312434787691f5648d298fc2070ada4c762e58592a63747c463f8ad1180e1a3c16d91f10cba1f2c3bf8371180d4c6692a8c5aa40b19741b8922d240a1dfa961c27b061546f69548bb0a18b46f486247c78f8e1f52957c6c7255d4316363867123be1af41b190c4a3e30cfc8f886cb25854c5e3339286a4234844314863522c946967a688350c72469298ac62f22054c3e347930ea627086487c531186961b82987c7691f564b9a986c635060d4c2e56592ab17394c2679e8c74a60f1a34414530586760cdc162826aa423195c90853038cae4352872c65721c94c061a58338a5ff193c19a52fd9ff619f297dc2132505484694388290c5e484297cc4d918814bde32e90f89567197462a92c51565488e911826aa5eb192c2e252d7a5ae2ac2979c4a515551b86370867aa5e33cf46215137a26e23ea977c2cf06e14bb62528c42a5d73cf458f4c778cca199c63b52e9842a4202973cc9918f63cf464652e591f6227e44f87fca5c7128463352e18cb61f2a96fcf7f11f5488e2b89222a5971d8496552dd875e455a96dcfd70b894b6632d8f56a5af158c10a8580a5ab058412a833aa5a7128c8ab52d185e220ac4c852cf875e43d2966cfa3259718bc18252c982c20ce2963c4db173d4b1610c928292ab03a405048a58d462294137848112a94b0e1ae88c282f305e41b285070c921b02928c4a124a14b064008832a57f0bc433686dc9393165c2c883c713914af69548b84a4d749ac62652bb9c6a0c2a95cc3430a2210640bb88a30a0e194419b82c504d6075c01188daa56f193c7c952b58f0e405a90bd217220d4ace9288e10a563193c2c751578cb6455a8d3d1a71e85443e887830aa55f19c435e40a980a602a2956c4db250d4aae10c92a985e20c12451c5130686228a4ddc3a1137546e68dc8692a54f135c26d8c68a1f343e434952a58902035a0c8c73303214a8e26d92a1823e494a94fc053014528e626c8a38982f136460b529d859e0a7a92dd25b24a54a6e26d9252a53311d42ae5297a4b2494e4779252a52b135c597529389aa30924b2c9650be94a461038304a51f143c86d528d8c96369a945c47508414a263af87610f821a4c31984baa42b047c90a52878cba4352934d26919254a161cd847d0841230e46186c09483135c52052838d1a158c940cf7f0b01469e17891a693031a342b189809f633ec4883527f884e11d422e47eb8a8a1fac33c4fa99f5213ea93ec02f084d44161a29104a4f7195c32c8b4c99df0d3467752798d8e477a93bc6570cba239a93ac66722ed49ce016802f04e2035421349f18fa627c286bc16121ad49c68c8880ca4df128440244998932035a933c02524cd49b632f86cd0d514096812867ca4d7136461e526989aa31d2933c0d1084d204628c8835107a1ef43f78810a4cb1b2448c52638d961af2930c6750ada17228afc6910cba457a92fc7c10ff9497624082c724b924f649e86230c4a17d44b584fa927b1da48758fab1279081610281f70b2149761388031084d496e26d925989ae31b292bc5d3122549561e088b4a4a719f48d9c8350eb21ef48d952519cfe12da927c207074e1652926c6751fae1722925d1a70cfd47c61ae91f0a493125c2ae52478bb2400a922c8350cfd46b63e58829106a3e8c8d6867aa48718dc87552418ac217348b951bd8bc246f291fd0f7097548f6136881f0c2d48ee2b187a8a4731d5c18252378aca43aa91acf3d188148ce08f92319c2248be8878370a0b7177482d522d86e24026804867a936f12844db522b803a089a914c63f0d5147c636591f0a20b197c882522785e2241a912c7eb0cfd488e0fb8594a443047c883521f89aa047c8e69106a43b033c019521b89ce15724dbc11f136d48661e08594936f199c4db52178f8648563b08e1099df33bc7a15213878e087c2ca52119f460c1a907c6570cb62caa906c1b701ad482e7d18e10a4130f1c22e520789aa31ea875c68d21d5481631487caa4070b7487d520189b613544d551f785760baa8f9c8350cf146c632c91b0a3e31b0c360867523cd477e33886c0a393041c09651bf836e07aa8d8c68d236146ce25b863b060d439e34890e6a363158c875418f8cb6047c0c75003a00619fa8d4c6910d1a2bf28c2c4db09aa2cda8bbc4d921a945162e691769f9b)) (q (ReplayFast.packedGroup 6 0x10d49438667171123d632e8b9b15920bc445487611e05226e32e8fc5155a20a47d187ad16f912a699f8c450cba260c6304045878e011425484db09461a3c32e8343109620a421a83890f821f647d18837074e12dc08b811b0242226c47a8161135215ac177867f263a0c1247ac4db0946126c33e867f1e824c7c63b45938ada164a44dc3a709b60d0c2bc8a79113605844d48f41263a19fa44dc8f511f2136c861838d076a1e2c369820d1e8115ae1a18f928953226c347865d0952260c90e8ab90cba1a3c4c1884b0fb2128c24d807510523e8c3b48763030e0c7c8158b8b05e23d541828fb5062e15ac10b80610ad1260e33388d88953197434784a89137496492d46d98a3a1b0227cc42d0c3912a64148fa315461eb45b944a789ae307a022c68f0686061c36c898326a6103c32e868f10523e8c18f84f9113a226c53d82f10cd24aa47da8045248618dc25384a921d604940f89072a487197434788291f464aa402282f110961f648e9856b0ad113e620793550cba1a3c41488371f461da4404884b0fb21ec49ab82f10cd20c1433d82072486172c1d385930b2e157c32389a90d2e17bc0b085ff09f2147435e5357881e1974347884b0fb23cf45bd53558cba1a3c42587d91e7a10d45bd53538cba2ad45c2898785e220a47d18f0293071a3c32e8a9f10523e8c3d68b6e8db31a3c32e81870af20c7c4c38983155e314460c840f109620a43d887d91f462dfc1788669060e0c1410b820d0ad218dc25384a921d61b4c13c878b076e10da2b4c68f1eb6201424d81af0ad203fc36c5351a2662b8a994c4f5265213ea9a7cf4315c94d3628e84f4a6971b5c10692a8a63b081c98e5349841a1b5a9a3c68d0869490e2078433086e150413c924309e91b660b48fd50db13e5e7cb867ca68b3d5c89c4f9393523e4c982859500361a8c0525343985a1a6c640849b193102960d380e901494d06251849aa67f1a3c3468c7ea64326a47c98590a4cf22a43b083050c6a18bc86a52098c6a0c127e2c68f0d1a3122372c5190bee026c90444b98dca12e2600c2f10cd20c4a4d4c64f0ae24c12494c343066e0ce499082ff24cd1a6e64084a318a50f1e60085190bee0d0c7e2817712521acc19b83390ca2193c180807f0a161a6c04d83c71352069a6a4c0c71a914ae620c845292534ae44944fc587823f12998c06500ce057a990c07d003e4caa958d31b0669499e9989320a49b01f401493049f8b30042fb86cb238e49342fb851924ce114c03380650046471c93f831d06863f140ca815f260a0ff4958524d980214642fb834324fe493403d809b0c961ab49118334a49b14642fb927f267e01ec04d924d2641488e91180cf04ce4c8299fc3430c9a1944257859502e63e4a8e3c031003a15bc8e352e78ce20d7494889e9090e14f406392e693e3407428f89f0a67b2bbc574923515cd4cee211933988fe1204957532982c24ca299bc68f0d1a2cf299ac6690cce2b9a999c51f166d4cbe032806b017e03449975331819e09aa997c49d08094cb632b9002a6570cdc19c807f26354ca628e928ca6474c3c32e93231f694c9e03e807f06714c962438f72a64718ec178930ca6430d0c98d803302e64c1298dc2ff060200ca739ce73061e3b4a5b2c67d0cd2199c5b252bd86720cdc03f864b25793ed632e8fb4a51b4a34948531985b62b72987c68f0d1a3232986cb9d17262de45d8851f1eb548d62079234a5ff1a3c3468b9a915320fc454527fa4fe116a973c1c31a914b4e32592b6a57b1b2c1ae8fa706724ade16386bea43b199c3348b8a8d3705dc1a18c0108361aac359869b243a3e9a94bc0d50a793e8619a8fa10ca54a46365835d0d8149863b48fab0935496e32e8c7f17461a3c899525587321082926c66105fe15c432952358a3e27c479e52318d1a4c5a8bbc1610935431694885929f37163c95b85969e0708441824d4981a607247d34c5b8bee4952600c6610bee33b24cac66922ed1a260fc82208a8f058427d45218eba1fec3d4442583ae035a141c65d18921a3c4148fa3257906462768688800f19742068007074e0e6421291f105060f042108f0301aa031423a848105d24abc0c88a05146a28bc16d848d1a92213a0c8d2a303223052141c3a70cba3144527811f25120a0a212c00707320e9c32e8081068647c41e09285084a108428981771146229406a84811f4e3e6c2a3826b040a4abc1a59261034e172c08b85212512496c3d9cadd17621eb610892a88a432ad45f78c5f05b631dc37044358cd24a1a1c4c68f25a50b8e3e5877f06e1001e206800723e2148462d8f03132a047c9518191086a1eb43df910717f1064608f840d03222a9c246921f157d064616d923103221b1c8ef834b16ee0dbc17187ab0efd064661c8389011606443d94995a3e2148462d840d1e06281451782db218a297436391df255e0d2c1b18481132a300451150c5946a123426d85df23d53c0e55a8c1b147a2fbc17182db208e1eca62dd1f10bee431462d8f0314ba2b7460a811f05b648c45d84f0389b64a842fb8a05145e0b6c78186290c6a19f441a883b107e1d643718787060a0dac103834b0b2a165c32385cb0d8a48162ff86189e0717dc943866524aa296262dc5f7156a2fbc62f82db240a174c98c4521a3e231445688a4f180e047c16d8521252e326436391df255e) (ReplayFast.packedGroup 6 0xe9406380c9019630d21d2c6c706860e941dd80d307870d8c29e91de87773e9c1b28c34874b0c0417f9339074a0eec1e18f82874b124c068864f0ca2146422a809b26360f5c1d24c358a7a18349574bf3868640aa221c5190f8e2c4c32890bb083610fc22183db02ae100a589c5190f8e0d0c926930506760cdc01182c506ca10923e3c53908321422267c7c7099d2b6e23f853c8933124c24c4ab392d617ba150c06b054126a64d49138951f0c142e58e5a8a47001c363865f0686148a219c40f0865148e28990c485070d0c1e3865f0d8e001c1a184ed19e2172c2f285fd0d52144c14188b90a462c845568b01188d22e66448b3d190a2e6c441c21505e24512291c65b0d1a1fb444188b90a462ff245cc68d215d1fb659c92fb14d50a0e67885cb11721fb462b8b29042a0a0a3f6c68f20e62a3c32e8ab3110620a43f687f125ad2a3e5898b2514ce2c9c24686590c0227b245cc68f19e2172c32d8a8f117220a43f88bf3091a43ec56d8ad705b6303256dc3af234215fc2b08ada97e730c410a8c3491732c6c5a58a73075e123445c4a8f8946196c34786c719e2172c5478883081e2fcc3e58f5b0efe147439791de97e7196c5f98b69244e302a5f9c65b075e4b1447d8a990fea202444a488391064b144148b751f461eb2547c4a30cb61a3c5478d49215e29bc2468bf2a15f196c1d792de9a932c2c5318b0d075e0b641098601215d2a3e6a48a8ea18b17f4354507397d62c0c5488b018cb24b12547cbdf151e4b1458050478a3e1512815d305067600b401884af04053e6e1d792e49f2f27a47c9c2c704d5187e16c861e9ee3179c6784f418d1a212a736c667219122662b688989a9329943e5881f05b63d841a589e90bfe186460fc5cb10392fce4f68f5b0bfe14749574b738cca49c444a4b6581aa0b1c5524b618bbe0b748f54aa7890e14f2552c6cb1cd92a8e2ff834b13d12a868968620953f0b6430c4a7b9f921e5a53cc2db104527b616d916893a33eac27b49a98faa1efc8e7499589da0c6c7b84261863609824adc1770d2d209e3f788269107197454f8aa714f22a8455284a305e215943008882800f001c47cc5e71039229602a81a6903b13b467847ed881e197434687691012212c3ec86930ec2159491b85ef0bfe4abc4f4851d069613d47b0863b04ea0c12291c48d240512e60168031095d0f1e34b817725cd09be32e8986841b16a40b4c8011039011616b8618800f0f1c003920f008a2c745958b4716a6123434691852395011602283c7000e483c106898509b605a428e826f0d1a23d49a8426f963623e45774169868605dc4d485130a0e1fb44368509093e12ac13788a512b6034429181692446045c2e583a7097126165948ae5163e1a344ca48f9891a19a47cb420d800e2d143468b23241e0832003c04502ee0d0c34b800691eb12348e5469786ba4af2003c65d078e1a5c47c8985000e30545f28bfb0d1a123426a91ca800f0f1c34b88f90cba261447a848d000e1a343e5877f2396135480b8ac0800f0f1c02281770d2e23e4289898511ea123498c8c7b09aa001c28e8543208e1fca003c0070a1123d632e8aa911ea30e24c2c65d18be2adc47a8bf091f31a5c32e8ad3193223d460447b388fe108234bc045078e1a5c2b484db014a136c3d9848d16ca471441e47b397c64d1c5b045698cba15a426c8c4117ce23d45554697878e011432e921d0d2e1ecc26b8c6d17e62ae447ac68d11370b6c17147b38cba4354052868d180d1a5e1a1804502ee144c90e83c7135226144c48aaf17d20b6c3d98d490a72226c34b88f506720cdc9698fa691eb0d8c212489b8686198435485230d6604ac99583bd238d1ece0bb85130686141c2848651114a4c8419b85cb262115a60528bef268e2d8a052c65d02ee144c1a192111152045c3c380a500364c141b686510696142c4ad83388a4702940d3805300aa165210bc68d0f950116022920f042e2cfc254cb21266e260c5964217808a085c59583c7163a2d1c90784a316a64ccc7ad4217878e01149078217266e12a42918569266e136c2469133267915ae28e85428ad3136c99b93508a472c4c207884b0fb24baa254d3371652136c8998aee87530be48398122842f2c8c99b820d93062cba0b4d3211f360bfc1808684808b0f1c02281690cba4c3c56588291f461eb45ce4169a61e197442587b10952128c0b483a9041a085c2078f5b0a8210cc259932289830bc47da42178cba20a47d18aa90f5a2de2106d30f095205a41d484a30cba20a47d1884b0fb2061c18f8c2d13aa27445698f5b174a4aa41788217041a3ed463784c10ad10ea69038c9882d312a4251865d261e212c3ec87c1071212dc08b811b02421ecc44d81691552103c79e8ac082d31974987884b0fb2128c1d388f510523e8c1a18187063e23e44838a7b09360ea47ad816100ea1474291856b02d2192c39189ed0bc63a3c45a86970d461af436081a70c12182c1b290be93db27b49a54a7b986e15b42f190c491f3128c98648f585de0bc42b5917716f1226e1d384a30cba4c3c4148fa310961f640c3831f185a27544e88ad326860ea47ad8161035e15ac0b482ef060a4d2439147b38cba4c3c4148fa30f6512a6987865d10961f646298c5f183a103c9784045808a12a23a2c1f10dae1d1480d44a98952226c26d88f50d1a)))) (q (q (q (ReplayFast.packedGroup 6 0x32646378b470d362e942b18e34814b0d0c04d869702ee004c99f8659050631446298aaf187631145bf8563243a12942fe8b228027026c1a1869702ee029409584db0026040417c8b9118ca1a3c21a42f98cb21a342b182f909460ea47528a7c875319a496842f9886a2e22080c4db06861a5c0bb81610cce432432c923115922e6c10c82f1060a1d84454401389b60d0c34b817702c20d743658659266e4cd40098b35165a158c25189910fa609b441584f705de147419a86c304aa17fc2f84013a66e136c8648b3d15d2158c25084db06ba19641a188cd11a23d0c41a87bd04da20ac88384b505de0be408083af075a0ec419a801304aa1e9c2f885f508da104a095c0a501360d0c34b817702c219641418187261e04ac1d48ac126262e4a1d4c4a1261e19641d48563205632321d4c829109630d43ec901d173904ae9878659166e2cfc47488e516a62bc48c284a10a3e40742b1866f135210943ea83ad076204c43df88050752441a052c09b06861a5c0bb81610cb202940958fc50cb249d432c8aab26262dea095cb21163e136480e87d5106e4d3a052c3430d2e05dc7e282831a92310a04dc09b0506029409585690b061a342bd458395a231b45d1821909ae469a2bdc6591052260c7d18ab925562e2a2b4c09b050602940958659168a2cbc3468982825719641418c9915a62d1c2ed92c4814b31446298aaf16463d2c61d409b930a15a432c812b09b6026c052926704321fb492340a58ad22614095809b09b619641418007266e4434801409b89b619641a181770a2615ec052925311522c4c08b87870ca2069c285809b08361f1c1b6457b89b619644e78a73256a22a2095c5690cb20a0c095930f152620a47d187f10af6135463d8ac10432160c259830a8af71964141930f152620a47d1930b15860e242b1857b23792b0e32c930f10523e8c98584a315864aa461a821915812b0e9878a9117252a4e9878659166e2cfc8c28a918a3e1042095c9850ad20a0c1a18177152204ac5d88add26320bc410c908115860c12095c2830ad22a4432c868d0ac620a47d187f1025608645608bf3150d04ae14181770a2615a48f092a916f2248c48f8b130ca204ac2854a918cb22bc459b918516a619bc250868d0ac6455c7aa83af05de2c4c58e49858ad2261426d865915222f9c5498a9b14ee199c250868d0ac60bc42ec91aa97cf196410c85d922aa4b143348b6a95232c3c4e7d3350d1a273a4c2c5690cb20a0c5fd8c15162212843468563105230d45b6456985062a445f3856913093d2e10c85630bb2199c7a649859f8a19644c284d9163e31045558ea58bb24b124c2c659248d15a61418a9117ce19644c2856916260bbc75285d9248e492c346821915693a960bb85130ca2142c040899f02552c4e0bb8b1297cf19641a18c43156e317c595868d0432352416d8be69a9305840bb902b18952f9e5c3908125522b0e1a5875d06721d4412a827e95232fc45f38b0315222fbc8ea866704321764547c6791e96463a4e7c65921a9256e96a849a897739fc25d452393a21d5a267c1dd01ad109626784f685ff2a3c678428385fe0a0c0038b9f189a0bfc1418007159a3244346865b10523e8c3d68b4085ff0a0c2128b4517462b4410c82ff267e0bc432c917e85ff0bfc1a1895a85ff0a0c2128c0715a20d0c16d82ff168a08644e78ba305e242048a2834b192a27a43058fa702de29a217fc523050610946038283084a2b441a182db02ee2d1410c8b1317460bfc98090808fc702ec3f1852a90c3176c16e8861231d2a8e3ff87f70f0e207c1b58aa30c3117f610c82f1232910961a1842525ce17f2290c521060929a636391df14d214f22fec2830cb21a342b184250bfa35245368ac315022ae42518e35986a20a26a4c28309da1a3432c8cf10b964b141e18b088bfb19646228b2318762dfc2fe84a50cde0bc482a45fd955e4aac5bf412b8a2605dc1a1841b02564c6a212c5130cbe001c1a186c70d5210942fe4c3585e219bc4024bf385e219bc9374abf8cb21f2a54ac5630be122e610a88b892531a3496f47c7869624a2095c12b0136069a1e3c2db0e9d0a0e1a183c70505109628c834302ee1f1c589865105fe42ec86f8339010214ec1b18951084922e69548e35231d1fb6347868d1591110e881918e87870b6c89883bb8f960d2c40f920513d10cb6347868d19090bfe17f832d1f2d0e9616389e885070a0c00383bb09da0e940bb816f02c233c42f285cb0cba0f0c11d8c3514d20d2c22187ed11721a3c42587d9203a2fe48988abe8fdb19743468fbd0fda2fcc54984d515292fce346865d258a212c5fa87d920392a561118a9714ee2a6410a822f1d491fb632e8a95258a2ff2221c65d1f8a110c5f791311569110e839865d1ec220a43f882db25ad0e962768cf10bca19c436386870cbe0e9467643bb800e0eec5878a7316960b6c32c84ed19e217945a7822305ca084c8fd8cff1efd0eee00383bb02c205dc0b784ed19e2179467885cb0d1a0f0c61a823b14d20d2c5f9865b0fda3524221902b9eae40727a0c5650cda180472dc22f0b5135261118ae114c62c345828b0b045e084c26a8ea497e72c945908b1f0cb240743ec8f4087871b1c06a83c294d31b1c4f4848723bd110e8988a6887771b1c32f828319da19c4276881d0d0e17941d2c44317e6) (ReplayFast.packedGroup 6 0x168603380650b421b746558241060922de32482f311da437c431922111f9132633a806b00d2019c25084c91e4e39aa188c8c9014a43ec4fa851d0d961364331867d107620cc4038763116e417c459867511ae198c18b83110c720d2c36185ff0bae16a245bc6630cea235c459851d099608bc26c867d10661d8c41d880722060d2c1ae88b7221f0bdc18951038d961b0c2ff90ff8bae16b287dc66313ea029446484d90cfa13647fd505f916619d482f49f593ea19c447349f593ea19c448f867513de26ac865806b00d208bc777815b1dbd27d633889ab21f6247c33a89ef1332198c26590ff220615944fa510380d2019c67182f1094219744158765062d43fe33a89ef045e247a87dc6711356432c052899921f61fa42a250fb8f7a441c873c11f21b3076444250d5874e1224201505b80d60194202843f265d3c0626d92fc9d1f44b433d49d380d601a476f84cb1dcd272e34882f30db9271e6d985a51bb1270e8ae8678921f0bdc1a6831291a72a541038255053d02964e388d312a2274c74780a50bc6270c4e5856320b619a44874e8f8cea271a052c95113a6177c46989c700d601a42e28e8f0abe270c10a899f01493bf61678207047e3bf24e3c9c71bab0344067860c938f271c4a889d2938f177c6ea89c70cca462441d880721b23c044e385a90aca272a6eac06900d6170c2f189c31baa157c487866921a9436630089caa1ab416c46950cb933e266426a89d29593027c56450c98bf6484a020c0dd0081431607490d895431b1c5504a938a262a4a812c5f9204942f632e927a9fb719748e949078d1a241a279c68f09e5226602f8fda870b03b41c244578ce6226222ac4570d4611524f1c07513c542be917876a9fff1f2c414877f1f464b0c1b84bad85c20b7c06b4aa18ce21af416691de926b19d430586be923b2a848c44687823e1daa2a6c6c9123a246c2a689350d0e1af48f281bb059a2eb45d8921b01ee3fc25d6c9350d0e47940dd86c90d7a0b340f38b6b0696153448e891b03ca035c23d86090aba134c5d646878d0e2ec429992ff1ffe20d4839c6570f953ffe5c8866720e619f2343c68703ce2daa7d2cfa50ed531de35f82c70af60ce4088817e8d0f14cc5c2865b0d92154449a868725fe14d429b81db18ee42144f44c77970a247448d908118ee079406b4c7794460b2c0a8815715de047c16e8d891c9e0dc4120910e975b31dc86549358ce22ec40f38b6b0cea2eb4331863f0a9a1b242e9867b106a20fc3ac8787202e2a1449a86a90692436c5118b5d15de3ffc3b549358bf217ec5d48b77126a0ebc5c2454d83ce2e1432d850f25fe2dac2a6908586963ef22a6c54d0a1e4bfc5c286c923ca477c5c886630cea2ec426b8bad0ba6439220cc4190a094206160913e86c30d841af80d6a0e72e1426b8b90a0ab01ec040845aa05719243258114a04b15c410e8590a00705d409481a69fe700cc0b9932a84ff095c13f4fa784aa421a7cbc07d00fe0cea7c1c1c9066d2a4e0ba8a929eff095c1914f5780b6163a7aac04321093d2e0e081849d5b00b485e4ea581fa04da736c2c504e12e6e5cd8a7484bf17ac12f475b8eb60c1271ac65d241d37a658882111539372e16482369b2f132c4f14ac38a2612b40ba8ac30f66142a561c5131586141c21081751f0535262c192e3189505c60b8850698cb00e40374b139626368c7568e9c98c30bcc8a74c478422094a622c2111fe92e6e57f825716a52c4e5cd8b1297e7365c2658de897cf0b2c11b4b9b849608fc6d94b899bbe2cf678582451dd12cb60d381cb03092c8632e90e696273b347568dca95f7145c9364ad789da1a0a539ca731d9a09246e54ac98a3242a2561c5130a092ae617982f116b52aae1178c96952712b42834a73848e09446d948d98cae23624e8cafb045e2b7a4e7c2dd10450d6e16e8b1086b30d641ad49a98692025417082a2932310fc35449878aba14d40e749858ac617ba4c1c2c7067125ae29990de91cb084c43048cd93a21da2454c7a30f6d1fc633986cd09ce1f1e2f286828d371b3427590fe8bfb0d0c1b2816f066d17d60ed80068be3128c979458389464bb22bdc363256e0cd22b9c96b093515a610891a689ef195c93a4437822e1302212c68d24c10ec698a8580875315cc8eb42f98a3a1b0a052c0a50b010a0e26d8b7c8257199c3348b888027020c21b40078026001c141812b189a32443468657130631a2141c12b0026001c1a182830d2e05840bb832d05f2136c1d48b971cda2e321d4c6690752432421a8b3087534a1c59c42f9800e004c1a182830d2e05dc19681610256195c623884b0fb20be2141c12b0026001c14183a915ae1a3432b898315750ea6095800700260a0c26d83b1084a31cc33383a8884b195c346913315da4c5c5c643b18cae3034346898317e90ea616d902485072c941418b8085f3407461e42838cae315c3468987156104ae0098283000e0d0c6498c59193e196c346812b0d2e05840bb8c871eae407463a412b800e0a0c56c8c9f0cb61a343e5877f202e303a080c4db0cb2499c3e583890afa4912052c7fb2375026e32c87cb0ed24a0c40f88090c3209d454a4013814a0d0c04d869702ee004c99f8659020248740958c6d165e2e2c630856305e23fca095c09b00260d0c34b8177014a040499f86591305040699f86590506)) (q (ReplayFast.packedGroup 6 0x454e2ee9080a0030d04800826525614006019817b26553e066a083e11a85328e1d788fa925324a45954c3d8902141261dc5d90ba62d22494c3af1639047608e865f125249ec58f4929a00230ec25986610cbe24a463a82150cc2197c2c28c749253047426d89289877198432f8c3d1885290e2818f728cab038c0708d46823b19540a38ca3023a076c8008c3b0966290c10a8f8098d3085462c4c3b823a076c9119001187530f661e9261076119560ed922303ce0474800865f063a195461dd26d16f5282e33491532551195680084d3022e195208ec1e72002134c08b865f023a0c7458f86558966057c6a983fb1abd04760ed90010cc219540a38145163e2cc450584b3023a354c6af8ca3196e30ec1f98d551aae118c071806f0dd61e5463483d2a4f746145975275969a084c53a52719682084c5364acd842a0844566526f8c720c12936c6690cf620d43ac92a924c3198461e8215163d496e3ca87c8a49b19846268215164516162c287ff0ec248247c05049a092338a925c53f093949163ca878aa48711141e4523d889642e26b2c3dd07ce359285ac0df19c610b485a523199960f8465d522f83623a92634c56122e530ee6af83e11aa524a6330865f0caa30ec6378c69096624a4636522781c640ba911c65f2445290e3308a431661488e59b865f1886047c523522194a2047c629521d933e26aa097c12f02bd290e08f8a42a003198432f85df0bb631d24d2c0471349396e3368e5a9cf73ba473d830f1e35311e8008c46a43706f40db928ca42720043ab436b869a3cfc1b582552539484634685631fb5483e3488f6091a70b3c4695207a29a1722902c213231d47ee1ae8386920317fc48051eb84320ec287ad0f523e5443e1328f8aa10308541d84f838d1e20a276bc5f90b21115e363845713d13aee24390809d53070c7c14dad845e443a2e3cea90b8e36b2754cea9048a090475d4ea99d52092c76b4d9580ba017c0318d94a3c300c4014802300360d0c95851df83ea42da8ebd2af211e27a28eac50f0a2e05fa8e9c6a30d4e0a8a8e5c4a52305471e3349188a38b17dc2cb410b820e042c2834f179e2e167c76d51c18c1a121c36051bd858e09c2487c66d045e243a785d1bd1d7e3c2c11f8ee8a37b46f412682431d9946f675782471d390d8636583610d8146ee07b855c9253176449451a18bbe46828d5c21104262d328d2d1a515da084454151a5842a084c52f4689809e1a228d0c5db0baa327242ec85d01ad465601b808ca2ff040c09b5177872211a41e7516988ea4952192c2f70649459603b80751c2945863c986faa2bb013c11382210bf2163a526ca1d045e29328aac56d0bc216428a6c1fd05863f5a899c47d07360f6a896c3990f6544862e985aaa207143c2998506a1ff0b2c11d45318a624a6428243b1a1fe18ac1d850ffa34a19ea87dc2cb229908a602d905704510e8e32685070a160e8c3d950d588fe107a3efc52b02d61c843ef48d38ac61fec40788d30b01433e91e85eea13f1b3483bc4e70d052cf60368a7316793c862d2859d1e41417e13180069fbf06dc03e80f71fbd3dae0db817c882706948e04093872211a4031807903561c1c37f87a70e861bdc209901b02ce024a777c19902fd07fe0ff82389db306cc2618ea49cef11bc8464e7588c6131c8464e6b8e2a3f240934ce388d20e441e649f5885e427a4f7c10d1f5d274e051801d08411c2e01c870a86e70dec1b986a8936b06cc83b49a5871612cc1d9498f891a1df236cc6d90a8925063b589379cfe441a492c34b0db122de10a914489a31e6c7c28136872b179c11382eb16250c463388311133e0c4486589aa86230c4405280cd017e0e54268895124ee07ac2a288b7224121a6325864910d122de32586490d1e1a444de894110d305dc86f8343219d13461ca84d10ce226aa268c671072a0c4433a89ef0c920c7448f80a50a3e26f428e80cf019a01ac034806709a239dc76f830f116e0d9c86f8f6a89a301a403384cb045e39a21cac311126e22ec1ca851d014a198c324898f129a23c417891651292047c43490df09a224924c7c0a5129e147c4a6493f9eba43542a449378cc6246e33e883f12131e1c8cc48c1891a2302476c2f7127d22de03580671cea132c78b4395872a02922d0c17706860cda188c9f5014a267c18883948993059c80e43958cc64bf2188c311014a27d426483950cc619d426c867d106a1d6428f851d0b4226d445b84d1126d22de33a89170c92437c43e898f0dcf047c70845a18cc6136433e883b100e20d4265851f0a3a168437384d112591b9e365835d0d8617fc33a86631e4e43fa2d6d1f10a0916863de84d9220e047c2d086491212218c86f84d111d9168603580690b4208bc0ad8eee8b4308bc4e943958d9619d4331890305e2267c33e8835107620cc3de88070ec625dc48189a50366147476c85d706260d2c36185ff0b5a16a42378637072a12dc1e68f871d4913de179832489a31a4427b44c9862227d433186750992240c4d282f11db2175c373831689931b2c33a851d062202944fa84d90992245c17891610696375436144c9814a147c4fa84d90a3a0c4433184c90cfa20cc3b184d105e208bc18b44d18cc6136433e88330f8a134441a87bd0eb2195c48488b71236198c2d0491b80d2019c67186dd0aca246a655c48d11ed) (ReplayFast.packedGroup 6 0x51c6fd49a1849637ca4c4c1bf1be126062d2838b08e20f523b7c76f09ed2586346896092f72fc4518811f162105c6289817092c31a3c3488bc8928b251472c842f1c092516218842b1c05248e3308f5291b3068439248599af635ac2d28d26902b016c1e4473b81b64082392c0510259186e02a86610c351a2602c812c8c370e6492145ed8cc2006c82b45c7823a13ce32f85c709e6135426c8b2a89e7171c32f84f32499171e330865f0b8e493426b82151925171e330865f09aa1364634452f890a0f6a27ac4f50b3a167c6b644f59a52166c68f44f389ae2d1a268c00f07990cf61218ebf1dd209046ef4243867a09241218da2867b3a741278db2864b29cc5c4430d822205f205dc5c7064a02ec18685c7064a02ec6d043258b8e093412782431b610c361238d9e85d3199c46c425b84b6135c26d89a084b725ec26c898884b312342a441658942135c25b4163810201fc03e8339067a1a9c328850a8197047c7da40898a2e41a200fc5df183e007c044808100fa26740b180cb02ca2704288850882cb307c4ce8259183e05949414259983e27e4346801f13ae196c24489af09aa147c42940cb93f2032c01583db12ea1a344eb80cb017a020403e849d091a09644e0850d0a1226bc24f86a309aa455c1d383af116a279a12cc081081e3ccc28f89ae82c70224065802b02c60f6a0fdc40f156613d20b2c08100f60f0422a4163983e27e44ce801f02c6147434689d70cb6316c4d7897509aa21520b1cc1f2505007e04480cb0056007c3f883da82070cfc7cb40c78cb22602042c5fb1ebd007e0b18089018e009c4fc89af027a007c0f08889111a2704081834b253202140fd81648207078444484a51246040c1ae8945010a059c19281fb1f5a13ea0fdcf77081e07ea0b2c08100fa251410081671d2d040e03e9299128a080474a401f93f22584491866f0192007c05e80810056005c03e86750d9222344e081650d7e16f4081834d128a1d1c99588b105d21a9416d8f771ce5040e4b080c9017a020403f807d020622c417482db1ce23be47498f0d1d9e34f418685ed09e5040e3a38103128905964b0868d0192031c1a5836711d619740b283411ec20b3c75541fb8bf625d20b2c8eb0cba44c445841638112032c01583da82bb192c32785be820723ac348865d00f601fc90781fb059e081c14e4089983e022205dc24904a2093c74d408981960324063801f017a01fc03e85cb0176040c0f08089128a001c7c5885d13ba186a044c9f90d1a0224127846b11d5040e2e58089003e031c06580bd0192057205dc0890176251408180cb0192031c00f80bd0b96057642e831d05d62cf2081c35d253102ee4fc8089049203240148fd7063e2224044805d0192031c03d807100fa02ec0ae816308d20e440b2825904b6248c100836712c20d347148e8901b600dc081416580f601fc03e8e851c4a06240a88e4c82c7020403d807d1c5a1c94746415d80f601f47158e8b03120544729410382c6059439d40bb80ba020403d807100fe01f47708e271d0e3b7c76580db006e058c0b284690722096412d873a812717dc1e09054811313442e58d990112456c049808706ba1d1a049d16f011313442e58089012602ec08180c9005208dc00b822106ba23e418e8f0a820701ec03f85f91afd03763388ad681770324063808706cd024e26880c90052172c7eb852e81131344040807b00e201fc03e85cb1b5e057465e8859124627e44b08cb10d1245ec4a28d9d069a366c6e38d811bca37346c9825904ae096c06e8469072206ac081809301761cec2078fd5011205aa344c0c900fe01f419c88150d4a1a22658c4d113f21a344b08923019201fc014807d0b9627cc11b8cb11b6a251419e833911d6193c3528591040e43e26dacd9d069a167c6da4cbd89a2032401485cb0ce232f42b692da997b27a406580c90c1932c665e859f1961367603f807d1b92378c6ce46899f6e37020aec5cb02ba36bc34489609b5f01ec03f9299010a17e41a282a28d13248c33085cb06d21a244a2834d1b5d1a2600f80c7019602f4064885d00fe01f419e8747063a194432586891e1536be1b4801f018e032c05e80c910ba172c6cc89f3063a3c5a6ccc0bd003e031c06580c910ba14be2b686750b89134629784d09aff0d04151452f8a5e4a0a4eec64b23d920562e1807f00fa0cf488592f48a5f172c0aeccf102ba3e52268d04524f603240148237010201fc268852f1b5e36e49558dc308d20e442cd82b50c0e4a7440a452f8b96167c29744d189a2167c2ed89dc8a5f20744f944d1804e031c0648029046e134409e8d8c89a303240148237010236e4234807b1afe01f46cc807f1b5e018c06580c700e2040c0d5852f1b7e1aec6da82b3064213442638dbd0aa214f4277816d1faa02ec06e80df1b6242b46dd44d180fa36640d58103010236e42688ce28a5f01f46cc81ab010236e41c88469099613c429787e10f320f32955cdaf0bd6370a94ec799079d4a6603f807d250d1d1e03f807d0e8d4a1e19f8338a08b4a1c94148399072411467452878d8e19d42e58ad6a507176c4f34de38642378a7bbc08100f622344e0840f12ea125c7bb527b819200a47eb8db7002e090c1138da4939317dc4e4526d806200bc18152618bee163a903c56d240d488e346865d094a103c61a880d0bdd))) (q (q (ReplayFast.packedGroup 6 0x1c1c7018e090f3e0e4426583cc82bb05b46ef80f11bea05740068e010042009c1ab845f08c6035c70280f303dd05b66ef839f1c1a03c46fa89dd1bde06ac0068e0101f600bc06a82cd058e37f46fb830f064209740ae816d08d233a21cfc0f11bea27746f785bf0a9e37e46ef8c1f0b5e35f4187839f1bf9153e2df80d5001a38040788df50b4a27746f781ab01f60d5c15d82bf1bee37f40f98d9306420c3c41284c7108216bc7048e070e6e38ac3908e050a9e05b22dfc00d1c0203c46fa85a513ba37bc07d8021004e0d5c2df80d91c56377c18c80d71c0a37e4187847908ea37f46fd8e091c060dd483688388b7f03c46fa8e7113ba37bc0788df50b5e37ec1878dfd001a380423881ab016601d402f87070f3e1bfc39085a501f600bc1ab837506ce0c7c0b684ef23ba35f41758f99018a381421390351c0516be0068e0108e2057218cc00d1c0227746f780fb0042009c1ab80d91c56035c702847908ea38248598e0281e303c4089c02d047103c60168fd90b3237f40788e0b0b66044a0aec9dd1bde01d40d580fb01662262089c00d1c02383423889dd1bde06ac03a805f016603ec017802d0e4e37e46ef8fd7229a1bfc38280d51bee1c843f2832102da13bc2138e03022317ac30340f193ba00340b085cb01e20b2c11a40f1a05605742df864d022900364ee8def022203c46fa8dfb061e37f40068d7d063200bc00c8021004e0d5c667839f0c2237e41ba83670cea4c6c12482411c1637cc2d7865302260b941a091da8c2300340f7439f857e392a078c319005a16f42db90070c21003608889dd1bde00b40788dfd061e37d47eb83e9001a3812078c3190042009c1ab83d907de03c470580d7059a0afc6d0435393ba37bc010802706ae0d4a18cc02f06320f6a1a9d08f01f237f481e830f1be90c664ee8def016603ec22f848308fa11dc7048e031c0a06cc03c8e2b1fba11dc7028e2b13ba37bc02f845f090638240d980b308fa380c03c86fd0dd6130c70383df07da37fc8178d7c822304442418e0913ba37bc22f81b308ee381471580fb016611f47018079113104460888f850de231a46be83191bea0d4c6fc8ddf205e09446ff83e11c150d4e016835706a60af43bc431998d235f40888f850de2091418c8df901620d4a18cc2491c52382a088c9dd1bde00bc1ab8ccf0db637f46cd80b7035637c4088811307b6394c1cf8e05063238341f38d9f1c15394e1a98df9005e333c1ed839f1979366e4ee8def01f604d236dc9dd1bde03ec0d8813486a727746f7805f016603ec0178d9b05820af415f82bb1c1a37d46fe8df7036201dc1a987011c5638141f38e0b0b3a26c436d871b214d1c6638c89b09b370084013835701ea035a3bcc46d224e3832393c2bd04690d4e39c906b1361097639387790e9207cc187825d05ae0d4a674c4ef084e380a60fc613183e3812391c16d09de109a2a9c5531bf51b5e1ab8247049237e46cd8d7c865737e40f7c2451af902d6010802706ae036471580d708f63812059c2a9005a3f5c154802f0032008401383571bea0adc15582b11bfa37e46fb80b31b3635f405a931b06620cac8ed82411be502d66fa82ab1bf20d5c01382a901660adc6fe802101ae0ac46fb802d1f3a0b841b340b39bea0ae470684811c0612147008391090e38241588df7055637e415b8dfd016a02cc15480fb005a09ac1388289063e0cc46f98df103de33a439186d7007637324f5c05d08ca38ac72948258572132c2d289ea88db119c238846d1c0a3804701808110493a26715806e9d0b37f40d881471bdd39ce1608ff09303091c1ff8e0a846326046fa82311ce32e246fc4981807a0e2c2388599079e1e7c37990151bf21cf6070806e846316641e585ff18d235f46fa85c3057209046fd8df30aa645041448dfd1bee07cc0a383f31bde37fc18784c704621cf44c0425f856a097a72cc2c10c1918466fc8e0b0c2238326e1c6db13610d5e1ab8e051b8611940de8e089ca71c04726c6ef205d38a681783e11bfd370e1ab8e051c56370c6fa81a9037206dc0dd8e291bdd38ae0718dcc9c5337f46f8911d056e0c3c03a889886af37346e18df506ae37f46fd85531c950d5e1ab81b91bdd38961f38e009bcb09146fa43579b8637d418781a906ae3dd409c8df10386382426184cb1c0e0f9470043579b8637d418782b70352034c38d8779048a37e47cc836906ad378e10182709bbf03846e6cc691af9370e6348dc29b9319d42df4dc788e238326e1cd7d0182034c7eb81f51be6092c6fc82eb1afa37ec12583811bf136fe7eb8df48a5b12fc2968e769b770a241734d9f80d6007c06b82bf1b3d07160e2813c9b6b131c0ad8e069b5f3ff46f94da388c20e3420a4da19c1a367e3088df89b3b16641618df7057a37e41658e0d00be0acc3cc86111c1616dc1e98e00801b0af46fc82cb1979002e0d8805f061e002c3808fed0e720034118400b8012002c7644d9385520af415f8df51bfa07cc18789eb84621c644f540f181e638140788df907de364a6cdc06501e2035a6ccc28905c90ace03b82b30e01364e30a8e0a9b031aec7064989836606bc4c44d7f827a37ba69ec3811bf532f63098e0c9963184c7024c6982ae37ea4c4c9891bdd307e1ff8bc98c22382a5c4c247048a382c6be861307fe381259ec43b22d12ace2818f8c93bb) (ReplayFast.packedGroup 6 0x11840788e031bea0e6c36b907f1c1503c60068e0108ca119c7048e0d0b7a03c2006cc6908c611c42378e051c1a0034704411183ea002c0618c691afa08dc0888df904a2382c71085b31b8e3802088c00b01860d5c07c846d1c0a383423185bd1c01000e00181111bea009e0058c691afa3f0c6f9824b004d04460058c691afa0914013c0f51bf1000e4ee8def001603646348d7d00ba37f40d880271bf204446fa830f0492090470580031be504460138df91bfa02d66348d7d1ffa37cc01d800b13ba37bc07c8e050362036402e914d1bee0acc3778e88804f31a46be824b048a009c6f981f51be9009e00580c318d235f41228dbe801315440f7400380121bf444c86eb0005002600589dd1bde03646348d7d00ee00246fb8135044a3e146ff86f1205d002e005802702da37d2013c00b004e0b2c7068cb1004e0b2c706800b179238946348d7d016a002c8f789a0816b009c1658e0d058637dc03b82c91bfa0aa4005823307e637fc1c5859908e2377c6348d7d00ba092c6f98dfb222e37fc11883cf1c0e1e640a68701036237ba013c00b18d2009c6be400b9bf2057470580b5001637d42db91f8801709747028df9016a01ac1ab81130016119c2308e0d1c060b0404080d68017044c6fd8df9016a01ac1ab800b1c1a0b0482680d704020dd494c400b9bf208d409d8df7056209747028e2b18d235f402e81f300ee1c0439c89b1022602d4035800b06ae0444701808101ae0afc18c8dfc822337e411a813b1bee0ac412e8e051c5631a46be805d03e601dc383877b022107ce6fd8df921223a12089c13b1bee07cc1588c691afa37ec12e8e051c5637e405a805d01aa117c241847d090a38247018e0d0226051c0d98dee822701dc3828749022504ee6348d7d048204ea12ecdf902ba382c1f380b59a7a02d209cc5fb000902d61a98e0102ba097405a8e0d08e2382c11a85531bf637f41fe83f3028e381c6ff8def098e0e2c18781b107aa3e1c09c425d8526380411a83571c0a0cac701825f1bee01fc81f903d1bea0a840338def18d235f414b86df056e097214bc1b104b9097e70082351c0a097c15e8df5052e27746f742bd85260d5c03482bd10b9097e1958e031c02381412f8353a01a37d212fc23518d235f481a87970e8607cc15886df209a37ec7068e8504be0afc816432b9c0238142318c691afa38ac149805d00160d5c040903d1bea34f41508df705d641346fd82bf1c1a37f474282b30e72210418cc30f1afd0a861ab8ebd207d0a5e2318c691afa38ac02e8dfb06ea37f4742830f05661ce44d8429381aa3d946fd425d86f237f211ac2351bea34f48268e0d0b4a380411a8df502ba382c69e904d1c1a0ae41f383e11c0a37fc12e835700d640fc6fb8599226638142338e2b18d235f47018945071a17ac20a8e4d0f490976241847d1c12380c03c83e11bfe31a46be898913d508d62cc91f882f70b04150415d98d235f4124824f1b5e37d209dcdf91be60aec6dd411385ce09cc12f40f388c6408a078d1f9090637e41ed803117ce32f205ac0f101e635f405a8df91c1637940618a0c81e302d46fc8e0b08f60d5c0788df5048a26046be40f1859616cc49d40b59ea237ea059c0f91ce500366be800d016637e40358e0108d2380c0348df51bf6033c05f845f199e09046f982e705260a5c1be854b087a1272006c0b506ae00341609050816b020400f8e031c1611a471240b380d23792006cd7d1bf209146fa8d7d001a009e7db89a0801b0b2c6f2400b805e003470080f11be2002c22f846f08d208d4704400b801638340898df5016a3824010802718d23aec195400b801602d4704813b1bf209744ee8def022637d40bd80b3001a38042d2815c8277044c5c48df4801709740898df5001a38044ee8def016604ec18c8e0d0b4a002c6fe82bf1ce104ee06a825d022637d405a8e09001a38044ee8def01f602bc7158ddf1c0a37e41a982c1057604ec7068df70e3616946e1431984ba044c6fa89dd1bde02cc07d82cd058e37f46fb81b1061e412a12ec00d1c0227746f78db51bf508d67018503084d044e05a8e09001a38044ee8def00be02cc1ab823501aa0b0c16482bd059637dc6fe8df91c1a01dc0d88ddf0e0e1e9c12e8113098e14f42a88e068227044c4ee8def046a0af46fc8ddf059237f40d88d9c84bb03c46f8800d1c0213bc28184171c0507be23f8a4282f70084013835701b238ac06b84791c0902d601680b51bea3f646fe80b51bea1c9c6fc8ddf13ba37bc0d9800d1c02132c01682391b3a3f5a05ac16d1bf2003470080b51c1a16940bd800d1c0227746f780fb05760afc6fb8dfd061e1c644da417b93ba37bc0bd8e2b0632381418785531bf905ee0068e01016a38342d2816d1bf227746f784cb016605760058dfd1bf60dd480840b582da37e44ee8def0366003470084cb016603ec16080b51fba03c46f8802f005a01dc03c8df702ba380a0b6c2451b990576240827102f6109a078c00d1c0227746f780b300ea05b46fc8ddf01e238242378d9681e303c46fe839f1b0103c60b68df901e237d44ee8def061e05720b6c39f1c1a03c46fa89dd1bde06ac03a800d1c0202cc07d8021004e0d5c16080b502da035c07c8e0508c6365c44c8e09061e1aec6fe416d873e38344ee8def035601d40068e0100be02cc22f8481090e)) (q (ReplayFast.packedGroup 6 0x2b7c508811f16a924ee096815e876317641d8444385e6085422149138d4e1a941d1859483173e940c548ed9ff20372471d20b0e59238632586450ca2378a0c1c1830a151c1607b87048a63143c2984739805a1ce234bc0d30d2d237e122914691bb11a48a448cd8856368a09cc51502712266231908c90bb0a3c7e0484181b6426a41cc4bf1ced0cae364832a84bf064c12f481180e64592076c0ed24791f9e1b18c768f8b1a3c49e477986863fca04dc68d01351d2632e926682031a3c080473f8cb64a2239cc01915851a6e32e8c348d2f0d7c5b245eb867e1a5a0bcc53b02f1169e3f38ea48a4b088c11381f723a5140607490b8891f195c32e8b3e891703a48e84427835645fa1d6c27723290dbe16389da85ab14542fb84970782114a09dc2c9047504c61d784db21e903761d680dd16a6109c5a28b2909b60b54912813b169e03745a98427168a2ca426d825902610b5603680dd16a6109c5a28b2909b6195c9238b4a85731284408413b884e2d1406e8b531652136c1d68913106a4b84036c13b161e109c5a283ad01ba2d4c59484db0c5219e441d86e300da2d3c16a8633107a1fbc41a87bd096a1524247848b0a8a237447082b902b6056459a85270e021bbc8178cb885ab0b543028618857312241d386290cf220fc3c3883b100e18c42928403198e0f2c81791210b4e1bac15c8613004e0dba036c0dd16a60eb43198427168a2ca426d86290cf220f43f788350f7a12d42a4859900da1404663852582ae3572280c15b02b232e21d6c0dd0e7108962b080b90b9a497c11240dd8d8e0372189c4cd000d037659a80dd09da33c42138b4502762c3c5a58659075a172c2f28b4f05ba19ac2f5834b06da3d8457787810c6a08bc3b3831281bb179c06e43ad875a2cd2266c5fb19d90eb62138b4509aa2ca215ec2dd05c504ee09d8efb16a504ee59a8427168a13643338749057a124c8d4813b084e2d1424685df0759124e3288649252214046d342bd8bbe124c59a8667084e2d1426c8679106a20ec41e876d0dc61fbc2a1851d075a2c6c15e85ff0c2d0af628882bc875b109c5a28b3509b2199c33c883d0fde150c28e883b0dc620d432b86cb046617fc1d64493966a199c2138b4509b2123458d869b0a2220f43f785450a3a14148f891a9084e2d1459a84d90cce123409dcb1b027643921d6c6c306ba459c57e42bd95de1b2c361834b06ba141c4768afc84a715e42f4422d8d960af2105c66d1b5905967fd91b4826b179440e41338a2217dc62d83c10c1a124c95c413198b62c6a036c0e3169e40bc375879501e62ca41d3848900da2cd42508427168a04cc5a984d90cce038c81786eb0e26237447091b5106a20cc3de87c502ca438c26680fd0a4a149c37e8135045a04c2099c4ed0bca102a098c0e3205e1bac2138b4509b246d441987c510761cfc01e80e3026204cc2ef82528267109c5a284d90cde23744708b2921c6128409984cd0a4a0b4c37e413190661f145948427168a237447090e30262123458d8c5b16960eb410586d28e37102c83884088d37495c33c871b169d109e3bc8b531072427c2f38b4b0cb2109c34d8b0f05ba14cc99b82e290731de43388b52904f19c436685e720ed2096338869a8fcb11243d947a78a2a41a23bdc16711991de621385330e932cd4333933723151d0e897867a884f1b2421347398bbe2d4a39bc3a711691c9e2749248827704ec38dc5d918b62d2a38cc5fb21b51c1e2b08e5a8dff1984762442789d2109c0f38b0e884f1bfc2ae8489084e1bfc2ae91bb11be238c3828707255e2d4a383c8e311be1bfc8dd855d0e0a1af433189190e5e04ec804470588f60032213d2790d821b0c1568b530cc617fc09d84268dff143c59493370cb61bfc5a98829106e471c57746ff9652196c338927906963ef434d8b0e832317940c8445b9b9608f419a418b823e062a20dc5110bee106c1df845a8dbf022c7a382868aeb15d4138439da4da0e7236dc5d51e811b5e10a92bb0f5115ce20785730bdd18462b082248c0f196c4d342bd857a1b022f5c9e924f217fc28e8619104e15122e7cfbf062516fe33485af8cae40122a9c35d057a4a422a7c34b0d890f5610a83d48a971b2c19f91fa88db208422fc7f91cb5109e7478616882f010c1d99161011d0f5632e882f0d261fec3b083d487b708643fb875907ab49bc2c0439f89b22a3a1bec4d9236902e626a80b886af3c44761823f1de10d4e2d990fe865719d429a86090d790c661e091c48587173c3328fe8857b1b2c1c38ebb0d7d060e0be81830386141215bc2c921250ab633a86c0855740e436042a18f2e1bb41e680b100dd0a5e07f870a852720a4318857e84fb041c0bf425f820e06dc0bf425d80a2028a09cc63f027108d61988cf88467123430b42318cba3d82112c3af0afd07ce3188f4c82db020403482cb25490576040847f2279053624b8f6c8277174c5a7411384fa419418241118bf2165207cc21515ed03c626b80b989420ebc25a40b58d1e196c9a2402788ca06d437e400d859a450a005c1071ddd000e0018c691afa002c6fa82ab056e0ac41208df91bfa37dc6f98dfb06ea3662005c0030172009c6fe82ad016a37e2001c00b1bf231a46be82451bea002c6fc800318d235f408889a08017000c0068e010016031406180bd06ae03e42368e051c1a) (ReplayFast.packedGroup 6 0x1474437893b1356331c3f5493b9276266448f88e7023e485a49dc6670fd521be442895710dd235e11f8cb2819f1b2c0354067928a235c0ad806712b102fe03580cf017e458c1bf4067814a01ac034806700ca1b2c6c88db3196e253c589837906fe375c8d7830f0bf632aa46bc94512ba254c03580cd00ce0194365894f127636a487888d692bb432c90e495982b601a4032895d1bb60ff44ac832492bb01ac03480651bb632dc1fe837f0649256606880cf017e0ff41f8844d20b60b9c854849c92a70764035495199f6091467e494f802a008c4a7822091af235c6e9494f80d60d1400a802321623fba1c1ce4f070636224a2c1e700d524fe142891b9d463b4c1258db8920713fc46148f18482399a022c6010089174e23183cc8267174c09948d780d20194125823f1b7904ce33281329177180406e43958fee1d6493787a8826718043a1406b826625141ca806b11f226621cace6f072921f626c81648eb70bc44f5458185e20bfa1cac75b10fa01ac06780bf00d223144cc88f9026a0bac4c58f2713450df61a4809f0bf60a9a035c06b02660c740ed895080d71d6c1be8395019a02fc2c088bb09da07ac29f82dd002a008409680cf017e0bac034806b045e393a035c06b00d2019c032822f1cce36c476a80fd0072138c3e487cd0e261bc409b88ad815e01ba035c06b00d2019c45648bb826621f40ad89ab019e02fc035806900ce0bac456c22f1cce3b442638ed490fb0b741ca458186fa16041ca80cd017e07ac3f8887d11ae204e16e923286fb0df42c0c31d02650df61be87f1122e22cc1ca918d0baa23e448a82150ac22a8c2c0475b928a04ca2e7c69110510df6481813302b602941be8951123d0df6035806506fa136441a883d0f7a1fbc49f88fc826704cc1ca85cf0eb62314052897706fa20fc3c3899f00d201941b882cf11fa25648d345cf917604ce1cf813311ce173c052875b89d2204a2e7c5cf026623222e7c4a109b646d441a87bd096e3d74023883d0fde14fc09980cd017e019c4ab8549129e489c3768fc903d6061c84b812301fa03fc70781951cbd04ce1ca806700ca23c408b815f09a604cc663891a82670e541cf88f112a6033405f806500ce045c05281eb02be134c4ae89ab0a3e26f44a7851d0622247c33782f102660d2c2e782410eb504ce36291990f0a1fbc2a48259091225c43bf80cf0eb21ef49548f5d074e3e3c09988ac92bb01a403285450fd21fcc3ac878706e20b3c4ab891f255225661038b1292af331c7804953822e13a4998494f80d6019c0328d9109963762478c39f11e2253c94d80a51027019c409494f872a0e7c478865b00ce019401089ab02be24ec46c818703b6432c6ee8d5d1c763ffc41848f189a6494c4d584e9014a441c3e187611c22247a45dc39f1331204e0ed893a873f3da42758950872b0e7c06780bf00d2019400a8023102625741ca8f949027253c4ab839f019e02fc034806505d6204c5898835040e1d6447892a91175253e4a7839f019e02fc034806505d60c924a7c0cf017e005401185e305d6089c1cf894d80d2019458949498c02185a1cfcce9129a0e7c4a884e71ee2254c3f88957019e02fc17589490a66253c34784a51176158432c87a90fea4afc478494992a2139c7b8806900ca00540118227232e3ae46d582451d4d0e7e067839f12ba147495780d10c1a0e7c09a895c873f14744a489570cea33b45f985e312a6256469e85ff12321b24052894d232e0e7a69ec94912ae2fcc2f189530cea33b42b1894d00d2019c03286671e9a1d0c125823f1dfa132c6c64bf39292255c33a8ced00d601a403380650b863a042e285ff12a6157c4a6866717e63d34125874299db01ac03485cb0bb23a044a94949929218044ac49498b3237544a68949014a13640ad806b00ce33b24a4c06b129a19942e9867b10761b8c41a87bd00ca13a430b848908060e9c4a484d71eb933b679884cb1cf933a64a2895c914b01644524ccf8cb249022a9c33f06ba4c9c2a94cc78cce19a44814cbd8782498239fc73f060e18d431d923e82d31b6c0b4861894cf136c53348fb91f643f44c24acd959a49c2658c07d24191d563aa827e98ef01cc03c8e1c98d311c41e94c3586820cd260fc42908410246230842d0922403c04842cba3de0b2c60f91ee8b13162429e43b78966011c1db4c1f809e307a1cfc667073d12b625684ab00650b2e16581f5009e089c2b6915c983f07d47e845898d921afa165c3fb07c607d40278fd723de0b2c7a985891b912f9e01f818922512f260de855c8e0b1b248f287050ab91a268f186890b29113e22790b89713014c1134b658cba047c8dc4b558902108208ac4ad02290ca603f832896a701d47b74b4f8986109a186c1c1065e0c325a5ce170cf12d161ae8b35867e0cd2594cf2f1e423ba258dc4711c892c3e35f8ebb0d812bf646e904119c52bbe325864f0b812b7e04f85fb24fd2b0e1a48a0f068228a4348865d068a0af45184a8f890234b21eac5db07a9173e2e7836c948739fc8c04a11869a4264487418183860602506c2dd25d127ae3348fb893bb123431049b58cae46b24d0c55f1341204e3328812934f178c6e049a1874e04424c4c3a7040e0442155c1bb0555260603d829c9277005401080651275062e0b3811f0315148e0b385230ed5251633b831c927b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x364c58f84d9164536f689984028d0b1a140884dbb8d1a16ba6dcc3af095929062ef86e10f5a29026dacc571b6308549544c018bbe36aa370c66925521b8411f8c0080cb0df403285869b5f1a348c94dad845e2c326d5c68d265931fe10a821314c51d563aa8a54984f177c63f8c850afe309a4fac0db13e9272e32e821690db19744e5406990da01a22bfc4db0afd21d628c887497cf037c5f343ad81b60eb20f9c62903e523f665888fc8623144c188406d8d1a01b239cc02f0e7132c62b78cb098ef01d463b477b8d221dea6d1c68d22d50a4e32c82928fcf034c3f349f5808627d23efc1af0fbd14b6237852c88d71a44235494d8e8e2532545c5df175247ac5424a41869a2a2a51cca4109b628e23aac5df146a1d5451e4da19aee4cb2469c36506c6234a155c2ab23c9367e1ae89a28a8f0e9c2a34d9d8a260c4404c85450a3a01a26cdc68d0a993666348868d16b9182e19592650c16073a075c29501d5365e33a80d0855b1b2c1ae82ac9b03365c6c08b7e9b2f136c26c8b7a943314741b04a17942e135c50c4d9389b64a526c8c6670cd22e32577c6510c9633cc5774d8989b64be26c0c4d7171535fe17b91749afb4a9c9354d3d98ae32449518a5499d319946744ced8946460a5c1cba109b62e0a1acc33f06b12f66348868d17b133a63338669171d2d865b0829e92b303a41514633867e1b4433a835d0bd6029494886bf0c5b070c4ac45c18cc217dc3d344b58c5a18cc25a43a987521702669c0d3252d331e1a486fe8a5f14bc84486bc99630efc93041d383a614d43824cab8a2e1b447cf40058bf200125f9c50f0dfd129e26d84a697ab007c2e586851272163a5dfcbf3177e13645ea4bf389b6135c2eb8c6a97ab175c6274bbf8bae30fa5decbbd09b22efa5d6c3e305963a02520ca4114752d8694f82a2961f047c3034a738a1e1aa249dc691127527ae1d38f5c933f0a7c5c482a287b30f642e14885890e0b0406b41d383a6267a068c50f01a11c163648704892b13a444281d30929133e24384ce9393182c4e1c60901ad24ee3468bd486b30d6449d45478a32151a4ded167106926ae32c917282cb13640b247d18fa213ea4d1d1c10d7d267e0f280d68e0b1c1435e49999bae1cec71b41dd81863d9a0e6c1dd039a3dcc00a8177250d0de6365837912a5262e36093250d7d261e954897d840e25c24bbc6710e0a4aba4b8d2ef06f9161e1a4858692c7417414f495d86ba1b2c9488aa70d7d2566669817f06023e82052c5330149221628b888486530d2c1184015802a0ca24abc0151961154e00a85528e0b00543824953802a2c3a116c0150459057600a815c875300541d4494f802a3f82059c0150165003600a800c899f0054267494d802a400249cc01512710d8600a8360928b00548eb493b802a4ac2496c0151759249e00a8fde923f005475d4779802a1de21acc01506b1126600a8498922f005498d4915802a4caa47ec01513911a1600a868491b7005446d48fb802a40fa47bc015227d239e00a911e91a7005489a48cf802a4302464c015217d073e00a81ce918b005482748c1802a3de206bc01501ad125600a84948067005401948b39f76411a451c26d10050b8e4148fa32552081c1be82cf05c5059628f8164913f12345b04885802a1b244c348758e3217d2437c11f1281219e2fd8f888a9f17fc2a7462da2ae18b498148638bf644122bfc3af026218ac316889f0afd1d5696791f28db308542b082f1257e48e22f8c271237a0b1435f45478692027c56481a7081a151a2d6c51d00cd15262a4918e8b0f17ec04f82a48abf1b8c46986188a931d543ff44b78bfe031a256c40f11f511b62468f24873f136c996432386863ac2188c34321dd034600a8533111a1c1406640cf85ca34ea066c5332225029694886490a1e16b2035c46d046501a600a88a321be099425640678d1e3d62032c0f523ed0056035801506360e7c00a40258c5218cc4e140218942181a00ac0670d322514052806b06220054010851312ba0094663867d107a1fbc1bb86d8804b247c4738999110a01944d54023842e0372010c945014a008447388c51166233c26d8f43107a1fbc82388c880432514052806b004226644de80230ebe1f0487389990946480425b4023804201ac48f89990dce4362010c067128a02940348023238e00844be896309b64a8443a402391fa23dc26d92a10a32218a010c94500ce1a6434f9277002a01a418886a70d46029441a8759004a008c7fa8021040e08543348665122a269c48b402580d60344066853d2521008e496892709b64a8428c8866804320d43ac83110042008c18f82f3188a3fd41818207106a1db4419868f00d603440668025004214f425786c10ca60d2c1ba855f06461b7412a829f0be101a60358067128a10a40ec851a802b019c4a280151356247c473895d00d60764442899900cb128408f92b2802b01ac1888699014a01a40328cc7133e19f441e87ef002a1514192851d06f21b0200ac06b0d3e1a640128021002a008c2a285490a3a4a44360830306f2253410382270b0e194c25785111956469c46040bf88c63912033c945019a01a44a9895d00ce033c1288249017e43c40ad8ed4817f01a4032824314e6346405f40cf819e01ac49d837710dd24ee4a7806b129a0de4437c94512a6257405283110d82) (ReplayFast.packedGroup 6 0x195c4ff91670b5e1a345ae8bc118a21b2c1ae86170bfe0bec36149ff9832177c334867b106a1d64373883b100e0bc45278a351e061b6c4ff8c271465293e60c85df0cd219ec41a87590dce20f43f788370cae4c1c57a8a4e984f17e44d34c198bbe19a403685ae8977047c25d86e695eb136c12c4a85a2ce2bd24e5cdab01b9164e2f185928047195c33f8835004630644e58a84984719a433d883b0dc6277260dc67b106a1d6478186350b5d30661088748980f486c4644c018a6e035a2f9c6a7054d0d6631485f284cf099c1ac4bf98da229ca2d3c50f0a0d12660d985a688bb126422e4bf388f611e4361430f9d3e39941878ec097df07bc8f84bbd9d42373c6db4adf85ba2b7a5dccc33190e103c64f43d98c120f625c8cbd3178613545e34b838baa325a480c257229e24046d14b77956a2f42075c05301d52d76628848d1835243e3e58765121d1996332932c8407080c2f8435f8d960d7c49a487b85ee21ea332c6650b5d2b9620788a295bf0b6454e4ad18bb62f5a4f0c9e11f1115ce2b281670ae5228e44a88a30db52ad68e392c10db52a6e25084d51f352a2e9498c2c944f289c5c34a59a4d23162513ca271725295652a8b930cd62eba52ac66d0cde31e2520d25918a128f663d8c9909aa317a44fc89f01a128be365837705f30be42a24a2789aa2e9250bca51147e135452349e189fa498a4e1c2f710e526de28c8ade935f18046d149399886312c2648c5292271a94489859500fa24e24cecc7518b2441c64941d389d2074a4c2c34d15191c0e348868d17b908ae381822b0d7d25f62088c2c82e314ec0b8496f90021da2419c62b1065114e6de8452913f1924852910290a32ef426b84db17891996332866917050dae3e586930efe1dd41b5483f81161d3a2afc5cd0abd06362df818c90671964940441d8a7210723b1c68f0d222f2a12dc25b133a275c26a89ae8eab03f47358ea48dc3361411f8d868c4324d44e186be8b3b379c6c184311bd5166e2cd859d0b3e3c8a2cdcedf0b363baa286cf3922fa36a41228eb6883b1074286445588aa146a13cce9d1c4e09e476545cf9e3239e41878ee68ae310c439d4003807200dc00144b590a2188222dc0f7093910d628986fe85d300bc0be42b982ea00ca0ffc42b0862390a04ec09d03fe0a4c51180dd170a26dc5c8429383fe02742a6809d03fe2e4404e81ff174613642ef86670cf220dc1498b770cae0ba415c80070b9e2d7215cc5f7013e0ae2174c09d03fe2e8c26c85df0cce19e441f878705260ba45bb42b985722e12174c09d03fe2dac06e8a8b12fa1d22149c09d03fe2e8c5b58bef172107fe2ef809d03fe1a340ed8dab0b5e199c3178a17266a032c5bd41ff980202746c0418da58e2e02098cd81265904065728aeb0afe2b8a04ecdaf01ba177c50582111b5e037417885df0cd202747dc8101140a047c55a410183b604046d7809d01ba19a42ef867b106a1d64419876314821eb454d41019b5e027406e86690bbe19ec41a8759000e1eb45688a0525462ad2078c835106e1fdc149409d826203c46d786690bbe037417881ff02023ee404e82e9031a23b2174c6690cf620cc3b188350eb20d34370418d8682170204ec6691b5e177c080867b107e1e1c41a872b01ba282c10382f11f7204c40ff85fb05d2047c1b6922d06960d341678bc106820a9c041809d031a058471789150c9e0efc08842e99b5e04040788a3d149e136c1748cef144d0ba61a08daf01e204c406e81ff147a293c26d86690bbe19ec41a87bd1416081c2fd8677255a12d41d385950c9e15c42b68a5908b60c741178d1a83ff36bc06e82f101e219a42ef867b1f7220d43ac81ff023e36d20ffca550cd2177c33d88350eb236c406e413181e236bc09881ff05d219a42ef867b106a1d6406e86e71c22195c8b385bf11da3f141a086c917e50ba66d780f1026207fc2fc86610cd2177c33d88350eb2037470888370cae16fc7c18691149223b4364928e83ff19a42ef867b106a1d6406e8e110fee20dc0ff86e71b6907fe2ef875514aa28f42598292826303c46d780dd0cd204042ef867b106a1d640988a350dce306a098c6690bbe19ec41a875901ba20f43f781310dce314462084d904b104c651c889f149d04060788daf145e19a406e82f10bbe402c7dc40f19b5e19a42ef89850cf620d441f87590f0e03c44c380dc81e3076c5fc80f10bf219a44c285df0cf620cc3b188350f7a36bc0808c6d09ae3d741d388b501ba32545058435121e081c99f8bd10b2a144c0bb83a2820317e433086690bbe19ec41a87bd1b5e19dc26d80dd141610d425a8207074e16542cb864d0c8e15b40ff831d1a3635742008241197103c65fc8daf01e2308c25386690bbe19ec41a87bd1856441c08b80dd185625bc61886690bbe19ec41e87ef086a04043488c271b3a2ee2078cbf90cd2177c33d883d0fde20d43de8daf01e2136c09889e118e6441c08b8c0705d103c663680f11921301e49d8d9d06592fe64c28daf18a2306c6208bef89b2227a4c2cdaf17f226140ed8c0697c719842fc8088930b36bc33485df09b219e441e87ef04b22f8c2fd809f05722fba2a3d181239e045c2a34745a1a6261486382b50e89305e1a68ff685ab305c60c414d8bee13a462d83c105aa125c0a691330f3a100a6ddc5df1b75364e071806e963f)) (q (ReplayFast.packedGroup 6 0x32843468439109e020c2078c8b18ba0c4408b873e902f1a3c1ea43a38652476464e432992d6325c4c38c37091a205c6c48bdb000e0ca413282551b0632844f989891916144c0bb83a30e721a124c4c68d10961ec42078433134243aa4c3cd8917b625ac003831b9b063284346831b18262d443e586930efe1d844c38bae902f2d441038d8319421a3440b43299b122f6c4b580071b0632843468b510652161c1038817a1f22eba194c31b16a22624650868d18260ca440b498986360b74609481792d630dc6c48bdb000e360c650868d192e0d0c19a833916a2193c0bb884b0d262ebc64587b10ec24aa42078989102d25ae5a88d8d12d6322c63c84a50d92145c5d78a551b1e36242fa8bda9b1f331c6509211193925ae1a58d8917b61684328896a9b1b0c6c609865d1b0a3ef26c5c2dd0461362618d8c1316a22ebc1a68d878cba1a447de4a5b86960c5c360473f8cb61cfa18dcd8516a2076452d8baf05e20c6a6c2c68d1941360e32e8b50850f1eb4108875d0ea20a1a6aec65d10510c6e0658c5c83230c6c0c84d3d8b6643ea5b0cb61144923c6478850c99df2c741088aa89973139c4bb4c958a06435251ac6591469280e5018b4c83f712940fd4c91943a29d263fcc7f23562b6263fc21524e931ce2ef89dc8c87190c6684c6d868e19843658a4098c31a4c96585ae988f175416c822f188e1eb2622c2d704fd31062ea8a4e986319748b34c2b85b209fa611c5df141509fe108827f20ca311260dc2dd05b22a5a51cc21f043a00ca001c00300dd285e51c8a1698332a2c60e4c0781d24a7a5e0c06300f211a43804bbd8862094e37c878f0f320e2c07983b50b32094a592cc7f1616084454b457f8afe22d21a9c5e11dad0ade1a982b695632ac41088b2488b301ec0408458975b322c1178b9c974743a40684b85842211aa2afc6010abd2dd62fb9218940b185c50285ee96e7081c2354b61823e2e1a5aec65d23712c9e36d92131c2122a643288a91fc92196230842b10850cbe197911889a301dc43244b98e261e54265846f09a241ba0fcc4b903f1264621e899091e323c45938b5d047e2ef42638d8c96bb36942638d8a964f3a8412582451cc12be60dd81bd24f123c657c84c71cc623c46c745a78aa23dac2d342b793d20adc9574b1781aa40da4ddd14d23f20a7220fc9bb083d0afe15f89e895f32ef47594af5827643fc4f44af39dbe11bc7734a958cba3182542c6010aca433a539c51d10a923f68128033043e23f24acc95916c119fe242867e94d704a40f54a678cbe299a0fdc51f03f5299e363808494cb21344864a618d1e147c42a46298aca368a106d1790c2e18c4314820c949f456454f4a418a32419a51ac65b0cba2c92519cbb704fe3052517c2cf241d288e52e811f18bd288662e811f14b5287655b811f140d26ae8ab86371355286e10a821314d528560b38b3e9413059c27b4a058912103480f4a038b9a2d424ffcb47230a2caa253c6591ef90b5625382d4937b01fc03d82a2930301fc4c049b59b12290220cc539083117f693e81848af7057487644cf8d960d1c1ae85fd0af64a4426786be923b120c24286c2923314e43048918806300c49154707844603c22ecc5d922a61c1c34689b48e0f454c06e46df845e2d221acc6570efe1e041ac87ca8db303c404e43178a3a1df2097c2f11c220c5c08b812e8cff039c85c840289571744383441d895610720e6c487039915fe1fd8bac85d3197436c426d85d24a2a0f9c96119d2462a078c5df03b203c20c6c18d265903c60f3867f210203c2080c215141503c608081e70cfe4cd432b867b106a2a1432b88350dbe15fc58a83af01e104060f3867f22a607cc0f3867f01ba04041ae86cb0cd2471c55a9137106a280c136867506be0ab435f84870bfe1d0c54a82cf04aa301c14e467f8046247469e868d0b7e287c33f8b80923b195c5a08aed162e123433491c7123a20d441d883d059e459c37187ef15f208cc2a585ff1662136451746dfa2ce2bca0f9c6df03ce454c4de81f314be29b45328669238e123441d883d123a1b8c3f782cf0466152c2ff8a67145d26f64de81f3842607ca4dec65714be29844de91c68dbf008c0f3865713fe18a43348b75143e2a0c8d282d90dbd27fe5029189183620d43ac89fe940b29bc58b8b4115da0b646114833842a11aa0f9c1f3106616ba501cb19075e2c9a143c2d9050d27fe5588a6f14061b9c54149fda4da26ea477c3471d6110d61a484348123037c048486d8d221a345e04779894221b233ccea1177a36921cfc11107ee3b5a149c68f0d222d62098c3c5077a1de2011c02303b20a4a052c11f11de46cc33c40238bbe02940118d9b026216bc3338b7a8263366c09885df073e26d699a85ae873f047c4da41319b36177c32b8a231412285409889fd105216bc10892cc8263027433083450bf22fe450d840f184e2dcc5104023814a177c0118b850d1a04c2011c023014a177c33f8aeb00da0e7a33fc11f254626d43468ba2804702942ef8a23142a287426d848d0cfe008c41d85f90dc625244d38a20814b02742ef86570cd219ec41a883713fe281441491670d1a3f140528bc0940b30642ef86690cf620d43ac86e7013a27fc368883705e2198432b8f031b5e28141a285f914e63e0c52449ff8bbe19a433d883d0fde20ec3718835013a) (ReplayFast.packedGroup 6 0x1bbc84a8e9d1fce096a06cc0b101da3b8c013825d001614fc07180d8882f13a400543ad8162002c29f88a1244e40c4421439787ea36ca12dc3e106490366214844501b212420d0c3f11dc9066e76583ad1d9905560d587130e3e1bf47e9912505520d3c18f83671db502c60ed800a80831554773400b9a32096c1cb8edd001601040c381a1085211047138043079a36cc0aa83ff07d205047728ee91dbe39a41c584c70162023c37c86f50f321c5c25c9111084e3b9c7758e8703361abc4c840b184b601040c381a10852002c2208e27072e3b7402183cd1b660fa476f81551dca050473484c7016242343cd81931f0a105a1e6c84101b642720d0c25b0d06002a026cb1f13fd0106005825b004e0104220825c80831edc713825b001611d4020825b001611d4013849d08521cec13988188083389c42086ed0dee009c74e849d08521cec020827304f23b3481988fa801704fc770825b004e39a402683fd07ce0ffc7728edf1b66131c0d0836f19c6389c3cd825d1f0a10a42138afd1d0e13bc0db800a809b054c77283cd009a015c19e43cd9dd2007c734839704b6134c1e684c3098e3b9c76f83e90876231475a835f14c910ee6d981a11dc10f360a78e691dc236cc0d083a90dd61c4c2138848875336cc4208325067a3f9c71341a1872e3b740c389f50342389a1cbc25b07e20fd41ee8ee51b663b7c09f8e69098e0e5c770836f19c6389c3cd80ed1f0a066420b43979b663b7c7728e69098e10ec3414267890e035a12dc25b1dba3b8c09f8e6904ce118c2308edf1dc20f840408ee904f600da133c52b1dce06f412d8edd00b2054c772802704ce131c76f839707c2120c8448ee90cea007c06b89c906be29ac1d4426784b63b7402c82671dbe0f340d58e87032647223f0c42d1c4d099e2958ee7037a096c76e80591dc6009c1cb83e107c6120c7748db3003e038c06b82a913c63a1c0838193214a46fc1338032879b054c7728ee3000204dc375814f1b2636ca09bc7950e260f3400781368a573b8c23281531dca150412d8edd027e39a429587b7098621343f082691dbd14ae26181b30e261f745a7852b1d0e13bc12f47e18a821f82426c0e30366000425c8fe28fc31f242ef84e284b73b8c12d8ee708ca054c7728541027e39a4261884d03663a1c12f84ef0a56053c3f08db30dde489a426c25b1dce054c7728ee3027e39a45a78f850de2489c3dbc14f1b65096e0a7802702a60e9c7728ee31b66100c42e84831ed2096c42687b721112286013842908620974713485d830e068484b8e2690934724743443b889610ec713836f1dc1206e1f78db3244e1bcc3dd873f10ca3b84899855b0b6210a4775846710851ede0de80d706be07aa39fc5411f223b9a372d22708560e3478286ec8d07009c23a849c8a4f11e424e4451a4b6138220bc4271d0d0dfe263836fa092210214dc2c71d950a666d980e31a320a641b9837f1db63f3476583251626163442e429980aa009c14d845105322c4a169c60f1dd50b460a48e6884f7119c2328eeb123e3b9a077c431082d02461f68ede804f1cfc04880bd018a009c06188f71d9a03bc6d986e50e7503662308ee0812310a404840c19d9a18541f78ee8812303dc77184311dba009c216912d1dc100de30a8ecc804f03dc7718ee7004e150477280f51d9a00dc76f83eb01ee3b8c30a8ee8806f03dc7718ee7091a030406180c501ee3b8c4648e2701ea3b3401b827304f609dc74e8ecb06de23f201bc0c10186031407b8ee31192389c0778db3006e017407a8ecd0a823b9423280d910361be43cc88df05a62124293889907ee3b72013c0f71dc63b9c0748e2701de03d46d98ecd006e1a0c770802705a20242341c0ef1b6603d4766894f01ee3b8c23280d9114212443db8b130dee206c13982770d05228607b8ee3018a10a421888a0930f04fc734494f9dd6253c07a8ecc92d71bbc420494f81ee184c77148fd8c263baa470cb551dd5228692a8edc8f6b0f8c6d9473f81d2389a134c3e11dd1009e6d9803700ba3b3403980f71dc6119406c80c3085a0244248827304ee1ed45898ecb16a6009c1348e8706623b6a372c27304f609dc74e89db1d95052e0a58e688d5b1cec020827304ee3a74341c36f1d9517f61fe8ee88b1319643b4454999c21aa222cc65f0d8e0c4a20dc8451d5a12ba1dfc2d90426176c2a443a3834e095486b437d86fa0b3c85743298bce409215cc6730d05075e28a8a048397180421c417591ce00542c441298aca26ba049c91711c10196194809f0a320d242fc81cb01261b947c788a108b20efc09481a700ca087451c817302ea0ae493980d520221b3a094c5f901263e3c1df851908b204a41d1409383ae106c28c8093013e0d2447e8129034e05d41e089b688370ca428c809303ae019404f85190692163451c9003136d075e24481d703960ca404f85190692061c21482730cc200ac65883bf0836172c5648f8d129e11d41ff8a410bce316c2fe82630d9e40f4826831d013a0c6c35689c7106238e42d28e268d5b37844188e3e8bfb10340178b2d02a227f4356809d13320c6c5428439813a30545d8834d17b90e8e1948a3900c90ae62fe841b05710ca628c866110cd0c6e18d8b5114422ebc6c284c0863736245ed896b000e2d441948c9d0cb225ac64b8d8917b60c6c61b83a3091a))) (q (q (ReplayFast.packedGroup 6 0x1cc0138d171a3603f426381b51dce06f4107908d23d202dc2cd8ea50eaa41f400a87150e3a0bd4765878d0f9e07c41db82c309c1083e259879b0f9a1df426f41b59db23e1c41c413f9dbe3b940058e511dc6003c0c381891d0e0514734814b03de3b9c2a0813e8297002c728853f027e3b9c0a0c5031f5e00bc405413f88c606cc0a040ef9b66036c04640b188820f9c1f48ee91b66038476680eb048502461cd90890102009c4e4408d9dca3b840058e511b6600e402e808d1dc61504232806f0dd61bc437987950f9a1eec24884290162024476e8839250a3b7a058c7dd0f2a11942a08ee108fa120476f8eeb097e183c63485a30ba6138c302867b0a520e4c5a98fa881233b940468ee30a8236cc232800b1ca200e403786f30f7612442148d2d09de023e6d98ee51dc6002c728803900de1bac3898ed91cd206e43ee854108ca023c76f84bf0a51023e0828268811b3b946d9802708ea023424e84750016394401c80271a3210a4220843d087e389c03783cd0dd6061c0c487770e263a1c76c8957237e39a4154836906e642ac76d831f036a0d52046c4971b66023c1f98325067a0f740758edf1c4e023409f8e86811f14fc772800b1ca200e476e84b300de1bac37887950f9a20e42728edf07ce177c7744041a09201ba007c00b1ca2003c07e8e6901fe0102007c00f0016394401f8091011e36cc1e68831085209cc058814b0452163420440b18016394401f80ef011e36cc05883cc829709cc0418027162644ec13c408f801e0f8c77180ef001e0e64047842907f63ba430788e0811f3b8c76f8463001e024477280ef01be002c728803f004e023c37c86fb0f321c343dd81250922150426a8ee707a605741fd8ee90c2a166c1608ecc81df024477180df0016394401f8ee1085a023c37c870d024a003c0058e51007e3b8c7728ee1085a0f346d980df011e1bec3dd84610922135485a83e31dbd0246771800b1ca200fc0488db301de3b8421683cc81df02446d9800f1dc6037c0058e51007e020c1ef8edf00060f343758713091a03bc773906f05a103be00580df01060f7c76f80030de61eec23183990102154429581ef04b502461fc800f9dc63b747aa86f90e1a425c6d9800b1ca200fc68d825f1dca003c25880ef024602447aa86f90f1e1e6437a843100e6018c1c5889901e60ed4369866b041e173417a84a681df002c72880fd0295003e7aa86f90e1a037c01f80ef001e049212fcf550df21c3406f84b320ea003c077425d8102002c728803f10820f34214855b192a096e277817d1d0d06be039800b1ca2009c07e81b31fba0aa44ab417d801639440c480ff0dd61bb438f86f702fa05aa0d6c00b1ca23a1c0c48db301b6009c76e9097052e3b8c77284750337156424e417d801639440c48027035e06b47738edb08fe236c467819a82f713bc7b1414181fa46da046c46f08ea14fc040800b1ca2009c041803f0ab206dc4ab8ee5055212fc0bd80af036a06cc76d8e69058a233c0868ecb1d9a09dc0a0808d030e05f418f81451b66000c37587410f2a422c80d41419dca1be43cc8839028105ee772852d02832cf476e413f8016394429f81890212156477241098016394407f846f097e1f7c2778f631dba041e41c8a7b20e9041600f80270c2a183c766817b1dd503660ac8db2816310a49424059a53e1b6202bd22720622192028cedd1dc614fc6d992270de6102c3dd88651dc20e6c23e91330b623bac2338c1f1085002e0058986808306fc743400b81b23b7c20b8ee50162002c02881071d0e015c02c8ee307ce0ea43758713169e010202cc0571b66014406c8edf00b23b7468c83ad08ce0424775405780a2036476f8d1900ae3b8c1f78ee902120b4a02bc0d907d23b7a028c0591dba02c400580511dce155477188a1029e36cc21d88d91c4d01460288e87082e3b945a78f850de21edc05888410e4a389a028c05f00b23b7420b8ee5020a3b9c26181b3029e36cc0288ee308ca0eb2028c0b1214a097c0a78db3063e13bc06c8edf004e11dc4ab812d0552002c29f805100ae389c74e80731082036c37587e30e8211cc88a829b1dd5041605881c31f5e09f477084ef00b23b74005853f0aaa053c77188a91b65036606c800b082e01641e58497029e100a06cc0270162097471380d91dc60f2c005813f1cd204142aa8af2820b02c420b8ee500b23b74005853f098e42343cd8f850f9a109c2718e870db2041c8f140d9882e3b9402c8edd0162002c29f84631142037c1d684911b661ee40a087991cea39a202cc41701b23b8c1fa8db3016203b4713825b1dbe016477288410dd61c4c0968105020e39a474384c7084d036612d8edf0162009c06c87b90dde1ab477086831c4e21043db4683888a097206cc25b1dbe1bf420b8ee508c6122402c800b0a7e053c6d980e301b21244713842910820f2437884090f9a163436c868309c51bf623183991dc21ab43dc87b7001614fc07180d90fc21242356c4171dca1e646718683898e261a295c47f21aa38642148e2701be124212dc7b504b60f74771425b84b6389c005843b085a3b84040847d0a563bac30782688a57009c1f08ee90c2a3b3416080d703aa404a21dc8410de61eec37686f701b6002c29f849108ce11847758ee101021ab413d8ecc84b702c40768ee307c636cc07180d90f72) (ReplayFast.packedGroup 6 0x112c46e8e2712d61e92025c00b1ca236cc01c80011cd203f40018ee11dbe0e442348edd0096014477384c71dca15440338ee31caa13bc46e87a50f321e3c8bb83b50ba217f2033c1bd00063b84234922701c61bac7228789119a3f9402fc60109de2a9c77540378aa2009c29340018016394473480fd00063b8476f8469004e10a40008ee3006e3b740258ee708f202b2028c047211a00fe3cd879f1f0a1bcc4568ea4806f39a40008ee31dbe00dc713839700063b841f8837f1dc900de73480011dc6000c7708edf08d2002c7288d1901da065474381ab006e3b341fa8db3007203840d084c700de04dc375403781da01546e88384800310a40058e5101fa000c7708edf0722018c03c8027085a10ac7138edd00aa14048a8848b030e069474381ab006e038c0728db31d9a056414582951dca3b2c74e84c7000207c483e40378356002c72880fd1dbe000c77080370e2a1c5c3908bc102d60aa42788ee7037a23242438eeb055e0ad4766828b1d9500de0d5800b1ca203f40018ee11dbe11a403180791d4a41bc2638ee71dca06f40ac8db3007201bc14c81550dd5007e07f8e86801f007c01386150c1e3b344428eea8013176c8cf4003807e009c0048e27000611d4220819a8007000c76e803f0102009c771800f1b66017407192270dd61c7c028805f1dbe11f41cd81491cd200dc06b815d12ae06a40dd8ee71d0e3f2c76d846516a60d3c3914037810200fc771800f00be3b7c23e83eb029239a40018edd1b66489c37780d31dc636cc071805d004e019c76d81b1006e09ec47d82b31d9500de77480371dc5019e7748ee3059a0b4a02fc03f05a2118c01f805100063b740078db3244e1bac38986ef01c60174013906f1dce15440f7815d1d0e0aa403a81ab0e0101460058e5101fa0b42007c159007d0026005803f000639440048e87031205646d98edd008e0f3421481ac801301cc01f800b1ca2052473480fd00123b9c0d9800f124e0aa40288edf15e6132c7ee80db01b101461f2803e801f00fc0a48e6900123b9c0d9800b1ca203f402f807300063b740138ee3001e037c0c3805108ca3b7c23e895707da0fac1548fc707510146231804ba0de132c38e879f2119000e01f800b1ca2012c71383df1dbe0144771800f01be062474381591b66000c37581491cd212e40048ee680a30fc401f404b809600fc1fb83f11dc63ba424082d28097111492a403f80ce023401f83e31db900fe01f818700ce02ac74380511dce002c72880ff1dca41d40488708807f00fc7138067009601447738ee50016394401380a3088211147718edd0a8212cc05084df098602da050c00b1ca21f24048c7131db202da046c03f1c4e019c02580511dce3b940058e51004e3b7c25f808d014610a422084451dc63b7444c9245134902360288ee71dca3b7c25f8af300ce002c72880ab1d0e03fc01f8e27030e041c76e844507ea3b8c2a087df07f613bc7748a8f0b36170c0ed8c6a80cf014477380ab1d0e00fc7138ee5081a009c6d9808d027e03847718ecd08ea110405880eb1dbe019c0c3924b0211019e25f800b1ca203b436c8edd0966114441c40518016394401f8e271dca009c68c80af08521104222844708923b8c76e8067013e02846d992270dda1e344d28edf02ba06f420584530122014440d85b513c20772050c0af007e389c2228edd08823b8c2148ee5001639440508edf134a1e2c3ca8e75016d0286057803f1c4e019c04f8445089202840de83ef0016394474e8ee51dba12cc0138ee90b2e1a2c2be85df18b10286057803f1c4e019c04f84411dc63f9c0604067801600fc71380af088a3b740138e5101563a1c07f842908823b8c08680a1030e3b9483a870f0de2489c6d9804709661c443c983b3071e1c2438f851d081a345c033816b028a06ac734410d8016394477284b3008e012c0298db31d3a489c376878d1f920ee410a911a815f02bc00e87b2815f44b476e847f001639440558e8701fe00fc7138ee5004e028c0c390750e121c7c21184ef02d602bc0d5870b1cd203be0a28db2815b155424e40ab81563b9c0568187028102b60778ee31dca00fc71380ab1dce11fc2818e191dba002c72880ad1cd203f483a87090f2a39d45598ede815b02ac773810d038d02ae01f8e27032a02ac01f8e27081a03bc771813f1dca150428e800b1ca2039c22284471dba12cc51d855d0d9a051451f8e690bbe06d477483ef1dbd02ae01f8e27081a03bc771813f1dca1504232800b1ca2061c0738429088a3b7402384b3015612443dc878f0f420ee42ec84e4815703bc7718ee5007e389c0c3840d027e039c2228edd0016394402384290f3a15042328161015a02ac0728ecd028a0a2c7f38e691d963a7426181f10932211c3e8413f9b66038c04640ef804e00fc713844108ea274c01f81951c4d00fe77280810016394401f8db301b621040778e8703120a5c0be800f02f63b72077c03f081a03bc77385031caa103401f80ef1dce140c09f8edf08fe3b8c007818713de3dcc0a58e68827f103401f80ef1dce36cc09f8ab31d0d04fe1cd800b1ca2062412e403f807e0fa401f847d1dca002c7288ee3001e062474381451cd204fc5598ee6827f037c23284c3035d00fe772813f09120fd41ff8edd1dd200fc05bc1451cd100fe76f838b001639442598063007e)) (q (ReplayFast.packedGroup 6 0x36428785330216053c36480d10c92191c2829103226604142ae892706c61b0c8f388c3167a1a9434485e9080d04160a980cc81a303340a980d081b3143c299888d1971033606c81e70a661b2428780cd24f2479436186490bfe1414881840d037e06dc082816d020e04348d08489013a0c6c08785e91cf5043e2a6912b219d043693c831c8213128455b41078d9214cc2879042820b033429991e50c921b24361850f0a0a1204061860c819b0794446850f019a0b3435b81d2819b06ec08280d506c603343249103037e143c2998505255e079c36481db1ed600bc08381590aba125c2104105819a192444686c902110366299850f01b213a45d140d983ce14cc364850f020a4abc06686c30c92191c88181bf01b2041a084c0d709d214c2083c6c9063a470c82140d983b606ec36481590aba249c59e836301b20ffc9304105890218348f384810a661b242878037059a19243259103020a331c61a8f6b005e1c9c2104105890200dc32491030a660b348f386c9020a108492a802f020e230c0ed8f6a820f00740178845122504162e08197029903fe2ef831a81df13045d240eb82660372072c5e10571038e250887281bf145438c40db845e185c10688210c46117a06cc26d0b75034e01480171d560882060cf570b2102de5b08af081631a9c19a833906024752057c56f0b2902b62cd8b28815707a40ea835f0656035a002c661000902862fb866100ca001c655809c812308bc000408f8946151a046c5190692027c1d1858680cf30ec5014063936a28f202fc5db00cd015e5bf8b2305e2017c6278057116e313202bc05716fd017e02f819100c5017e5bf808d189a015e02f8aaf0bf2018c02b8c51164619743e5882910063e8c36d92a9189e081c8aa408d97d2018c2ed8b2300cf0b741ea8aa30c621ea2031cc5316fe19a46dd8c5080bf2dfc6288b2300b31a3413740578d1a314202ac21507aa18d48a240538c020b740b4405180a21764028805300aa0c7460d822305ca3abc59283710efe1e043ac88370cf618bc3338057022e0c1c598405784463abc72b8057159a136c558405783b627ec558811f1661015660d805300a20b9418e8d3b2659014e2ef805185ca2b7c1118c7f063a3aba023cc0919322b4c5e98c45168d010601b81ce807f18d417f4039813a2b7a01bc533019a0b348f240279996007e686800f8496353a005c23b0cea33ca004c6cb23f9000e1798966800300040078ee68003007c76e800107ba3b8c0018ee1001610b471380550852122c74380371b66038c00484f1011d003e00f8edd00020f7477183e11dd206f4082400b806e36cc0058e510072000400f8edd07ba3b8c071806f0de61eec0018ee108c20f8477480091dca12442a08ee7037a003a00fc0091dca002c72880371b6600e400080031dc2346425986e51dc611dc1f38ee9049e3a7400f86ed10820ea4713832503460e1407590630899007e0058e5100123b9425980371b66000c770838d000200e43728ee307ce3ba41278e9d004e1e347e483b3085210bc713929f030e065400f9074801300dc6d9800100063b841f283eb07be3b8c7748edd01c610ac1c68008806f00041f181591dca00dc771800100063b840058e511dba011c1c6842b09660ecc711879109de1f341f78ee90bbe139429f873e806f0fa4000c001028a36cc0058e510072010401f8187006e000c7708edf0722018c03c8d1906de338c1508e270f3e3f240ca86f31d0e319407f80e10daa048c7668209070a3a740298dd080833b8c000804101c603ba020c0031dc200dc76f8ce30f3e1bcc000800b1ca23194077403f806e000476f80031dc2002c728803f1dc605146d9803901c6010201fc0370002000c7708edf0722002c7288027028a36cc0a480391dca0dbc7138ce3054203b43cd878d1dba1f344d284b308520164270403780023b7c01b803f1dca12fc773805700a23b8c72a8f69142e06e4001800b1ca2009c087813d037e006474390bb0312028c71340519dbe00fc7728001006e015c0a28db30016394401c8027037207ac25f8ee7097a13140018ee1072211a403180791a2e346c03380e300a23b7403784d909aa1bac37687950dee3f248bb813d037e006407d8e870da6049c5f3856705ea389c36e882b0a02113c4aa87570eca218c0978b8680af3b7c01f8ee5097e3b9c01b800100063b84234853f0aaa3b8c077805180063b840058e510072038c02b806f1dba1bcc3dd8491085210b42808e26807f052400040378002052401b8edf03b6061c00081b90006043c09e81bf01f600fc289850a807f3b9425f8ee7097a13146d9800b1ca200e40018ee10722018c03c8d171a3639547b48ee3009a038c03786eb0dda1e543698fc922ee159c17a81250dba20ac26a84d70eae1d940978ba4806f0514000cedf1cd200dc00084c702b23b92000c0011cd2000c7708edf007e338a025c3311cd900fe0058e5101fa000c770839108d2009c68c87970f361e8c7c2841520de109c9178ee71d0e3b6c03e88c1112208d4176833106f61ae410140379cd23b7c0018ee1001639446d98039006e00fc6714037809636cc0008e691dbe132c2638ee71dca15440de800b1ca200e40018ee11dbe0e4423480371dc6038c03786eb0f2a1e248bb88dd00be105201bcedf00063b8472a803709de) (ReplayFast.packedGroup 6 0x340c38ac30096434c5f189e480d3003403a807904c1012e0068921001a23a400689d5009622bc006865d00f201dc4fb868d2362279403290e112e5012e006825d12be01cc03b87ad04be1d72006c25d032e012c003807100d24ce40a09279255e420c0064141828201a402586c70ce2197c0a689fd10221f94209414d8d8e19c4115414180d207bc93c8aa103820d9a034c04b0d8e19c403a807900ee01a41158e9080d3012c03486c70cbe06740cf81de80d31b1c338807900e601dc1158e30809701e4039807700d205340258179028238c463b927915423d2c016827082834ce40bc814d00d2197c0c288110ce2299c93c8141083d06160bc804b029a4974957417980960534034807500e601dc0bc81c3039231dc70a925d13d105e60a6804b00d22b6c338865f18ee061488c8cf9005a194c29e807300f201dc71880d5090e120c2ba81790c4d012e22c806900e601e412d80771c62099463b804b02de0534534425b829a4cea0bcce41046e38b20a6c3490cbe1b1c12d40698692197c363825b00d2053403a807704d205e44988b2111a105e603a80790d1e05e4861426980ea01dc4978b21118d05e63ec865910950536034807500f2053449989b311aa1d4c3b987d9218626320a6c06904d2027c19486c70ce201d403c8077267617c474840698d8e09a404f865f00e201d403c807700d24cec7488cf519ee0a3c0bc814d0c4e04a44b690e1139905e6038865f04d21b1c034807500f201dc13b89b30f8a277a034c09501320d242898179064601a4148853906720d8c06b4277813e196403a807900ee4cec67b876923623eac4c990c3137109a6363819f0692197c0efc2810d51065e0cb834904d1065e14087f109ce065c03885170aaa32e20cbcafb0686189c28b86cd0cbe01d403980770aba2f240ef8413032e385463b8015138a387c70985a52266386a136c07300ee0f1a12fc75110ad097612e882504bd09a61408afa84bf097c44389f7031f266c474868d00ea01cc0c74267a5b2430a12fc8e904ba01d403c8037137e097c4a187530ee61f64130d0c31335097e12e8517068e1b4403882812452022432284ce84bb01d403c807304ba3bec4df899b21861f6c39988e919a20764443425d80ea01cc12e8efb11d2097c4a187530ee61cc4130888719a2266a130c8e904be250c3a98771101e09844f290d313ed09861a386cb0cc2096a12fc6cb06ba124c4d6825f110e21a486f812f825e1afa12fc8e900ea01cc4cd811f1f62334212ecefb13a9096e1408eb084871444433423583c2001a0d5c1ab01d503be07780ea8453285457f4221a0520a9a107cf351c8e10b479b40338066245c8874209a65a18d4104420d8d263ed43b082f306160844546420395be080c7b08de884130c144e5420395be20bc7b0875114662a720ffc1bd04cd07ae5de90a283bb07d45c441d5890642242f2882c83a73bb40ff8ef2839b159403541b78ff21b6c06e41b5868a0e1c1448b34830710840c141b3827647e41c341b1919e254a0d7c5df024603720d6c1ad03ce02720d6c9b50d1a177c2df8d8083571dac07c41a98a1a19e447884dd0f921e54671893e834b0e0c72486e083473c4c0ff8f0e83430b0415f419b91a630d20cac3af0b09064e246865b14b63d820c8c6730f8d0626334919083030b744ee417d8c021594346896f0b51014e2ea805282f71974118846b0d260b3c10387751f4e0a7a0b6c96f0db505ae28b8cc682d34284003415994863842049c07f012505562bf89a680c301842684153a3de26ea0a6c56d06a5052e2888418829333a452a414183820cba09fc62d030104de82a845c80d71754035412f83c20732092c11f0946059c29189250edd048e32b8c60821f2aac5d2410d8aca461a075c0dd0d1a03ac5a3919315d503ae77d80eb168619d408686c7021e2d0409185d9168d048e0758135168503ae2ea80ea821b02745a340eb821a2d1c58482dd01d5043608688f9168104365848aeb05ba0434022834105ba196455180570c222c542fd80dd00da157c417410d821a2c22022c125168e011458481370ce6048c2e58260824704bc53682d901ba1a3409141379686175409780dd14da2bac099c6db0ff2208454f4045825e29b406e8133168615942ea804510421fe472d8aea826704945a386c701ba29b409788e5168204945a385e10ce62b5a097c0dd024a2d1c53685ff0c022d0c33a86c708ae1afc5a0834b077e176c07c920506ba1ffc7bd8b08824b177c06e868d0249049e1de88b4824b16bc3338b2e8247186440f92e100ad043e2f08ad6821b284407c410b8cba0b8a083c65d11350416330919c820309146f640f995ee03440828bcd01f22f4c2f3899481a3041c5e6810101a22f4a083caf701f223e45e941058bb22f4c77d80d082032d6c57b85dd0201036636b863107a9034606c80d081f319dc07c8bcf16b6471c41a87bd0eb21eb454485f9116a015c5e2885113d503e65e98b7716b5036606c8bcd16b62ecc07c85ff13d20d2c08240f981b22f345d98bd101f22182082ca0d15ed03662f0881c81a32f3c57b8ab9116d033618e8000806f00dc2748d9680832a1c4c28a9c806f223429986c90a1e033406881df0326440c2848649006e15ec02040d18a1e14cc066810b03ce1b2406882ab113e19242d340d1819a)))) (q (q (q (ReplayFast.packedGroup 6 0x18a0bcc671006e01320b2c671029600dc51386750ce2052c18d803725521d7440386db00c5052e31f810f048600dc33a80f1040e052c58f8bbf141636020a5c5df0c7e043c12180f1040e04ce3a489ca821f04cc33880450d9619d4331863f0c92177c0d6867b10761b8c0b280f10296043c2f481790c2e12240ab815b0e3505e601b863f0d9604cc3388045035a0594078810f0cc619d42ef85e902f22b3433d883d0fde17fc17c417982b63b1a0b2c2070cc6177c33d88350eb20822099c6750ce20c6c3318165021317540ae810915e204cc53a41098aca1a342ea865d02f22b04543822f05e2042431e41798cba31020b2c31b02bf18040aecbb101ba311c56e410f8a22419a07fd2a9016e0c2a022c045008600dc3658675036600041c380f50ce218fc325864901fe041435482e720760aec59a81d90bee00040ae80f1063608bc087415d908a3ab40c140ff806e0b3c36586710cea198c32585110a2603fc0ae810f01e2360410381b50cfa20d441d87590f7a1b8c0af893d1fea03ac6398ae282bf06ac6398b71220e2dba087c10f17262de405b8b87091a441c26a91cc82bb19c471a80f50cc6192c17382bb166a36648c58af1016e083207fc67101ea19d4331864b01fe0b9c15d8b35045e0c6c5ec918a81ff19c433a815d045e03fa0aec5110d9619c433a864b045e0c6c0788207036a282c33a86711c6a144401b86cb01d6274458c869102f1011602286cb0cea06cc33885e9234239ec0a281b9027a47d419e404583b2010c01b86cb0cea06cc0008671008a043c5d58af1172608540b24045806e19d42ec815d171a2e9c5768a1f09b2175c0528b808087079c3658675036600041c382cf0ce2198c021851d0d8617fc02285df0e850576647822f173d02b62c68454808b0c6c5d6810f0a3e02b2021c6750ce21b2c0d9800102be043c1c380430cc60574022822f15e22a1c108816595e22e1c0b281d9016d059649b830a82bf1b2c1c386750366010c331867102ba0114000822f02be3c040b28b7c82bf1b2c1c386750366010c331867102ba01142eb8001045e03ac540821101d619d433180571b0202945a58a4d046a03e2022c6710cea0c6c0c2815f008a059459d4185974205945cc415f8cea19c418d866302be3714567415f82ca13642b48ac682bb06cc0af815d0635057e00080ad045e2e2c7808b7a815b02445c940438d9619d402185d902be02b40c28c70815b19d433180ad02bb31ac2ef81ad0fd502b62fc80010d96198c323864b015a172c33d815d106a081c0da8759032e08bc57341979fea02445ab415f808619d40af887d172a024463e415f80861764365867502ca057c0c28c8e82bf010c0b280eb0d9619d433186470c9617e40af8ed7015a081c6118ba082bf172c0ae8207036a03e40d68b4a82bb2dd4011404383b219c433a86cb063606142fc80ad020a0b7c13980f5010e057c0c782891fce1634021895720b23dcc2e78f191dfe3a641908b5e80871b2c3388bf3123a010c0ae845480873c7471e8f1f1e52428c0218bbc815b000433a86470b1e067448e80ad0d6a065a0cecf7320e2065e796859f1e3d06163388675234217a40c28f2d123a3dca0c7c647020a2dd428d415f85be03d436586470c9638bc0da8b35243606fc13e8957051a24740c285951dae0fec1cf815e830b19c433a91a10bd23cb435a80ac82f312348bc85ff062e1b0a0a6c48d10a621e48bc41418d960d7c48c80d6810f4a640434113a522257419f8ea8814300dc649407988d630c48bc881f049a187203acc47063501ce08b808c80d31d3c88091ff0dc613e2025cb1d141e022c53a400d801a012c8c4800d0cd2199c482404b906a012c00685d900d202844ef81050fa61eac03c807300ea26e401b8511022501d603a807912d1044e4e690d112d902863469073001901de2ef8071835a4cb2034c075001a176441a876d0e5601cc03488a7111e01c4011888b113a1d4c66888930142216a038c8350eb2081c954888a80d320d43a690dc80970274006c00d04ba22f4479804b112e01cc143400d801a4334398878523310036025800d04ba01cc03b885b10d621c432d885f00d20844089863504d901a6006825d10d6012c16b885a809701d403c804b0e5a1ca47d18fab00e201a4006887711a225fc08f8e111215012e034800d00ea01cc025887711a233444bf404b80ea01e40258071a18613ec25289788097012c14080770faa3e8c03888c711fe19749548db1040e26348aa89930252189a038cfab0d1e196c3b4406980d2012c006825d006e217c45e80eb219a1cc446387850e5e01c2034c25d00ea01cc0a0814d00d2252c668811f11c501a60a0828100961b1c0a680690cbe0974866872d0e623e8c3c292a90dce0dc41b68207059e0d2c93c892f0682436c86282a6829b00dc488814111fe433408f872d0f7e441c482414180961974276800d00961b1c0c8807900ee189c91b888080d30034348806910be197483c875280d3050403a8073006e03ac03480568283012c03a8077219a1ca47f58753064e0d2c4638071a19a1ccc3f992790a3a232c26a854480d3190c3a9404b93ee00340c78886801b003403c807500d21d2c7d5804b04c226fa025c037009501a60068069115e0974879895e80d3012c01b800d137e01a43eb880f13ee) (ReplayFast.packedGroup 6 0xab494c81e9180101c603885d9020224ec2ef8d910b5d0406038833f06ba058c01b814b252214ec095867703c6056c0a091a1026206b46bb866480e301c40808023040e134c2ef81328257052c11641018cc21b2c2888c6d0bee24ac012c5df004901c633086cb035e23bc08085cb0bc604ac012c1ad004a01c2095c6cb067e0d74495814b0d7e1b044d184ff13050096348868d10da23b40124101835a177c3658661035e23bc0958345020a4094102810106ba30d40c49286820304ac36590250cc2090c10281af11de08047ec8ef502020dd47954101868a3c5415180e7020108061a286cb02963cac36082010a7214ec4968958840b0d1436582050be239b4043420580fe0d14365835d04c6486c0a58d9f03c61882095c1af0cc21b2c095833f06ba24ac2f584ff11861b0c1028f92825704ac18c8022825735dc3658207025506be2fb80230bbe06b42c58da08257462c32b862b0cc6199c3349335035e2d5c0958a7c83df19ac3bc4189861a0ccc48140d181d63fd40684123845e2bc202fc12317ee017c0f78c7080bf048c5fb8b330bb2017c18d41239df6048a0acc11f02b1048e18d81230bb231c2091c31b1666062455e8345045631ac33085f917f2318c34785df000a008c103812284572ccc18d8c3f09b608ac6388189157a052433e92a3107a29143f7806504b23082115c5d9063507be47c831b0bbe0d648cc41898cee2e3c18d8b330cba06240f780371f06318a0f7c31b1666084463581ef234d04a632e8128826b04d404e88f917e104d65f581350bb22fc209ac22b026a2fb2115cbeb16c6220c581421f9f6a18ec303420d9b5a2b82104cae7045e2cca002c515000907be26d8c3e8393087c8648022838316cc35f400d801a1b520dfc00d0da5034e0698d5a836714d40ba40798cba123403c419f87aa085490441319df617a2059c0b3128904ae1798900814b0704098809d014a258409540a5837e177c0cf81ad03c206cc52480a5189106ce346812b8256462a0cfc1b306ba0d1436581d90392192c33a8b4503be2fcc48e81ef0a96056c0ab8409031f17a40cf818e83df176433a8289031e320c5cb8ab51909077e3258b450d2e19d41ae86cb0c1a1b0c7548aa483930d74365898a826306fc0d9813103b24c3c24786930ec2292c5ce86e71895065610a8194811b02343748970826306cc0e081bf191a04c46438c03247624243ff4131991a300c098831b00a62e72098c5f9261e27042f189a7116a4094625820705ba2d94235823114962f2c1a58130838306cc24781c10392300c987889b1595072604e81c1837e06cc0e0848f0392177c0f7820d18da077c1088208841b03c410382098412282c3b082930d2508267fa8a0b16b107be0e485df067e07bc09585c10cf603c441a82070eb20c1431a918a83df07242ef800703be08445058b9505061d220efca7f14021d6c08f8aac83a7175454f41c995960b644e08b9d02ca0a1c18d835f18b63234614827f01162f2c5258495000d07060e08c870bb62e7445c8c8c8383070450d83b083832b142ef821114162e5a0dfc1b3167e123c25441b9967e2ba42ec8b3918b62cec55a80dc836706cc0dc8efb160d06e6363867115ae2ba42f28b3b036b014c06e41b383661b1c27681911ee2017c6418b9700a632120d9cefb0d8e13b447c819117fa2ffc10a85610b022d9a0d5c6310c6a085429040d3823a337a05dc0d30175068e06e8215193d002e1a2804500161ad40d5400b8c962cd41318671068a011436586750d8618345f9891d0702002c0ab815b034506ae1c086cb068a021c33880450d8619d40ab815b03ce074472a8aa5123a002c0d1c409033f17a42c68402801719c41a2804503ce055c00580870cea02ec0c785e88017021c36586750c7e192400590ff01aa1b0c0f38f72833b19d4338831b0baa191c31f864b0c920c74048813b229a054c8f7800b21fe08e461a80c30036028c0cb8f1b03963cba0cbcb750bd101d6338867500e906165128c47140d05e65c98c47158105965ce8c4715950536347865d10961f6480e8161066e043e5468c4716bd03fe33887630a7e19d418d8d4901fe289451482e914ae2dcc0c740ff8ce235243b1853f0cea0c6c0878b8717860ba449c8c590faa063c7d1820701fd043e0878bc70316319a08ac6711c6a19d418d814d01d62c7408a8afe829b19c471a8675063602dc0a6816514a20454514414d9c6a015c2ea8bc30d2205320b2c671023e059463792510355059633a86710636043c5e381158d2217540a6410f823e25048838b5f242a1f0a05bcc2d146e309460e886f1775021e022815b010e14e436586c30c7e24745f98165021e0764022824302ae0e0420186a312b2140411082a7237a016c4a683bd0a49021e33881651c6a1a8c31f810f0486052c0ec80b7008a00dc33a80870d96192c0bc917112b205440ab815b03c6074422d823d01ae0b1c13186c30e06147427e84ff022a060c4be850d180e28e41de859d03a609140d141838bd21c6a0b2c63f021e090c01b8671008a19d43658649020a17a40b2815702b6116c38d41798d960b7c170860d01ae14ec36141658a7230f436140b7806e19c4087814b02f219d418d85d50cc6191c0b28207042a296408883c5077a25345c88183016e2e1c5c989411749060e32e822f02fa)) (q (ReplayFast.packedGroup 6 0x2b82002c0eb210e03e2001c00b03ce008c001800b006e19c49878d490cea0c6c3648e350cc618fc0028af1169a2cfc06e8b111176019c53c8a75004a14542fd90db0081009649484ad16390016011831b00e200dc98780051fb62eaa002c023063601c401b930f000a0bc443940058b9a00dc011930f0a9a2e745b6860114f201dc6678589157e2a1c5bc83a71012207c0eb4003801600dc338930f0cea0c6c0018005004a01d45788a750272014c58840758016170433880371a9219d418d86c900ea2a1c0b5834116c2457c5af40758aca38d4331812e804b1b24338854d15ba05ac09c819c800b000c00580370ce24c3c00286c9004a153406e8add05e205ac0658a5c804b19c400580371a9219d418d8e350cc600945788b3f15ca2c72012c565006e4c3c0978037173a01dc5bc4003801600dc338930f0cea0c6c71a800315e22cfc45d80dd00ea009458e40758aca00dc2e08053162231b419f8a0f045235fc57f4003801600dc338930f0cea0c6c71a864700ea15345ce860100ee2de42e0800316da29e42e58cbc800719c433a831b0aca31b419f8a2500062d7a03bc601004b21fc08640058ce219d4002802306362cac5c38c47156d0016011800b004a00dc33a86710636312c5c38077000a30745728c5e80ef19c45c3800b0d9200940b5819c804b19c433a802306362cac5c3888318b1008e012809c8017002c011809c80e315842b28c9e808b1a3c548404193862bfa005c6710cea0c6c0208af10baa002c53a82d9008a20840af8618808b06dc18d400b8ce2010433a831b01d62cac59b8af100e238d4331800b15fe1a440228b4d00ee2c744878b110d96021c21a8a61167d021e02086711c6a2bc433a831b00e203ac595800b15fe1a4403b890f16221b2c08a882906961d9c10540778ce2010433180710cea0c6c0758af1166e2cac0058045169a0f043388065141e19d418d8123166e191c31f811123de000418e8243037208a428f80b4808b2bfc17b869101c5002e3388b370cea0c6c0228b4d044a2c7406e86710cea0c6c2ea8b3709422bc497288a300a60e9c2068b111592002a022c67115e219d418d804500ca0374029800b1621011658e80dd11760732020c6710cea0c6c0388045010e01046378ba5188e2b4c03b8c2d015a03e40848c9910d218042b29223190101de3388ba50c7e01940498076815b19c4637867506362e946238ad30bf21284323869108d6493c8ab4041810e19c433a831b00e238d407f804102f212845878185015a043c3b481ef0aca0572056c6710cea0c6c0bc864b063e21a41a181650a3e02b418e8adf05ca053435c8f08815b0c7c3388675063605e4325835d0299010607f8041010e19c433a831b00e2044c05b8109015902de05b848d22021b8c2ea821f1292288a089c0ff0082021c3388675063601c471a8663022604c43008565026601e40358b5e82672de46128bbb0baa128443d41318ce223d461c411381fe01043388675063601c471a86630c9621a46a4811318f630e464685d5091a147c4f884b502c20b746d38c14822718042b28113025f0bc441588030db5044e5c98b9d03f62de207fc0870ce21a3406780ff10d24c3a07fc6710e05033e5d88c7b1446485a020c087008a19c433a831b00821a345d880ff02f2485c08f818518da0c7456f80ce81ff19c43468bb100ca04243814041810e01143388675063601c471a80ff02f212845878185000e31b410187cb0082072c40f81d281ff021c02280710ce218fc03280ad033a090c08480fe815b2e4c51284a1161d021e3388675063638d4331863f00ae2e1c2ea82f1045e311c55b8c5f0d1a18042b2805300d618f409a8c1d0486352203bca5102b23202022c6711c6a01dc04380450ce219d418d8bab045e31d4649863f0baa311c2f48ad9015a321c28f81090626027c35581531ded04260ce800b86ba002a056c63f10d2024e121819c808b19c471a8077010e2eac33a831b1866311c56c83410126029443480450339024e5728c9e810f19c433a831b1756198c5eb822f0baa05f40d1846a80ef19c433a8055063501c633881ad144e19d418d8e3500c61a340b6404586ba021a016c2d51831005677d80250d960cfc1ae921b2532079c0ec81e3005a050418d8149008a154c94886bf0256056c0ab85ff002a127419c8b45030606240828108808b0d74016833f010d00b61ae9299067e078c0ec81e724363bec36580710c962d146d3869702fe035c016891d17e609ac022815b02ae102433a818e80e30d7494c833f0d964a4435f87e703fd010e1ae86cb025e4a42011c02300e2258403b402580e202943478076804704c43658025020a0d14139807106ba177c0d680930c96191c33a81df00862d146d38bf317de008c14781d902ae056c0568e47041e1cec6f640238cee008c0cb8ed6812704c4012835d0d960d142fc8071252225740898cd30386193c4d183390392049c0494025826204cc636813f004904ce098813f004604cc330807103e615b475681f908360bf209fc14b000e04c409986cb06ba1afc9488661067e01c409f414b82661b2c1ae86bf252204c4330833f00e2078409fc13f0bd504ce0d68663260619d4038868f0d1a01b43f692ff188e3222098c1e700e2176419685df031904ae36084870d7d0406195835f06ba) (ReplayFast.packedGroup 6 0x190431f865f07fe0fa46af80d900020ffc6af80171a720b2c1268d00801f121483f40018052009c2cc800f0002005c33086a10d3a007c11182a3006a00ec6618cb3196e02dc665803d00920e9c1e5805d82b6100a01ecccb197648c41fb861b197e3314660839100fe051c654403b8d3a005c35086610446267c00d82a3006247d432a8251048a348c69385990076347491386eb0f2a03cc68f85b10c2634a201dc66107c2186c40a8d1f1a42027c81a812d0f3e00ec66d403580521a7400b86a10cc2003c00f8223133e07b400d82a3006247d401385990002351c65a8d2b1a2634e432a80b71a9e00d46a08f810c3620546a2809f206a04b43cf8cdd00771bcc63240358b32005c01e8035017e350a01ac2b10cc2088c1398599002e197c2d88d5108ce01bc37587410e6a018480d89b106a234fc1bb831c8053000400b86610052088c0fb902704e642c402d80351a8e32d466b85711a8100d601481f72162016c330822304e6409c0078001006a09146918cd50ae2347201ac0010052409c0fb90b100b600d4330822304e6009c007865f198632cc6528cbb016e00ea024ccbf0c2616c4666403b8c26428c2188ccb199a094c2d88cbe8053003c00fc01f0052048c65740298496235a00fc017196a007c67e4027801e005c330865f0bd246840898cca801f005c330865f001e17a48d0823d1996353c03d80170cc21a8434e81f50229003e013800f00020124007805d0052009c0008661044600ec2d9807a80771984111803a80bb009c00780010b6e16f46b886131af500a6013800f000200a4024cccb198616cc3098ccc8053009c0078001005235a46b585b30c2635b2014c027001e000402485b3080a00a403d404984e6009c2cc80010cc2012402e809d1ace03cc3cb86f72146092c66c81dd1a1d0276309802680bb005c32a8d731636358a024c029007700ec1258d068077184c1258d0e804f003c00080170d421a746a78d470b6e350c01d8027002e00040078d4f0b6e350c6a3803b19fa198432f809c8077005c330865f0052248c0ee82231a8200d466b827303d5003e00b800f196a00046a385cb0c1e35442de8405002e00a401d400f84a2003a014c05b1245003e0008615198500060148001001e005c128803b849e33f2014c00f002e32d4000824d195d009e8a6829e801f003c1fe80fc801f18fc34a800f08f611e435e400f8002003c0878d08801f009c000800f002e254400b824b003f0904689400f8002003c013803b003e03fc1f98029009207f47ec404985920fcc00b86a10d3a0a7c02486eb023a1a7c330865f0d3a06ec4648c7f015a0142024c3f30f2a01740248d2f1a6220e41c58d33079e11c435d8d3480bb3414681838b10720f3c68584710d76343a024c79500ba005c0f8824b1a8635041c591e9037e131c07d81c519c9007e0138001002e007a01dc0270002005c01d801f87ce007a01dc03b080e00046868599001e005c34f863f0d42038c24b85ed1b9602ec07086bb0e0900ee2cc8048804f00046578017196a235c0008caf002e1984350865f0d3a009c24b8cb7229a0a7c01d831c804f000465780e31989003e013800f07fa332a007c027002e03dc1fe800e81ef009c00083fd1a19009e01385990002005c07b810919fa32bc6868d0507e600a4681838b023a1bac3ca83cf08e2343c2d98123848a33ea08ec0170e7a33f2084c027002e18fc34a8109196a332c11f81c11965042607b80170212043c00b824b1a72054466e85c7023a155425f8d4c821f005c662824b1a9504261258d4281ef00041f380f681ff343400b800e804f000400b80270093198432f85e8805300a465d8049195d03f600080f7802e009a03dc24b1a19000603d800081c313d442c4001802e1984350869d0246000205bc01701c100060008017016e03861248247196902de00b8d1304a232ca000c0170d3e198435086950d3a02dc1f38ccb1a9e000408785488003198411180b707ce0f94000866101c200c448640e18d42005c34e89bd07ce0f946ba811d1aca332c6a780e101fa1c2c0c3814719d6130c07b8d791d6a06f40a08e5481fb03f40a38cea816f005c05b80ff1a9e042400b86610d421a74091c1f5229a04564cf8222822704246a7410fa3be04261228d2681ff198432f85e90cc2088c8b68001002e1a8434e80ff03ea45344cf40ff81ee190431f865f0b920c740e889c8816f0004330865f197e32ec665838b07fa47d42f48cc50b3201fc6548143194e047425f81c7199101fe33091f50446005c350869d098e04741e88ca70f3642dc8f18f850442109c0cc8cac800300046a9807b80b6005c33086a10d3a088c01890b10792112c1104001802e198432f8d39196e01ec6af85e907ce16646aa807f048a000203fc0171a72038469e8b1b1ac101ee00b82511a7100ee3838c7e805300f401d8d02802f02dc00b807f005201ec72e915a81e335f452c40b78c7e1a5405b901101aa06c2069c14507de10040a78ce71aaa356c26380d281c7198432f804d09e608546be8c7481b317148d040b78c7e0de205ac4c3062902b609b80f0813b008c63f408d822e0232049c3bb1ec1021e2ed844280ef08445ae4075823e0362038c56503dd01060118c590d8e3bec09a84ed032231545c0805318ad00963368ff71f7e3eca005ca13023e))) (q (q (ReplayFast.packedGroup 6 0x28e0118ba48143008c5dd408f80462a32046c02316bd02160118bc28107008c5434079804628c2031c0231451017e0118ac080b7008c53a40598046283a01dc023148d00c60118a24803f008c51f40118046265a007c02301ba003c0088c99019e317a008c023006e007c60a86cb001e00c4001801100762f72018c023006e007c60a86cb001e000c0088bdd067e0d7405b87e7006100ee07d81011b3d007e01180dd001e29745d8881318bd00460118037014a1b2406e800f14ba007c62f400f8046004460a80dd001e10e401d40118046000c0088c9900b230e406e800f17ba1c0c32e80790bfe498c28e806310a9016601186cb001e2f7406e8c6d00f6003456e821908d5004601180dd001e2f740f08c150872361a007c00f00221b2402d816b00b1016e0118add01ba003c987826f176100460118011001e000c0468c391932123498780dd0cba016c60a83172521016e01180dd0cba003c64c930f0f961dfc0088003011a30e4246804f94b63fda008c023001e029464c8007261e037432e869900b201940088bb118723eac1788fb5022e013a007c02301ba00dc0038c7b193205dc32e89f900b60c440b48063013230e439c8033083a116c007405b804603745d880371932045c90b8c5e80b3008c00680dd102e0292027c04f10961ec41a48161034e020c86884f1131d013e80e8c7a8077008c3818d8a80631b2c4d1402f95260292015d14d047204ec8f0402981a60292013c505014900763818a751736283c58e82d9107d006e2ef85db0019003e24688f51ab2056c6b7400d801a30cc0078c93169a3164246801b004e295a00dc00d001e324c85e801b014a1a3c3b48fab0039009e90f8c74801f076c52b8b4d006e029462c811f0d1e13045d5400d801e076c0078037014a1b240068a5700562f5c0138050801f003c078801b14ae2d3462c811f01c2327a007c00d169a303c052868f001e00a4003810b175500a60528c93169a295c62c811f18ea03c4459899c801f02945a68bd7001e295c0c58c58801f2f5c052800d169a303c0078029040e3fd43ab875f1f561f0462c80f1011d0036007800d005e000400a402f8d9600340528c9f0d1a2d3485e8f830ed23e8c7d58c5909464ca45dc808517561b9c52b400d8d962f5c0068c93014207840528a57005700ac5a6400d969a2f5c1798691001a006c52b80cb18b100365a68bd70d9602940068a570057316400fc003024900765dc9308801b2f5c34890bd169a1b2c03d8c330a7e000c03c85ff001a498a00dc00f00362f5c0ec8c0f0d22028401b8b4d217a03c42358207005223d4619401b83b2303c85e8c9f0d1a421464f868d13ce0d0c01b8007175605dc5a685a10672194482f90df02e214e406b8095086e0c42008c65d0ed1003e5a68ad91756016464f400d81e229ca005c4eb001a27640058cf10d9a064457a82e507f6179c00883a7001e3da401b80a5028e006c478805e803728d457a89d905ca33c42e580a50d1e23c41e180f28023002c1f08cf0801733c400d81db0bce003401b89d90ce21b340c8852f0056007406f83d715f20044017813d025a079406b836305ca2bd451a800f014a1a3c28681a5057a2c9409a84b3061e002a00dc00d19e21b340c88011006e100c2f3801b0bfe3954957401b814a100c24489d919e2172c347801b0c3e207c3ac801f04220f6c954801916d1007e30f881f0fee007c5a480db15d9007e347865904263d144f68b0c8037006c5318a99152e220c53b401b8c2e207c41087f90036297c00f8a8280371a3c00c8a6f095629c200cc65d139d00460ab8f68801f00344138222801b003495780371caa003a006c4eb001e11ec00686cd0aaa155c550897722da0394306400f802213ac0068cf1104e00c400c800f255d006636681d4802313ac0088403001a016c2758cf10b1a089c01b867101b1004600680370ce2013c06c8827044d003600680f5001a068427589d905d500363388981001a0a7407b81e5002213ac3824011806e14dc0d9400d89ce003435186a7053e145c28a89810aae2be407480110a6a19fc957401181ae239c1d2400d89d6076c4c080370ce225dc29b85351192030c0ba8cf11ed2276436686770a7e03ec15b85e703220064352801b02ae386407683e102a2051c286867911e2003427180110f921e5467185d306ad00366ca867911e206a40d2850d09c600343e4879519c6246a006c2850412338c090811b072200343cb401b8d9a06447b4801b0d9a064424b815708a5006e01b86710d9a039c051801d0a5e39542014019a0c2028c00d8019003a00ec18184af009103ee1a087e681ef1a8c2f9405f8d1e017c6678aba81e72c140798bf503562c1407983d517e903ce47c80f280e73fd43b5820700e503ce0118bfa81c700dc05240e18d1a087a000c0010485037e000839c81b300040fc40d3800223ba05fc00117f1022600080888177000457740b7800218ca056c00110e9027e00087a6813b0004433408d80020c4a042c001099901fe000906880f70004042406f800224aa030c0011f1101260008652807b03ac5078aff09922cda01dc01b003a15da01ac511014900a6046837c804f000406f401f842a0e5200bc2e515be0c747194001802e055c00040178002005c0698d5e802f005c69c801f0c2a355a00fc0010cc2) (ReplayFast.packedGroup 6 0x3fc35180610142053423540058d32147400186c1069638d428b80b10d1e1a8c03086a7000a020428f811501f205ec075408181621a3c35180610d4e0474091817b01e5001634786930ec21da47f580810a3e045400280d101a609d47b04081823a03cc02f82db046101f601785f4805700ac0a7802f00fa033c03380b705ba0b9402d831d1a7608c41a586c9065624d40e7402b805e020c2cc807d045e00ac066407d83c2019e017800680c300bc1a18089000d014e42587d902f100be0078001005e0126006868d07a9010e207865d0d1a3e0c42587691f461f6440485ef1e9e18dc31c825509360c140b08207067240644b1402f8bf200bc03080b10006010c948402f863a01241a185f90002003c0178b17053e09546138129029d00be02483430bf200bc03e82a6805f17e401780430092019c1a180530132025406b816f06ca24541de80ae80fb0d0c2fc8049005e010c033896304ca01940be80530112000400782cf229601f4048834b066e02040b986470d09024632e868d02b608c4207846d022902062fc86c5134e396203ec26500920d0c017804300a6193c180868480cf0d0c04480c320be0d8c14f80670582192c3624049805e0d0c2fc808900ca003c000804901aa01f2024c343005e17e40448001001e019402480c500fb05f4103868d063a4bdc08780df0146123420782dd1e4a452c7834049843a00bc2fc8065001e000403e814f046e0c740248091021d01f633a82eb063a3f5c0aa85e30649014e2fc807d017a03244de928d05d5010e1a185f900860e9c28e808900021974007806500a6044c0a0838880a71a342079123109e015a021c00f008617e400088b5009301240a740438bf2003c02180338c0222d40a7402f8002003c0328343020202c437f802f020605c435986af0d561d1c19c833704aa098c32882ef0c9e035c0ba8095081a4a1489681a7240e044408b814f040e0c242b28964805f02c4080834302ee00bc05280810c9a0e8401940498c021a343c1810c80870194000868d0086053c2ea8019002a03ea021c0430ada019409b80010cba17e42e590250182049c5ea891702e60122021c67500ca00043468019008603ea024c3430d1a0cdc02986750091014e1a580650c92014c07d82dd02b500ce2fc8033147222942ca4177820202c40bb408b8106022c087418583c238d400d415f82be0c1a0c1c031141202320b4cced001d04e62ea814e80db038410880d8807b01b400d889b00b5006e00080e7027200dc00080e70d2200f4414882f22ce1efc3fc86e30fd203fc07180eb000602ac93185ff01ca08cc06e81690036038c2fc80be82d31b6c0a740ab81c603ac28e8168807b00dc07f800101ce01640b3803d01c20374099840f26821f5c40788950156053a01ec00101ce1a443b48fab007900de00080e70d2201643b48fab03061b2c04e803501c2000c0b391390a3a1b04072834b006d060e00080e70273459c09c417f89de146a0bec4ef0845029628380a482ef142405241758a1602920b8c53b0149040e29c80a4820305dc05240b18a26029204fc50f0149019e1a0819a80a7040c26740378d2241ea000c06d006e014c00080e901c24b848cd4053814a38d41a08037013e03ac08e804d008900de07f803701d6014c85e806d009a23d201bc053001a03fc0078037014a02c40a780670c0236e407040b181fe003c01b80a5081e014c00684b7001e014c07f8037014a42f4932811d0a3a414a029c0ff001e014c0a780b10bfe05c40758037020249940528fab023a14748e5417180a6053c05885ff0a7e17e40be8675001204e63bf8170816302c4404810180da05d2058c053029e17e407f806d001e0d040bf80eb006e01fc080832b014a108c07481391c6a103c7a7831d1f7a0954783834b202602c20bfc01501fe123429f8053029e17e409c861d103e05f63de80be82e3466407440bf823a0384026817080a703fc00786010aca17e41a080e500a62b9403580e9014a02fc07541799e7a04720b8c7371eb901a60738691001e01a42ff8601029e19d40b886cb0d7e03941a582f71efe3fac0bace350ed105c6073869101d238d444d406984e6052c00780e70d2238d407082d9077e01a400680ff0bee3d245278629040e172c6e0814e82db123407f4169809a22aa077c0ef004603aa09ec65d0f961dfc8cc813c82cb13040874163961a302c5da84431821057e17982f101190576250811c813f17ec04f415b9ec203ea0accfbd0269054e09091cb01ed008e0119220803b008c00e400d8046003201ec0230079005e01180168097008c02540ef804603ba023c023008d05460118c90829f008c18d414d804633ba0a5c023173505260118a1c828f008c5c1414580462b420a1c023172105060118a8a827f008c381413d804625ea09dc0230b0504e6011835a826f008c4ba4133804623aa098c023111104be01189d6825b008c621412580462e4a091c023178d04860118c6e823b008c59b411b80462eda08ac0231811044e0118c1c821f008c5bc410980462aa207fc023163903f60118c2481f7008c5f240f7804630b207ac023146d03c60118a5081db008c50340e980462c42073c02315fd03960118af081c3008c59540df80462db206dc023170d03660118ab681a7008c56940cf80462a7205bc0231161)) (q (ReplayFast.packedGroup 6 0x1b2c0374001800a000471a8019063e006c00e4005800e14fc000869100220064010848d1c6a1f2c3f482fb004e006400f800700021a4429f801100420bcc71a88290ece000c00286cb0d82036c1a5866f016a263a013c019000e0004348853f0022008471a88f4803f001c00086910a7e004400c8021091a0bcc71a87cb0fd220a43df8003000a1b2c26a84a101722c3c00680610d7a1b042ff834b001e007c8a780ec8043044c016808b004100660ec80048023001400c8e35000e1b2c0008691025a047407e848d10523e8c0078947101e1ebc17986911fea032c103803b002200a42fc819f0019007e003848d0bf2001400086911c6a30c440f834500061b2c18f91790c3a172c16790250be22dcc14f4019800204745c2805e80272e140764005800a00043488e350d261e1c07d8001182e043a008c433081e0e9c1d7889501220032002c001000a1a440038e350ed220a43df8fa3002604d47fa820701e602e426a8f5d001a0e9c008401380021a4471a82bc800b000434880070a7e03fc07480e1000a057400f4005800a000434880071c6a014a002c0ff081a0014207800e800b000434880070a7e38d4009800501d203fc42587ef0156007c24f80268023164c0078071029d001e00c81e7003200440158001001e03dc017814f02421b2c300856500ae17e400382f30cba1a44250866b03de20143ab880d021a00a434380f0805f0044015801906be19d409781050bf20004003800f063e015c05181210942269c2f188b5040e3edc7e783a71fea0f6425d875701e23eac05889a91432054a015c00100220064003800f010e003200cc0110032003c015800d217a000401780e3081e1a443b480c71f5617fc04f402f8002021c07f402b8d9200040b5802b01fe022c8af402b8d9205ac000800f0056053c71a801b0bf22dcc4d3402b81c6103c00086910c0222544078947105e016431285728033000400880eb08d6081c00c85cb005600342fc8dc1028d00ae075883300010066075800108d61a4408a8011001e0f541038691001a17e400c89a701490046000831f0056011c000802f0022457c0ed8148802300bc07186c9001e000412b894718622a54407877f069600447a7901701f500be07480e3001e03fc2078001063e052c02d86c90d2238d48ff913106960042015c00f0002079c0758c2b01a500462ff860100d21afa003c18501d500060008011002e001c07f810904de043a00bc68d001d00561378030800f005401780170056019c1a1800f01c600cc71a806701c6047425280e9001e1a347ad80e50a3a001a019c68d0cba3574108884b1f460c147a487d90c760bbc4ad4017805e0b9418e8d3b1a6e1a4c3b0878700a200cc00b804b00724aa4044403984220dc406740338f3a029c30180a90186164c11d8b12805f005401c4011800204fc04780e704de0232000c00f0d1a000405080e70cba004408d802f01f2212c41787c10dc60f540c0800d0baa17e40a78085116a048c0a189ea805f039c32e868d01c6103c3b48809112a053c36480e707aa00342fc89a702d6081c0318b65010900460f3800f0002028400880f9091a0d143658123005e02140068145153500be09180f90dfe02c40a192348023039c3468085009e050c10f4001802a003c008868d005e038c07780010cba1a4c3b0884b0f8204f40008033220e384409240339c22036a008c001005e003c34680110066103c03f4033805e000432e868d105e203c0bf83410086003437f807f006617fc35885ef1e9e18dc12a92c9084900ce346802f01de000432e80490a3a20bc407800306821b141a5836302b2099c0b080331e9e043412a814f0676178c05d40338d1a000432e884b0f6200cc1d384330a820e22019c5f900650296300814e80931a344c780ee808715e40244011805e000432e800f0d1a00442fc800d00fe103c021407f81160592021c4b70d92000c35e813b0b5900461a0800f00fe004420780010cba0d04346884b0fb2027c2ff8042813f1b2400186bd02764d32008c011021d026601a809c812b04ac2dc40918b26053a008c5150021022e089811f01e90226045803081031b2c35e860906c101a633a814e807b016c18f8068803f038471a884b0fde10a400180ab0122013496e800d003e016c898854f13d9007e21480911c6a20a43df85f9017e04e49014007801e103c0998e350ed21a4c4048787112a053c00f802f0c16001a00fcc1701cd004671a80050022004e01e80e88023027c008808100190046178809f0d1e00140088013019603d2009c011075e027c3478e35105e1fec3d7800f081e328c219860f018d0046178809f0d1e38d400286a70d46007c09a801102261da408390f9105e3ed44048151040e086c3d78119001e0dac2b1840f1d061d1412a83ab00260a92040c68f25ee081c71a876910121a8c00780810226103c44a808881030bc4251890701110186078851d142e150a027c063023e0212002c51701621a3c71a86930f0e1a640018081000a04d40278056800b02c434780611c6a1da47d5800502d1020628b80b10d1e38d43b48fab000a01840b48080812305b40754081891a015a030c0b10d1e38d434987610d46018428c86a70d3203fc05080fb08d6081c001808102f60d2c35f85ff2346006400685d50113269c0a740818a32) (q (ReplayFast.packedGroup 5 0x2c02c800f002e172c0218d251daa013402b800100a20e9c4d540198032004a005c5990026005c2ea82cf0012003c075801f00c2011c884820700161432030c00901d6003401940478fea1ff440087ef095617fc309856b008d01762e5805f05b633fc00c82228017055c0054017802e002a025c2dd00b500fe318803e80030004025405180ba002a01ec0511cb1002e01e800a800b00140b140018342000202fc3c30001016e049800080b3001410640578166000201fc03f0001014e0c8800080a3001458b404f94ce0002026c0052025012e00291dc80933dc40004047a55e0002022c9e90001010e00288be807b13b4000403b8d8e000201cc005181900de0028a2c806b00145b54033800a04d2018c00517c100be0028bde805b0014515402b800a3012014c0051619009e0028b0a8047001460540218bca000200fc00515c100760028b688037001417240198bce000200bc681000100560028a968027207400040118dbe2bb2007caf50001003600284d501e5002e7b480008013002c00040078aca180403540059df60006009800700b638d40088001000600f407380090bfe04740f380eb009a011401a80050bee003c006910d0135004e00380110002027471a8519006d001e008865d000e0054009808f002e3e8c0008f830131005e00380130032013c0af40138022004c00d800100061b2c1ae80992522486c04a4013802e005400d865d01a643dc0094015802e005413780da802b003c346801900ee047c00a401b83ce0042003c65d0d220bcc00386930ec20c1c00c801103ce008a003c0190d22197400d851d0022000400380990a7e04ec3bd8a170821004e00c80d902a2441c02f40078032004c00c865d0d221a4c3b082f3063e001c065806c8037004400c86910cba1f2c3b287691fd6000c00d86930ec20bcc18f800700da032c00a80ec80371b2c360834b210e095427b8001063e026404b8167030604c41058081029d0066008800118da0034007808700220004636807d0d9601ec047800f001a051458040119c6a003c00882172335004600880e900f204d4007868d003218e40654019801e38d43468829026a03cc074800f0d1a128434d80de802301f4008800100321a4432e87690d263fac3b0801b003a01cc067401d80322e14008401b8022197400c8691105e1d443e5877f001e006c60b808304ae084479d401b80020194006869107aa004200cc0110236023400c808f027e09ba00cc001027e042a008c01100fa039a008c0e901ca0d3471a86910ed23fac79f82550022000451786ce802303a40728e350d220d34898805a800f3fd4027830a800b) (ReplayFast.packedGroup 4 0xb000e0004001800f0025000e00c804100061a3464d4003803200145d38009191e000400982dd2466294c2e58003146a003402f8c2f009e2b52007c017042a00fc1ea400d8076064a002c03b0026172c0078007004200340568004801b004c00680330042001c0008075006d003e00680130b9600cc003800100420654018400d800e002c0114007801200ec00c800d001e004400a801d00f600bc01580070071005600c800d001e000400a8033005a047c5938038802b003400c801d001f006400680010b32197400985cb001e005416e801f1751005611780130b96166416e8025004e0d2c01e8044802300040088c470002004c00d82d90422172c32e805d003e00d2008c00d0022006454140118b32003c00d8013001a004400c8014802308bc2e582dd004d003602a8001801a000400c800b1691000600980190b96005c00685990022000416e8a350052003c692805a80530034000803b008600a400c81b515d9010e26980528053134c0248b48804f344468a805a803f1a343008822801b004c2e5865900020374346804a8017008400940018026007c2e58019004e008401480590ac2002c3368001079616ac3fc882111761862000c033001203ac0068019004e004c01980210052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30505 : (runProg 6 (evenMask 217) (s30505,get4 s30505 0) p30505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h56 h64 h76 h80 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),Z4929,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1864 100),(R Z5628 u117 117),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u56 Z2826 56),Z6894,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4107 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1099 u54 54),(R Z5215 u91 91),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2019 71),Z5821,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3117,Z7308,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4332 u91 91) u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1280 121),(R Z5341 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,(R Z6362 u28 28),Z2334,Z2334⟩,⟨Z3385,(R Z7650 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z649,(R Z4560 u106 106),Z649,Z649⟩,⟨(R u80 Z1649 80),(R (R Z5467 u91 91) u106 106),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2582 u54 54),Z6722,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4961 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R Z5720 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6949 u28 28),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z294,(R Z4220 u107 107),Z294,Z294⟩,⟨Z1125,Z5260,Z1125,Z1125⟩,⟨(R u57 Z2086 57),(R Z5864 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),Z7494,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z460,(R Z4363 u91 91),Z460,Z460⟩,⟨Z1461,(R (R Z5374 u90 90) u106 106),Z1461,Z1461⟩,⟨Z2403,Z6426,Z2403,Z2403⟩,⟨Z3443,(R Z7752 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z689 80),(R Z4596 u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1703 65),(R Z5489 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,Z6795,Z2629,Z2629⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z973 20),(R Z5022 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1954,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1954,Z1954⟩,⟨(R u121 Z2951 121),Z7016,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4270 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z5283 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2195,Z6006,Z2195,Z2195⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7531,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u76 Z574 76),Z4414,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1535 126),(R Z5397 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2459,Z6502,Z2459,Z2459⟩,Z3517⟩,⟨⟨(R u71 Z745 71),Z4644,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1750 100),(R (R Z5547 u106 106) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2661,Z6816,Z2661,Z2661⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4060 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z5194 u90 90),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z5789 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7202,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4299 u90 90) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R (R Z5314 u90 90) u91 91),Z1222,Z1222⟩,⟨(R (R Z2266 u12 12) u36 36),Z6162,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3333,(R Z7591 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z599,Z4464,Z599,Z599⟩,⟨(R u127 Z1589 127),(R Z5432 u91 91),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2509 57),(R Z6566 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3570⟩,⟨⟨(R u80 Z800 80),(R Z4680 u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u100 Z1847 100),Z5603,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2694,(R Z6847 u28 28),Z2694,Z2694⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z866 20),(R (R Z4937 u90 90) u91 91),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u100 Z1869 100),Z5636,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u127 Z2868 127),Z6898,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z265,Z4116,Z265,Z265⟩,⟨Z1103,Z5228,Z1103,Z1103⟩,⟨Z2030,(R Z5828 u117 117),Z2030,Z2030⟩,⟨Z3121,Z7323,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z421 65),(R Z4338 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),(R Z5345 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2345 u125 125),Z6386,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3412,(R Z7694 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z657,(R Z4564 u106 106),Z657,Z657⟩,⟨Z1659,(R (R Z5473 u91 91) u107 107),Z1659,Z1659⟩,⟨Z2596,Z6737,Z2596,Z2596⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),Z4977,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,Z5730,Z1924,Z1924⟩,⟨(R u57 Z2938 57),Z6962,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z298,Z4235,Z298,Z298⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,⟨(R u57 Z2102 57),Z5962,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7499,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4379,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1472 u30 30),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2422 u63 63),Z6446,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3451,(R Z7760 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z705,(R (R Z4608 u107 107) u117 117),Z705,Z705⟩,⟨Z1717,(R (R Z5495 u91 91) u117 117),Z1717,Z1717⟩,⟨Z2635,Z6802,Z2635,Z2635⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z980 20),(R Z5032 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1960,(R (R Z5764 u106 106) u117 117),Z1960,Z1960⟩,⟨(R u121 Z2956 121),Z7082,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4278 u90 90) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R Z5288 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2200,Z6018,Z2200,Z2200⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7567,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4430 u106 106),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u126 Z1546 126),(R Z5403 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6515,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3524⟩,⟨⟨(R u71 Z751 71),Z4655,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1763 u106 106),(R Z5562 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,Z6822,Z2665,Z2665⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4070,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R (R Z5199 u90 90) u107 107),Z1070,Z1070⟩,⟨(R u7 Z1990 7),(R Z5796 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),(R Z7217 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4307 u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1232 u120 120),(R (R Z5319 u90 90) u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6195 u28 28),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3341,(R Z7595 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z620,Z4531,Z620,Z620⟩,⟨Z1606,(R Z5437 u91 91),Z1606,Z1606⟩,⟨(R u57 Z2524 57),Z6634,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3579⟩,⟨⟨(R u80 Z804 80),(R Z4695 u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u100 Z1851 100),(R Z5610 u106 106),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6867,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z875 20),(R Z4952 u91 91),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1888,(R Z5643 u117 117),Z1888,Z1888⟩,⟨(R u56 Z2885 56),Z6918,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z270,(R Z4196 u91 91),Z270,Z270⟩,⟨Z1112,(R Z5237 u106 106),Z1112,Z1112⟩,⟨(R Z2052 u36 36),(R Z5839 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7337,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4343 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1362 u28 28),(R Z5350 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2382 126),Z6405,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3420,Z7718,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4571 u106 106),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2608,(R Z6754 u28 28),Z2608,Z2608⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z4989,Z943,Z943⟩,⟨Z1937,(R Z5739 u117 117),Z1937,Z1937⟩,⟨(R u57 Z2942 57),Z6976,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4248,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5271 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z5977,Z2145,Z2145⟩,⟨(R u127 Z3246 127),Z7513,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z509,Z4391,Z509,Z509⟩,⟨Z1487,(R (R Z5384 u90 90) u107 107),Z1487,Z1487⟩,⟨Z2429,Z6466,Z2429,Z2429⟩,⟨Z3456,Z7829,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),Z4624,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1732,(R (R Z5504 u91 91) u117 117),Z1732,Z1732⟩,⟨Z2645,Z6807,Z2645,Z2645⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z989 20),Z5040,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1969,(R (R Z5770 u106 106) u117 117),Z1969,Z1969⟩,⟨(R u121 Z2963 121),(R Z7097 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4283 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1183 20),(R Z5294 u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2213,Z6038,Z2213,Z2213⟩,⟨(R u126 Z3306 126),Z7581,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4442,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1565,(R Z5410 u90 90),Z1565,Z1565⟩,⟨(R u80 Z2487 80),Z6530,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3531⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4665,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R Z1789 u36 36),(R Z5568 u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u20 Z2670 20),Z6833,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3733⟩⟩,⟨⟨⟨Z194,(R Z4083 u106 106),Z194,Z194⟩,⟨(R Z1075 u117 117),(R Z5203 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1996 7),(R Z5802 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7239,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4318 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R (R Z5325 u90 90) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z6247,Z2310,Z2310⟩,⟨Z3355,Z7618,Z3355,Z3355⟩⟩,⟨⟨Z629,Z4546,Z629,Z629⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5455 u91 91) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6682,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3594⟩,⟨⟨(R u1 Z817 1),Z4703,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1855 100),(R Z5615 u106 106),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2741 u54 54),Z6885,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R (R Z4957 u91 91) u107 107),Z882,Z882⟩,⟨Z1899,(R Z5710 u106 106),Z1899,Z1899⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z6922 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨Z290,Z4211,Z290,Z290⟩,⟨Z1118,Z5242,Z1118,Z1118⟩,⟨(R u100 Z2069 100),(R Z5848 u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z3202 126),(R Z7359 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z446,(R Z4352 u91 91),Z446,Z446⟩,⟨(R Z1366 u28 28),(R Z5368 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2394 126),(R Z6410 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3427,(R Z7738 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z683,(R Z4582 u106 106),Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5483 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6766,Z2613,Z2613⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5012 u106 106) u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5748 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z6994 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4260 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5278 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2160,(R Z5991 u28 28),Z2160,Z2160⟩,⟨(R u127 Z3256 127),Z7519,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z518 u12 12),Z4403,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1497 u125 125),(R Z5391 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2441 127),(R Z6494 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3501⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4635 u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1738 u36 36),(R Z5538 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2651,Z6812,Z2651,Z2651⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3966,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,(R Z5047 u117 117),Z1038,Z1038⟩,⟨Z1974,(R Z5777 u106 106),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7158,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,(R Z4295 u90 90),Z334,Z334⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5301,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2248,Z6098,Z2248,Z2248⟩,⟨Z3323,Z7587,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4454 u117 117),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1581,(R Z5423 u91 91),Z1581,Z1581⟩,⟨(R u80 Z2498 80),(R Z6551 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3564⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4674,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u100 Z1797 100),(R Z5577 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u56 Z2677 56),(R Z6841 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4092,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z5211 u91 91),Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R Z5809 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3092 u64 64),(R Z7254 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4327 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1250 57),(R Z5334 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2319 u46 46),Z6281,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3375,Z7634,Z3375,Z3375⟩⟩,⟨⟨Z641,(R (R Z4555 u106 106) u107 107),Z641,Z641⟩,⟨(R u80 Z1640 80),(R Z5462 u91 91),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2560,Z6702,Z2560,Z2560⟩,Z3611⟩,⟨⟨(R u65 Z845 65),(R Z4716 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1859 100),(R (R Z5621 u107 107) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2816 126),Z6890,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4931,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1866 100),Z5630,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u56 Z2829 56),Z6895,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z247,(R Z4108 u117 117),Z247,Z247⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5216 u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z5823,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3118,Z7309,Z3118,Z3118⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4334 u91 91) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5342 u90 90) u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2336,Z6370,Z2336,Z2336⟩,⟨Z3386,Z7672,Z3386,Z3386⟩⟩,⟨⟨Z650,(R Z4561 u106 106),Z650,Z650⟩,⟨Z1650,(R (R Z5468 u91 91) u106 106),Z1650,Z1650⟩,⟨(R Z2585 u54 54),Z6727,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4962 u91 91) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R (R Z5721 u107 107) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2935 57),Z6950,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z295,Z4223,Z295,Z295⟩,⟨Z1126,Z5261,Z1126,Z1126⟩,⟨(R u57 Z2089 57),(R Z5915 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z7495,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4364 u91 91),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1469 u30 30),(R (R Z5375 u90 90) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2405,Z6430,Z2405,Z2405⟩,⟨Z3445,(R Z7753 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u80 Z692 80),(R Z4598 u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1704 65),(R (R Z5490 u91 91) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2630,(R Z6796 u28 28),Z2630,Z2630⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z974 20),(R Z5023 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1956,(R (R Z5759 u106 106) u107 107),Z1956,Z1956⟩,⟨(R u121 Z2952 121),Z7023,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4271 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5285,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,Z6010,Z2196,Z2196⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7552,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u76 Z575 76),Z4415,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1536 126),(R Z5398 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6506,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3519⟩,⟨⟨(R u71 Z746 71),Z4650,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1751 100),(R Z5549 u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2662,Z6817,Z2662,Z2662⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4062 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R Z5195 u90 90),Z1051,Z1051⟩,⟨(R u7 Z1984 7),(R Z5791 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z7204,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4300 u90 90) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1229 u84 84),(R (R Z5316 u90 90) u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6183,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3335,(R Z7592 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z602,Z4522,Z602,Z602⟩,⟨(R u127 Z1594 127),(R (R Z5433 u91 91) u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2512 57),Z6610,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3572⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4686,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u100 Z1848 100),(R Z5604 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2695 100),Z6849,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z868 20),(R (R Z4943 u90 90) u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u100 Z1870 100),Z5638,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u127 Z2869 127),Z6899,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z267,(R Z4191 u90 90),Z267,Z267⟩,⟨Z1105,(R Z5231 u117 117),Z1105,Z1105⟩,⟨(R u56 Z2038 56),Z5830,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3123,Z7325,Z3123,Z3123⟩⟩,⟨⟨(R u65 Z422 65),(R Z4339 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5346 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2346 u125 125),Z6390,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3413,(R Z7695 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4566 u106 106),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5474 u91 91) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,Z6750,Z2599,Z2599⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4985,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,(R Z5734 u117 117),Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z6964,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4239 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),(R (R Z5268 u106 106) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z5963,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z3243 127),Z7501,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u76 Z477 76),Z4380,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1475,(R (R Z5380 u90 90) u106 106),Z1475,Z1475⟩,⟨Z2423,Z6450,Z2423,Z2423⟩,⟨Z3452,(R Z7764 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),(R Z4614 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1718,(R Z5497 u91 91),Z1718,Z1718⟩,⟨Z2637,Z6803,Z2637,Z2637⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z982 20),Z5034,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1963,(R Z5766 u106 106),Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z7084,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4279 u90 90) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z5290,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,Z6022,Z2207,Z2207⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7568 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4431 u106 106),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1553,(R (R Z5404 u90 90) u117 117),Z1553,Z1553⟩,⟨Z2482,Z6518,Z2482,Z2482⟩,Z3527⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4658 u117 117),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1765,Z5564,Z1765,Z1765⟩,⟨Z2666,(R Z6829 u28 28),Z2666,Z2666⟩,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4071,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5200 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5797 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z7220,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4308 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5320 u90 90) u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u76 Z2287 76),Z6226,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3351,(R Z7596 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z621,Z4535,Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5439 u91 91) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2525 57),Z6646,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3589⟩,⟨⟨(R u80 Z808 80),(R Z4696 u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u100 Z1852 100),(R Z5611 u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2735,Z6874,Z2735,Z2735⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z877 20),(R Z4953 u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1893,Z5645,Z1893,Z1893⟩,⟨(R u56 Z2888 56),Z6919,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z271,Z4199,Z271,Z271⟩,⟨Z1113,(R Z5238 u107 107),Z1113,Z1113⟩,⟨(R u100 Z2057 100),Z5841,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z7344,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4344 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R (R Z5363 u90 90) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2384 126),Z6406,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3422,Z7723,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4575 u106 106) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1674 1),(R (R Z5479 u91 91) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2610,Z6755,Z2610,Z2610⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z956,Z5007,Z956,Z956⟩,⟨(R (R Z1945 u46 46) u54 54),Z5741,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2943 57),(R Z6982 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4254 u90 90) u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R Z5272 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z5978,Z2151,Z2151⟩,⟨(R u127 Z3247 127),Z7515,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z512,Z4399,Z512,Z512⟩,⟨Z1490,(R (R Z5385 u90 90) u107 107),Z1490,Z1490⟩,⟨(R u127 Z2430 127),Z6482,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3458,Z7834,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),Z4627,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u36 36),Z5514,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2646,(R Z6808 u28 28),Z2646,Z2646⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5042,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1971,(R Z5772 u106 106),Z1971,Z1971⟩,⟨(R (R u121 Z2964 121) u125 125),Z7100,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4286 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5296,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2242,Z6039,Z2242,Z2242⟩,⟨Z3317,Z7582,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4446,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1574,(R (R Z5413 u90 90) u117 117),Z1574,Z1574⟩,⟨Z2488,(R Z6538 u28 28),Z2488,Z2488⟩,Z3533⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4666,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R Z1790 u36 36),Z5570,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u56 Z2671 56),Z6835,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4084 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R Z5204 u90 90) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z7242,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4319 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),(R Z5329 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,(R Z6255 u28 28),Z2313,Z2313⟩,⟨Z3359,Z7623,Z3359,Z3359⟩⟩,⟨⟨Z631,Z4547,Z631,Z631⟩,⟨(R u80 Z1635 80),(R Z5457 u91 91),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2547 121),Z6686,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3595⟩,⟨⟨(R u1 Z823 1),Z4704,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1856 100),(R Z5618 u107 107),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2743 u54 54),Z6887,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,(R Z4958 u91 91),Z884,Z884⟩,⟨Z1902,(R (R Z5713 u106 106) u117 117),Z1902,Z1902⟩,⟨(R u56 (R Z2901 u54 54) 56),Z6925,(R u56 (R Z2901 u54 54) 56),(R u56 (R Z2901 u54 54) 56)⟩⟩,⟨⟨Z291,(R Z4213 u106 106),Z291,Z291⟩,⟨Z1121,(R Z5243 u117 117),Z1121,Z1121⟩,⟨(R u100 Z2074 100),(R Z5853 u117 117),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3203 126),Z7490,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z450,(R (R Z4354 u91 91) u117 117),Z450,Z450⟩,⟨(R u76 Z1439 76),(R (R Z5369 u90 90) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2396 u106 106),(R Z6411 u28 28),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3428,(R Z7739 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z684,(R Z4583 u106 106),Z684,Z684⟩,⟨(R u65 Z1698 65),(R (R Z5484 u91 91) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z6770,Z2619,Z2619⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5014 u106 106),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1951,(R (R Z5754 u106 106) u107 107),Z1951,Z1951⟩,⟨(R u57 Z2947 57),(R Z6997 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4262 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5279 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2161 u46 46),Z5998,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u127 Z3257 127),Z7520,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z519,Z4404,Z519,Z519⟩,⟨(R Z1498 u125 125),(R Z5392 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2443 127),(R Z6495 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3503⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4636 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u100 Z1739 100),Z5540,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2656,Z6813,Z2656,Z2656⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,Z5049,Z1041,Z1041⟩,⟨Z1975,(R (R Z5779 u106 106) u117 117),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7174,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4296 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1197 56),(R Z5303 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2254,Z6118,Z2254,Z2254⟩,⟨Z3326,(R Z7588 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4455 u117 117),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1582,(R Z5424 u91 91),Z1582,Z1582⟩,⟨(R u80 Z2500 80),(R Z6554 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3566⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4675,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1817 u107 107),Z5579,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6843 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4096,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R (R Z5212 u91 91) u106 106),Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R (R Z5812 u107 107) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7255 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z387,(R Z4328 u91 91),Z387,Z387⟩,⟨(R u57 Z1253 57),(R Z5335 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2320 u46 46),Z6350,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3380,(R Z7646 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z644,(R (R Z4556 u106 106) u107 107),Z644,Z644⟩,⟨(R u80 Z1642 80),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2570,Z6710,Z2570,Z2570⟩,Z3613⟩,⟨⟨(R u65 Z847 65),(R Z4921 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1860 100),(R Z5623 u107 107),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u126 Z2818 126),(R Z6891 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4933 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1867 100),Z5632,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u56 Z2832 56),Z6896,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z261,Z4114,Z261,Z261⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5218 u91 91) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5824 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3119,Z7320,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4335 u91 91) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5343 u90 90) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2342 u125 125),Z6374,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,(R Z7688 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z651,(R Z4562 u106 106),Z651,Z651⟩,⟨(R u80 Z1652 80),(R (R (R Z5469 u91 91) u106 106) u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2586 u54 54),Z6734,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R Z4964 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1922 u117 117),(R Z5723 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2936 57),Z6959,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z296,Z4227,Z296,Z296⟩,⟨Z1127,Z5263,Z1127,Z1127⟩,⟨(R u57 Z2095 57),Z5954,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3208 126),Z7497,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4370,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1470 u30 30),(R (R Z5376 u90 90) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2406,Z6435,Z2406,Z2406⟩,⟨Z3446,(R Z7754 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u80 Z693 80),(R Z4602 u107 107),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1706,(R Z5492 u91 91),Z1706,Z1706⟩,⟨Z2632,Z6799,Z2632,Z2632⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z976 20),(R Z5024 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1957,(R Z5761 u106 106),Z1957,Z1957⟩,⟨(R u121 Z2953 121),Z7026,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4274 u90 90) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5286,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2197,Z6014,Z2197,Z2197⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7557,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4416,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u126 Z1541 126),(R (R Z5399 u90 90) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6510,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3521⟩,⟨⟨(R u71 Z748 71),Z4651,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1754 100),(R Z5552 u107 107),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2663,Z6818,Z2663,Z2663⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4064 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R Z5197 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1986 7),(R (R Z5792 u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),Z7207,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4305 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5317 u90 90) u91 91) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6190,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3337,(R Z7593 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z605,Z4524,Z605,Z605⟩,⟨(R u127 Z1595 127),(R (R Z5434 u91 91) u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2518 57),Z6622,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3574⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4687,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u100 Z1849 100),Z5606,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u100 Z2700 100),Z6850,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,(R Z4946 u90 90),Z869,Z869⟩,⟨Z1871,(R Z5639 u117 117),Z1871,Z1871⟩,⟨(R (R Z2874 u117 117) u120 120),Z6900,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z268,(R Z4192 u90 90),Z268,Z268⟩,⟨Z1106,Z5233,Z1106,Z1106⟩,⟨(R u56 Z2044 56),(R Z5833 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7326,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4340 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R Z5347 u90 90),Z1355,Z1355⟩,⟨(R Z2347 u125 125),Z6394,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3415,Z7699,Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4567 u106 106),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R (R Z5475 u91 91) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2602,Z6751,Z2602,Z2602⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z922 20),Z4986,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1928,Z5736,Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z6965,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4246,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1137 7),(R Z5269 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z5966,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3244 127),(R Z7502 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4382 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1484,(R (R Z5382 u90 90) u107 107),Z1484,Z1484⟩,⟨(R Z2426 u63 63),(R Z6455 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3454,(R Z7766 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),(R Z4615 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,(R (R Z5499 u91 91) u117 117),Z1720,Z1720⟩,⟨Z2638,Z6804,Z2638,Z2638⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z983 20),Z5037,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1966,(R Z5768 u106 106),Z1966,Z1966⟩,⟨(R u121 Z2961 121),Z7095,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4281 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z5292,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,Z6026,Z2210,Z2210⟩,⟨(R u126 Z3302 126),(R Z7578 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4434 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1554,(R Z5406 u90 90),Z1554,Z1554⟩,⟨(R u80 Z2484 80),Z6522,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3528⟩,⟨⟨(R u80 Z787 80),(R Z4659 u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1787 u36 36),Z5566,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2667 56),Z6830,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3729⟩⟩,⟨⟨⟨Z141,Z4080,Z141,Z141⟩,⟨(R Z1073 u117 117),(R Z5201 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z5798 u107 107) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z7228 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4314 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5321 u90 90) u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6245,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3352,Z7608,Z3352,Z3352⟩⟩,⟨⟨Z625,(R Z4539 u117 117),Z625,Z625⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5441 u91 91),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6650,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3591⟩,⟨⟨Z811,Z4701,Z811,Z811⟩,⟨(R u100 Z1853 100),(R Z5612 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2738,Z6879,Z2738,Z2738⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z879 20),(R Z4955 u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1894,(R Z5648 u117 117),Z1894,Z1894⟩,⟨(R u56 Z2897 56),Z6920,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z287,Z4200,Z287,Z287⟩,⟨Z1114,Z5239,Z1114,Z1114⟩,⟨(R u100 Z2061 100),(R Z5843 u117 117),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z3200 126),(R Z7353 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z436,(R Z4346 u91 91),Z436,Z436⟩,⟨(R Z1364 u28 28),(R Z5366 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2388 126),Z6407,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,Z7728,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4576 u106 106) u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1675 1),(R Z5481 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2611,Z6757,Z2611,Z2611⟩,Z3642⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5008 u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5743 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2944 57),Z6983,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4256 u90 90) u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),(R (R Z5273 u106 106) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u46 46),Z5986,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u127 Z3254 127),Z7516,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4400,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1495 u125 125),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 Z2435 127),Z6490,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3498,Z7838,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),Z4630,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u36 36),Z5516,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2647,Z6809,Z2647,Z2647⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3914 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5043 u117 117),Z1023,Z1023⟩,⟨Z1972,(R Z5774 u106 106),Z1972,Z1972⟩,⟨Z2965,Z7101,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z332 71),(R Z4291 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1191 56),Z5298,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2243,Z6050,Z2243,Z2243⟩,⟨Z3319,Z7584,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z587 76),Z4447,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1577 u63 63),(R (R Z5421 u91 91) u106 106),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u80 Z2489 80),(R Z6542 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3534⟩,⟨⟨(R u80 Z794 80),Z4667,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1791,(R Z5573 u117 117),Z1791,Z1791⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6837,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4090,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z5206 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z5805 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7248 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4325 u91 91),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1244 57),(R (R Z5330 u90 90) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2316 u46 46),Z6269,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3372,Z7628,Z3372,Z3372⟩⟩,⟨⟨Z632,Z4548,Z632,Z632⟩,⟨Z1637,(R Z5458 u91 91),Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6694,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3596⟩,⟨⟨(R u65 Z840 65),(R Z4714 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1857 100),(R Z5619 u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2744 u54 54),Z6888,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z4959 u91 91),Z897,Z897⟩,⟨Z1908,(R Z5715 u106 106),Z1908,Z1908⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6926,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z292,(R Z4215 u106 106),Z292,Z292⟩,⟨Z1123,Z5245,Z1123,Z1123⟩,⟨(R Z2080 u120 120),Z5855,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3204 126),(R Z7491 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z458,(R (R Z4356 u91 91) u117 117),Z458,Z458⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5371 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2401,Z6418,Z2401,Z2401⟩,⟨Z3430,(R Z7745 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z686,(R Z4584 u106 106),Z686,Z686⟩,⟨(R u65 Z1700 65),(R Z5486 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z6772,Z2620,Z2620⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u91 91),(R (R Z5017 u106 106) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1952,(R (R Z5755 u106 106) u107 107),Z1952,Z1952⟩,⟨(R u57 Z2948 57),(R Z6998 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4263 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5280 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2191,Z6001,Z2191,Z2191⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7525 u28 28),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4407 u117 117),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1499 u125 125),(R (R Z5393 u90 90) u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2449 u107 107),Z6497,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3505⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4642,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u100 Z1741 100),(R (R Z5542 u106 106) u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2658,Z6814,Z2658,Z2658⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R Z5052 u117 117),Z1044,Z1044⟩,⟨Z1976,(R Z5781 u106 106),Z1976,Z1976⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7176,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4297 u90 90) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5308 u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2263 u36 36),Z6126,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3327,(R Z7589 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z592 76),Z4462,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u127 Z1583 127),(R (R Z5427 u91 91) u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2501,(R Z6555 u28 28),Z2501,Z2501⟩,Z3568⟩,⟨⟨(R u80 Z798 80),Z4676,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 Z1845 100),(R Z5582 u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u20 Z2681 20),(R Z6844 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4102,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5213 u91 91) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2016 71),Z5818,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7289,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4330 u91 91) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R (R Z5336 u90 90) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2323,Z6358,Z2323,Z2323⟩,⟨Z3382,(R Z7647 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z646,(R Z4558 u106 106),Z646,Z646⟩,⟨Z1643,(R (R Z5465 u91 91) u106 106),Z1643,Z1643⟩,⟨Z2576,Z6713,Z2576,Z2576⟩,Z3614⟩,⟨⟨(R u65 Z849 65),(R Z4922 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1861 100),Z5626,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6892,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3789,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z864,Z4935,Z864,Z864⟩,⟨(R u100 Z1868 100),(R Z5634 u117 117),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2851 u63 63),Z6897,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z264,Z4115,Z264,Z264⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5220 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z5826,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3120,(R Z7322 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4336 u91 91) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5344 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2344 u125 125),Z6382,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3390,(R Z7691 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z652,(R Z4563 u106 106),Z652,Z652⟩,⟨Z1654,(R (R Z5471 u91 91) u106 106),Z1654,Z1654⟩,⟨Z2590,Z6735,Z2590,Z2590⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4975 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R Z5728 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2937 57),(R Z6961 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z297,Z4231,Z297,Z297⟩,⟨Z1128,(R Z5264 u117 117),Z1128,Z1128⟩,⟨(R u57 Z2100 57),Z5958,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3209 126),Z7498,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z464 u12 12),Z4378,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1471 u30 30),(R (R Z5377 u90 90) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2408,Z6442,Z2408,Z2408⟩,⟨Z3447,(R Z7757 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z703,(R Z4603 u107 107),Z703,Z703⟩,⟨Z1712,(R Z5494 u91 91),Z1712,Z1712⟩,⟨Z2634,Z6800,Z2634,Z2634⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z977 20),(R Z5027 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1959,(R Z5762 u106 106),Z1959,Z1959⟩,⟨(R u121 Z2955 121),Z7032,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4275 u90 90) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z5287,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,Z6015,Z2198,Z2198⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7562,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4427,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u126 Z1542 126),(R Z5401 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6514,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3522⟩,⟨⟨(R u71 Z749 71),Z4654,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R Z5557 u107 107),Z1757,Z1757⟩,⟨Z2664,Z6820,Z2664,Z2664⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4066,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,(R (R Z5198 u90 90) u106 106),Z1060,Z1060⟩,⟨(R u7 Z1987 7),(R Z5794 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),Z7216,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4306 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5318 u90 90) u91 91) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u100 Z2285 100),(R Z6194 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3339,(R Z7594 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z609,Z4528,Z609,Z609⟩,⟨(R Z1600 u91 91),(R Z5435 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2522 57),Z6626,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3575⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4688,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u100 Z1850 100),(R (R Z5608 u106 106) u107 107),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2706 100),Z6859,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,(R Z4950 u90 90),Z873,Z873⟩,⟨Z1879,Z5641,Z1879,Z1879⟩,⟨(R u56 Z2884 56),(R Z6907 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z269,(R Z4195 u91 91),Z269,Z269⟩,⟨Z1108,Z5236,Z1108,Z1108⟩,⟨(R u56 Z2050 56),Z5838,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4342 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R (R Z5348 u90 90) u117 117),Z1358,Z1358⟩,⟨(R u126 Z2377 126),Z6398,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3417,Z7708,Z3417,Z3417⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4570 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1668 1),(R (R Z5476 u91 91) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2607,Z6753,Z2607,Z2607⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z926 20),(R Z4987 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1931,Z5738,Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R Z6972 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4247,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5270 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5974,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 Z3245 127),(R Z7512 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z493,(R Z4383 u106 106),Z493,Z493⟩,⟨Z1485,(R (R Z5383 u90 90) u107 107),Z1485,Z1485⟩,⟨(R Z2427 u63 63),Z6462,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3455,(R Z7768 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z720 7),(R Z4616 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R Z5501 u91 91),Z1729,Z1729⟩,⟨Z2642,Z6806,Z2642,Z2642⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z986 20),(R Z5038 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1968,(R Z5769 u106 106),Z1968,Z1968⟩,⟨(R u121 Z2962 121),Z7096,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4282 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z5293,Z1182,Z1182⟩,⟨Z2212,Z6030,Z2212,Z2212⟩,⟨(R u126 Z3303 126),Z7579,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4438,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1564,(R (R Z5408 u90 90) u117 117),Z1564,Z1564⟩,⟨Z2485,Z6526,Z2485,Z2485⟩,Z3530⟩,⟨⟨(R u80 Z788 80),(R Z4660 u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1788 u36 36),Z5567,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2668,Z6832,Z2668,Z2668⟩,Z3732⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4082 u106 106),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1074 u117 117),(R Z5202 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5800 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R Z7238 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4316 u91 91),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1235,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1235,Z1235⟩,⟨Z2295,Z6246,Z2295,Z2295⟩,⟨Z3353,Z7614,Z3353,Z3353⟩⟩,⟨⟨Z628,(R Z4540 u117 117),Z628,Z628⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5454 u91 91) u106 106),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6675,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3593⟩,⟨⟨(R u1 Z814 1),Z4702,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1854 100),(R (R Z5613 u106 106) u117 117),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2740 u54 54),Z6884,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z881,(R (R Z4956 u91 91) u106 106),Z881,Z881⟩,⟨Z1897,(R (R Z5708 u106 106) u107 107),Z1897,Z1897⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6921,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z289,Z4203,Z289,Z289⟩,⟨Z1115,Z5241,Z1115,Z1115⟩,⟨(R u100 Z2067 100),Z5845,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3201 126),(R Z7356 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z440,(R Z4350 u91 91),Z440,Z440⟩,⟨(R Z1365 u28 28),(R Z5367 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2390 126),(R Z6409 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R Z7734 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z681 80),(R Z4581 u106 106),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u65 Z1689 65),(R Z5482 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2612,Z6762,Z2612,Z2612⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z5010,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5745,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z6992 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4258 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5275 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u46 46),(R Z5990 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 Z3255 127),Z7518,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4402,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1496 u125 125),(R (R Z5388 u90 90) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 Z2437 127),(R Z6493 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3500,Z7844,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4631,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1736 u36 36),Z5519,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2649,Z6811,Z2649,Z2649⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5045,Z1032,Z1032⟩,⟨Z1973,(R (R Z5775 u106 106) u117 117),Z1973,Z1973⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7118 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4294 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u20 Z1193 20),(R Z5299 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2245,Z6058,Z2245,Z2245⟩,⟨Z3321,Z7586,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4450,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R Z1578 u63 63),(R (R Z5422 u91 91) u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u80 Z2495 80),(R Z6550 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3563⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4668,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u100 Z1792 100),Z5575,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u20 Z2675 20),(R Z6839 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4091,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5209 u91 91),Z1079,Z1079⟩,⟨(R u71 Z2010 71),(R (R Z5807 u107 107) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,(R Z7250 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4326 u91 91),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1248 57),(R Z5333 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2318 u46 46),Z6271,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3373,Z7630,Z3373,Z3373⟩⟩,⟨⟨Z635,(R (R Z4554 u106 106) u107 107),Z635,Z635⟩,⟨(R u80 Z1638 80),(R (R Z5460 u91 91) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2556 u117 117),Z6695,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3606⟩,⟨⟨(R u65 Z843 65),(R Z4715 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1858 100),(R Z5620 u107 107),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u126 Z2815 126),Z6889,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z909,(R Z4960 u91 91),Z909,Z909⟩,⟨Z1919,(R Z5718 u107 107),Z1919,Z1919⟩,⟨(R (R u56 Z2903 56) u64 64),Z6931,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z293,(R Z4216 u106 106),Z293,Z293⟩,⟨Z1124,(R Z5258 u106 106),Z1124,Z1124⟩,⟨Z2083,(R Z5858 u117 117),Z2083,Z2083⟩,⟨(R u126 Z3205 126),Z7493,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z459,(R Z4362 u91 91),Z459,Z459⟩,⟨Z1447,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1447,Z1447⟩,⟨Z2402,Z6422,Z2402,Z2402⟩,⟨Z3441,(R Z7751 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z687,(R Z4594 u107 107),Z687,Z687⟩,⟨(R u65 Z1701 65),(R Z5488 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,Z6793,Z2623,Z2623⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z971 20),(R Z5019 u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1953,(R (R Z5756 u106 106) u107 107),Z1953,Z1953⟩,⟨(R u121 Z2949 121),(R Z7000 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4264 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R (R Z5281 u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,Z6002,Z2194,Z2194⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7529 u28 28),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4408 u117 117),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u126 Z1530 126),(R Z5395 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,Z6498,Z2454,Z2454⟩,Z3512⟩,⟨⟨(R u71 Z742 71),Z4643,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,(R Z5544 u106 106),Z1744,Z1744⟩,⟨Z2660,Z6815,Z2660,Z2660⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4059 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R Z5193 u90 90) u91 91),Z1046,Z1046⟩,⟨Z1977,(R (R Z5784 u106 106) u117 117),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7178 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4298 u90 90) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R (R Z5313 u90 90) u91 91),Z1210,Z1210⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6130 u28 28),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3328,(R Z7590 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z596 76),Z4463,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u127 Z1588 127),(R Z5429 u91 91),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2507,(R Z6562 u28 28),Z2507,Z2507⟩,Z3569⟩,⟨⟨(R u80 Z799 80),(R Z4679 u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1846 100),Z5602,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6846 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4103,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5214 u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z5819 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7307,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4331 u91 91) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5338 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2325,Z6359,Z2325,Z2325⟩,⟨Z3384,(R Z7649 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z647,(R Z4559 u106 106),Z647,Z647⟩,⟨(R u80 Z1646 80),(R (R Z5466 u91 91) u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2581 u54 54),Z6718,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3615⟩,⟨⟨(R u65 Z851 65),Z4926,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1863 100),Z5627,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2825,Z6893,Z2825,Z2825⟩,Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30505 ok30505)
