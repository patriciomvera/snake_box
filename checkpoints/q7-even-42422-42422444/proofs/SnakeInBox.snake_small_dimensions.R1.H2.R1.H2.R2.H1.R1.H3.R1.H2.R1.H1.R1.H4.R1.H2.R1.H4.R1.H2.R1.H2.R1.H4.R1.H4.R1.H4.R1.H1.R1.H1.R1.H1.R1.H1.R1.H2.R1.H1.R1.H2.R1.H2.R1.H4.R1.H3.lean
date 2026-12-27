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
private def s28041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10470121500) (lf 57349) (lf 57349)) (node (lf 14966841503) (lf 112162668970042) (lf 14966841503) (lf 14966841503)) (node (lf 14027382981) (lf 7305658338692754096160) (lf 14027382981) (lf 14027382981)) (lf 7047094321)) (node (node (lf 352267) (lf 136348502523958) (lf 352267) (lf 352267)) (node (lf 7046750245) (lf 1117019159478976598) (lf 7046750245) (lf 7046750245)) (node (lf 16040730831) (lf 1044949475108126800) (lf 16040730831) (lf 16040730831)) (lf 17249018081)) (node (node (lf 10805715081) (lf 1117019160485757030) (lf 10805715081) (lf 10805715081)) (node (lf 105564995961004) (lf 7674593206973476683784) (lf 105564995961004) (lf 105564995961004)) (lf 121510733373595) (lf 3260715)) (node (node (lf 972878685320413320) (lf 119852807667764) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1581121) (lf 882806691430170636) (lf 1581121) (lf 1581121)) (lf 15369789603) (lf 3539291))) (node (node (node (lf 1335429) (lf 123156846174304) (lf 1335429) (lf 1335429)) (node (lf 123708011454623) (lf 13691781184) (lf 123708011454623) (lf 123708011454623)) (node (lf 15638143185) (lf 1044936279626416164) (lf 15638143185) (lf 15638143185)) (lf 1859763)) (node (node (lf 112711552835717) (lf 1008911876090232843) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816082665643) (lf 136354475212896) (lf 102816082665643) (lf 102816082665643)) (lf 123709085556881) (lf 3260681)) (node (node (lf 12013723795) (lf 13691486236) (lf 12013723795) (lf 12013723795)) (node (lf 169328347742228) (lf 7674701293364533772296) (lf 169328347742228) (lf 169328347742228)) (lf 1008927827197264028) (lf 3162431)) (node (node (lf 8043618172539877081226) (lf 119852807929908) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197630113) (lf 7969687075554907602964) (lf 141300197630113) (lf 141300197630113)) (lf 65428391780423) (lf 3482023))) (node (node (node (lf 4630585349) (lf 5637570571) (lf 4630585349) (lf 4630585349)) (node (lf 3422871587) (lf 1671254) (lf 3422871587) (lf 3422871587)) (node (lf 8043708269824413548682) (lf 999900283486847014) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1693419988264484952)) (node (node (lf 647215) (lf 119852807913483) (lf 647215) (lf 647215)) (node (lf 846773498580123788) (lf 134702523793446) (lf 846773498580123788) (lf 846773498580123788)) (lf 1531270608053633044) (lf 3277077)) (node (node (lf 47830836371475) (lf 1117018062383415324) (lf 47830836371475) (lf 47830836371475)) (node (lf 105016045559979) (lf 8191020978444014092300) (lf 105016045559979) (lf 105016045559979)) (lf 14967070879) (lf 3162439)) (node (node (lf 121506572230797) (lf 125356808290358) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 6125057705276382412822) (lf 13624713411) (lf 13624713411)) (lf 135805726941383) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 105557411676171) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 125359358738516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990904631520952460) (lf 1044936280431722544) (lf 990904631520952460) (lf 990904631520952460)) (lf 140753864720572)) (node (node (lf 7600842271574581133446) (lf 136347495612427) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 6125039683181291503624) (lf 12819243183) (lf 12819243183)) (lf 12691900407449987498068) (lf 3440925)) (node (node (lf 14563860617) (lf 136350985551956) (lf 14563860617) (lf 14563860617)) (node (lf 1564735) (lf 8559982881516640485388) (lf 1564735) (lf 1564735)) (lf 141302345490641) (lf 3375445)) (node (node (lf 6375612447) (lf 704566) (lf 6375612447) (lf 6375612447)) (node (lf 15369609413) (lf 7674584209669826576410) (lf 15369609413) (lf 15369609413)) (lf 16712016103) (lf 837755296490422283)))) (node (node (node (node (lf 548869) (lf 11543863348) (lf 548869) (lf 548869)) (node (lf 53328528777233) (lf 981886979388637242) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564335815) (lf 6494001601647080685604) (lf 14564335815) (lf 14564335815)) (lf 811091)) (node (node (lf 1400971) (lf 102263910219834) (lf 1400971) (lf 1400971)) (node (lf 3288637449) (lf 123159932829786) (lf 3288637449) (lf 3288637449)) (node (lf 14966972615) (lf 8560199086184591867974) (lf 14966972615) (lf 14966972615)) (lf 3195139)) (node (node (lf 14027071633) (lf 16644137080) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 8781397851398063046664) (lf 3691421747) (lf 3691421747)) (lf 120410684874907) (lf 3424565)) (node (node (lf 85232590831888008332066826) (lf 102260353220660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926222913568) (lf 1044936278015803404) (lf 175926222913568) (lf 175926222913568)) (lf 125909316706469) (lf 3277151))) (node (node (node (lf 1335431) (lf 136350985551883) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 1008911876090413120) (lf 106113677893777) (lf 106113677893777)) (node (lf 1044953874766020804) (lf 828759099599880230) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 2007269)) (node (node (lf 7527046280383705464964) (lf 1116998269764829248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 783720904639398026) (lf 1103463281693196296) (lf 783720904639398026) (lf 783720904639398026)) (lf 6107603027) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 1116978477548601372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 5903624713299868942348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 53332690001951) (lf 3350935)) (node (node (lf 15944730714125) (lf 704564) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595480224) (lf 828750302298767380) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 108203214782563847118569510) (lf 3473779))) (node (node (node (lf 2483200005) (lf 119852807651339) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 1117015866581385312) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082885) (lf 7453376409769309945894) (lf 114912724082885) (lf 114912724082885)) (lf 136904835801273)) (node (node (lf 1302673) (lf 126452897726548) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 6051198663690790535176) (lf 3288719403) (lf 3288719403)) (lf 65426915254343) (lf 3227927)) (node (node (lf 10256777031044682629126) (lf 15302230070) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 102816351084699) (lf 5903633720499123699724) (lf 102816351084699) (lf 102816351084699)) (lf 53332690018337) (lf 3293511)) (node (node (lf 103914386137229) (lf 1671222) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161600707) (lf 8560036930209727168534) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266394278) (lf 85770966892555))) (node (node (node (lf 319495) (lf 9060401206) (lf 319495) (lf 319495)) (node (lf 6912663591) (lf 1867860) (lf 6912663591) (lf 6912663591)) (node (lf 5436465223) (lf 8781623053369664536624) (lf 5436465223) (lf 5436465223)) (lf 17248805055)) (node (node (lf 3288473613) (lf 1117012563415990362) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 6493992579054663139336) (lf 16040452267) (lf 16040452267)) (lf 1549304248956297300) (lf 3211553)) (node (node (lf 14563942549) (lf 1035947772606201946) (lf 14563942549) (lf 14563942549)) (node (lf 34638576148527) (lf 6272613637970259607564) (lf 34638576148527) (lf 34638576148527)) (lf 141302345375905) (lf 3539285)) (node (node (lf 4228112407) (lf 14630469686) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878448541828) (lf 7010528444612839030810) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7449927759) (lf 112160655245323)))) (node (node (node (node (lf 548875) (lf 102266125246522) (lf 548875) (lf 548875)) (node (lf 10625756950164884652048) (lf 12482953274) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564253833) (lf 7674593222366639472676) (lf 14564253833) (lf 14564253833)) (lf 2023669)) (node (node (lf 9887580933094851559428) (lf 12483387450) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1333122667527847972) (lf 126458467762266) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1712209) (lf 8781623070961850581072) (lf 1712209) (lf 1712209)) (lf 3449251)) (node (node (lf 1543675923) (lf 837755296490635292) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 7674638242969750470664) (lf 3959873587) (lf 3959873587)) (lf 990912328639266970) (lf 3359031)) (node (node (lf 102814874558611) (lf 13690896436) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389089) (lf 8560262104693537964044) (lf 106115691389089) (lf 106115691389089)) (lf 1099004218327990436) (lf 3440993))) (node (node (node (lf 1597579) (lf 102263641554996) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 123158187999296) (lf 15100813457) (lf 15100813457)) (node (lf 1044953874766020744) (lf 7969786164642314584102) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 8121147447)) (node (node (lf 385041) (lf 1671179) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 1103473177297993736) (lf 97318390292621) (lf 97318390292621)) (lf 6107586627) (lf 3211535)) (node (node (lf 46732801187861) (lf 1116978477548617756) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 6493920523659648335884) (lf 16711688377) (lf 16711688377)) (lf 12913153249393488019486) (lf 3506497)) (node (node (lf 1279038238836817932) (lf 15033172020) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 6493992585651732906004) (lf 4765294659) (lf 4765294659)) (lf 135805726957799) (lf 3375481))) (node (node (node (lf 10000343173) (lf 1105972) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 16644669560) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 8560199068592405823526) (lf 112713566560397) (lf 112713566560397)) (lf 9187586568371679461560)) (node (node (lf 1433739) (lf 136348770959444) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 6051207670890045292552) (lf 3154468903) (lf 3154468903)) (lf 65426780905495) (lf 3162395)) (node (node (lf 10805764245) (lf 12483657786) (lf 10805764245) (lf 10805764245)) (node (lf 846779546229620890) (lf 6125012663782550487052) (lf 846779546229620890) (lf 846779546229620890)) (lf 1585320401457315872) (lf 3244363)) (node (node (lf 8117414157133615939732) (lf 123151745450038) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8338874188302428700867) (lf 1044936278686892054) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870067985174806694) (lf 136348502523915))) (node (node (node (lf 1368199) (lf 123151745204235) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 14630469718) (lf 127005338427555) (lf 127005338427555)) (node (lf 6375989323) (lf 972885284000301124) (lf 6375989323) (lf 6375989323)) (lf 16040845503)) (node (node (lf 5435957257) (lf 1117015860944044043) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 7674584199774221926408) (lf 1450033) (lf 1450033)) (lf 2040025) (lf 3211559)) (node (node (lf 14563942537) (lf 15033794656) (lf 14563942537) (lf 14563942537)) (node (lf 106115691405487) (lf 7453205258689818394636) (lf 106115691405487) (lf 106115691405487)) (lf 9445746397716005126304) (lf 3490135)) (node (node (lf 10805829783) (lf 15033172022) (lf 10805829783) (lf 10805829783)) (node (lf 12027664488512300269574) (lf 8191120065332397817882) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16040911023) (lf 85767678558219)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543863380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 1026943872825819194) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027366537) (lf 7305703376888051138596) (lf 14027366537) (lf 14027366537)) (lf 2023651)) (node (node (lf 112710479126669) (lf 105562176651328) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994520702000933650442) (lf 15302656096) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 123709085573325) (lf 3383707)) (node (node (lf 10403094675) (lf 837755298369716252) (lf 10403094675) (lf 10403094675)) (node (lf 102266595197074) (lf 891813890416492552) (lf 102266595197074) (lf 102266595197074)) (lf 14832853149) (lf 3391803)) (node (node (lf 120409073868947) (lf 123151745450036) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171361) (lf 6125012668180596998164) (lf 106115557171361) (lf 106115557171361)) (lf 61029942616103) (lf 3457383))) (node (node (node (lf 7158066364012550996100) (lf 105557411659787) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 136352327729216) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 891813892429758502) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2040055)) (node (node (lf 647179) (lf 9060401236) (lf 647179) (lf 647179)) (node (lf 103915728511117) (lf 1103490769484300296) (lf 103915728511117) (lf 103915728511117)) (lf 119860928987282) (lf 3326223)) (node (node (lf 10182981059645083369476) (lf 123155772080156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1414164371814629418) (lf 7305577262904345001996) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123710025195679) (lf 3195205)) (node (node (lf 86322065875085) (lf 16643981364) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 8560036929110215540756) (lf 5033746499) (lf 5033746499)) (lf 135805324288167) (lf 3473785))) (node (node (node (lf 13221601413) (lf 136347495333899) (lf 13221601413) (lf 13221601413)) (node (lf 3557072901) (lf 136347495612500) (lf 3557072901) (lf 3557072901)) (node (lf 121509793800333) (lf 8560289140584953397286) (lf 121509793800333) (lf 121509793800333)) (lf 2105533)) (node (node (lf 1695879) (lf 15301926998) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 7305586267904576503816) (lf 7449468967) (lf 7449468967)) (lf 53332287348821) (lf 3293467)) (node (node (lf 10805764233) (lf 1671340) (lf 10805764233) (lf 10805764233)) (node (lf 12685107357) (lf 7010456379322219577356) (lf 12685107357) (lf 12685107357)) (lf 123710025212065) (lf 3211601)) (node (node (lf 1302559) (lf 119852807929910) (lf 1302559) (lf 1302559)) (node (lf 1459212463387459588) (lf 828750302701420570) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8121032807) (lf 85770967089180))) (node (node (node (lf 1187977) (lf 442375) (lf 1187977) (lf 1187977)) (node (lf 126455515504774) (lf 15033172054) (lf 126455515504774) (lf 126455515504774)) (node (lf 7449862223) (lf 1044943977549987910) (lf 7449862223) (lf 7449862223)) (lf 140753462083774)) (node (node (lf 9731940489) (lf 1867787) (lf 9731940489) (lf 9731940489)) (node (lf 532529) (lf 828753600028393480) (lf 532529) (lf 532529)) (lf 1558297154224275482) (lf 3408169)) (node (node (lf 972865490509791368) (lf 136354744074360) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953575583) (lf 7453232280287582666764) (lf 12953575583) (lf 12953575583)) (lf 6913024067) (lf 3277145)) (node (node (lf 12819095707) (lf 136354743648310) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 6125057710773940551712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7449747505) (lf 125354794778635))))) (node (node (node (node (node (lf 90117) (lf 1116978478555529244) (lf 90117) (lf 90117)) (node (lf 1318945) (lf 981896881435787322) (lf 1318945) (lf 1318945)) (node (lf 14564253893) (lf 7674593220167616217120) (lf 14564253893) (lf 14564253893)) (lf 1657385142991847472)) (node (node (lf 614411) (lf 112162669387834) (lf 614411) (lf 614411)) (node (lf 3288653833) (lf 16643981398) (lf 3288653833) (lf 3288653833)) (node (lf 13893198023) (lf 1044953873154637912) (lf 13893198023) (lf 13893198023)) (lf 17249018049)) (node (node (lf 11879456905) (lf 1117019160754192486) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 7969741112153366380552) (lf 97318457409680) (lf 97318457409680)) (lf 122610245066955) (lf 3309867)) (node (node (lf 1269787) (lf 15301263412) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 891813890684928012) (lf 35738356162593) (lf 35738356162593)) (lf 15504007363) (lf 3162463))) (node (node (node (lf 1597573) (lf 15302230027) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 1008911876090396736) (lf 10805813393) (lf 10805813393)) (node (lf 14564335753) (lf 7674755351953225105444) (lf 14564335753) (lf 14564335753)) (lf 1728691)) (node (node (lf 112711552966797) (lf 125357211574336) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 1117019166726881382) (lf 102815948431523) (lf 102815948431523)) (lf 15101206673) (lf 3326217)) (node (node (lf 14161207443) (lf 85767679016988) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680279) (lf 8560262102494514708488) (lf 34638307680279) (lf 34638307680279)) (lf 1826911) (lf 3244351)) (node (node (lf 1286173) (lf 123151745466420) (lf 1286173) (lf 1286173)) (node (lf 7121298999747529801888) (lf 6051252713483388846100) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 61029808136231) (lf 3359091))) (node (node (node (lf 1409392645) (lf 9060401204) (lf 1409392645) (lf 1409392645)) (node (lf 6644097059) (lf 136353133035606) (lf 6644097059) (lf 6644097059)) (node (lf 927853687049044106) (lf 1044936279760633894) (lf 927853687049044106) (lf 927853687049044106)) (lf 206716307161192)) (node (node (lf 81605370723245044590002182) (lf 123154362794068) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846771849111306380) (lf 5460866824533992112136) (lf 846771849111306380) (lf 846771849111306380)) (lf 48934106587207) (lf 3326229)) (node (node (lf 47832446984211) (lf 136349911810076) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015911276715) (lf 8559955859918876213260) (lf 105015911276715) (lf 105015911276715)) (lf 1008928926708908190) (lf 3211591)) (node (node (lf 88521223348365) (lf 12482723894) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 6493992586751244533782) (lf 14161584323) (lf 14161584323)) (lf 135805726941351) (lf 3416479))) (node (node (node (lf 1105927) (lf 13691314230) (lf 1105927) (lf 1105927)) (node (lf 125355399856260) (lf 1035951066443415636) (lf 125355399856260) (lf 125355399856260)) (node (lf 990906280989720716) (lf 7674755358550294872112) (lf 990906280989720716) (lf 990906280989720716)) (lf 17249001695)) (node (node (lf 1187857) (lf 136348770959446) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 6493974564656153624584) (lf 16040468655) (lf 16040468655)) (lf 1549291054346977364) (lf 3490077)) (node (node (lf 14564139159) (lf 15302230102) (lf 14564139159) (lf 14564139159)) (node (lf 35738356244535) (lf 8781343810401557757964) (lf 35738356244535) (lf 35738356244535)) (lf 123710025113761) (lf 3391829)) (node (node (lf 2080595991) (lf 136347495612470) (lf 2080595991) (lf 2080595991)) (node (lf 13758931077) (lf 6272640667264605274138) (lf 13758931077) (lf 13758931077)) (lf 16712016101) (lf 837755301926486044)))) (node (node (node (node (lf 155655) (lf 11543166987) (lf 155655) (lf 155655)) (node (lf 53330676293661) (lf 12482936890) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638077639) (lf 828753601907441700) (lf 15638077639) (lf 15638077639)) (lf 811059)) (node (node (lf 1663115) (lf 1008908580441292858) (lf 1663115) (lf 1663115)) (node (lf 7046832165) (lf 9150593986731289870426) (lf 7046832165) (lf 7046832165)) (node (lf 16040714439) (lf 8781560015069509140550) (lf 16040714439) (lf 16040714439)) (lf 3227907)) (node (node (lf 14027202705) (lf 125355869569052) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 828759097586614280) (lf 3959857203) (lf 3959857203)) (lf 999920078253867210) (lf 3473717)) (node (node (lf 85232590957989897410068490) (lf 981886979388424244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691421881) (lf 1071957875780075532) (lf 106115691421881) (lf 106115691421881)) (lf 128108474179749) (lf 3318163))) (node (node (node (lf 1597575) (lf 9060139060) (lf 1597575) (lf 1597575)) (node (lf 123705863938193) (lf 125357211172928) (lf 123705863938193) (lf 123705863938193)) (node (lf 972891882010476680) (lf 7305703377987562766374) (lf 972891882010476680) (lf 972891882010476680)) (lf 2023543)) (node (node (lf 139275) (lf 13691314260) (lf 139275) (lf 139275)) (node (lf 837765199746654346) (lf 1103464381204840456) (lf 837765199746654346) (lf 837765199746654346)) (lf 5704933443) (lf 3260685)) (node (node (lf 1220629) (lf 1008892084881113116) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 6051198665889813790732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 12913153249393756520526) (lf 3375425)) (node (node (lf 18143888187405) (lf 136347495612468) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933327044768) (lf 7010483405318030360596) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 131407277777123) (lf 3506547))) (node (node (node (lf 4630683653) (lf 126452897726516) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 126459139686502) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301387) (lf 7969885243834116915238) (lf 121510062301387) (lf 121510062301387)) (lf 9445854497302812360920)) (node (node (lf 1433745) (lf 688139) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 6124985639985762959368) (lf 3288719399) (lf 3288719399)) (lf 48934106488855) (lf 3277079)) (node (node (lf 10256777044239291965446) (lf 1409078) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855787295844221098) (lf 828744804203675660) (lf 855787295844221098) (lf 855787295844221098)) (lf 53332689952801) (lf 3342663)) (node (node (lf 121506572181645) (lf 136353133035574) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 855785094336987158) (lf 15235342531) (lf 15235342531)) (lf 8781695141208057757862) (lf 9060122635))) (node (node (node (lf 581639) (lf 5771804683) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 136354743648340) (lf 56628540137507) (lf 56628540137507)) (node (lf 6376005711) (lf 891817192172601406) (lf 6376005711) (lf 6376005711)) (lf 16577847519)) (node (node (lf 5435957261) (lf 1117012562409111563) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 828752500516749320) (lf 12819226791) (lf 12819226791)) (lf 16711950553) (lf 3244321)) (node (node (lf 14563844233) (lf 14631141466) (lf 14563844233) (lf 14563844233)) (node (lf 96111964126363120197550110) (lf 828750301761896460) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 9445746397716005191888) (lf 3359063)) (node (node (lf 6375596055) (lf 1117012562409111606) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 7305676349792728727578) (lf 1630279) (lf 1630279)) (lf 7449927727) (lf 85770967351324)))) (node (node (node (node (lf 286739) (lf 105564659515403) (lf 286739) (lf 286739)) (node (lf 87046201075363972919820304) (lf 1116994970223034426) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15637995657) (lf 7969741127546529169444) (lf 15637995657) (lf 15637995657)) (lf 2007267)) (node (node (lf 1206973497100812292) (lf 1116994971229945914) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1333122667527847944) (lf 9150621008329054142554) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 6510223439) (lf 8781695132953935151192) (lf 6510223439) (lf 6510223439)) (lf 3482023)) (node (node (lf 1812111379) (lf 125354794991644) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 7969786148149640167432) (lf 3691405347) (lf 3691405347)) (lf 999919527894007962) (lf 3408183)) (node (node (lf 120407060603027) (lf 15302492212) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691323553) (lf 5682272796012252938260) (lf 106115691323553) (lf 106115691323553)) (lf 1099005867796758692) (lf 3490145))) (node (node (node (lf 1335443) (lf 102258474123275) (lf 1335443) (lf 1335443)) (node (lf 15101075617) (lf 9150593972437638709312) (lf 15101075617) (lf 15101075617)) (node (lf 1044953874766004360) (lf 8560081975002093977638) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 7986798679)) (node (node (lf 647185) (lf 1671307) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 1103478674856214536) (lf 95119232770189) (lf 95119232770189)) (lf 6107586579) (lf 3244303)) (node (node (lf 46732801122309) (lf 1026940572277620764) (lf 46732801122309) (lf 46732801122309)) (node (lf 16644571321) (lf 828743704692031500) (lf 16644571321) (lf 16644571321)) (lf 12913148743045081579550) (lf 3522881)) (node (node (lf 88521223397525) (lf 1117015860944044084) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 6494001592850987663380) (lf 5033730115) (lf 5033730115)) (lf 131407277777095) (lf 3408249))) (node (node (node (lf 11074084997) (lf 425995) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 15301525588) (lf 12013887651) (lf 12013887651)) (node (lf 121509793849485) (lf 8781559997477323096102) (lf 121509793849485) (lf 121509793849485)) (lf 9445854496202495295672)) (node (node (lf 1695883) (lf 119855827861590) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 6124994647185017716744) (lf 4228243499) (lf 4228243499)) (lf 103367511432038939215151174) (lf 3195163)) (node (node (lf 10134659209) (lf 125357211877440) (lf 10134659209) (lf 10134659209)) (node (lf 855786745484361882) (lf 6272586616372495335436) (lf 855786745484361882) (lf 855786745484361882)) (lf 1585320401054597152) (lf 3260747)) (node (node (lf 8117414157133615939724) (lf 15301509174) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 6051252716781923729434) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 94568470077468))) (node (node (node (lf 1630343) (lf 15301926966) (lf 1630343) (lf 1630343)) (node (lf 95668720124038) (lf 1117012562409111638) (lf 95668720124038) (lf 95668720124038)) (node (lf 7449731147) (lf 999906881764573252) (lf 7449731147) (lf 7449731147)) (lf 140753999085790)) (node (node (lf 3288604689) (lf 1117015862219309152) (lf 3288604689) (lf 3288604689)) (node (lf 4362477615) (lf 7969732104954111623176) (lf 4362477615) (lf 4362477615)) (lf 1794139) (lf 3227943)) (node (node (lf 14564139169) (lf 1117015864433901664) (lf 14564139169) (lf 14564139169)) (node (lf 106115691405471) (lf 7674566187574735667212) (lf 106115691405471) (lf 106115691405471)) (lf 9445746397715736690848) (lf 3178841)) (node (node (lf 12819112095) (lf 1117015860944044086) (lf 12819112095) (lf 12819112095)) (node (lf 12027736546106338197510) (lf 8781415875692177211418) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407076245678) (lf 981870489734168604)))) (node (node (node (node (lf 1106053) (lf 11543863382) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 123157785346106) (lf 123705863954589) (lf 123705863954589)) (node (lf 15638143173) (lf 7453277329477995986980) (lf 15638143173) (lf 15638143173)) (lf 2023635)) (node (node (lf 112711552868493) (lf 105558753935371) (lf 112711552868493) (lf 112711552868493)) (node (lf 1342097980609806346) (lf 1117018066946818144) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 15101206735) (lf 3178761)) (node (node (lf 12013707411) (lf 8043618171436002656284) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856932) (lf 972878683709308936) (lf 169328347856932) (lf 169328347856932)) (lf 15101305037) (lf 3440955)) (node (node (lf 6862900449933387776138) (lf 15301509172) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557105825) (lf 6272586620770541846548) (lf 106115557105825) (lf 106115557105825)) (lf 57731273252903) (lf 3285391))) (node (node (node (lf 872488965) (lf 13691314228) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 1671252) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 909828290939273254) (lf 120410416455883) (lf 120410416455883)) (lf 16712130791)) (node (node (lf 385031) (lf 5772050443) (lf 385031) (lf 385031)) (node (lf 103915460010125) (lf 1103509461182251016) (lf 103915460010125) (lf 103915460010125)) (lf 48933972254741) (lf 3178773)) (node (node (lf 10537312403) (lf 9150593952646429409308) (lf 10537312403) (lf 10537312403)) (node (lf 1414164371814629402) (lf 7453151215494289850380) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15101321423) (lf 3227973)) (node (node (lf 103914386186389) (lf 102260219002934) (lf 103914386186389) (lf 103914386186389)) (node (lf 5570617411) (lf 7969786154746709934100) (lf 5570617411) (lf 5570617411)) (lf 128108608413863) (lf 3506553))) (node (node (node (lf 11074183301) (lf 102263641554998) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 125358956036180) (lf 125905692565667) (lf 125905692565667)) (node (lf 990906280989769924) (lf 8781695105466144456742) (lf 990906280989769924) (lf 990906280989769924)) (lf 2007261)) (node (node (lf 1433759) (lf 126452897726550) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 7674521149379438624776) (lf 7449600047) (lf 7449600047)) (lf 66526426882133) (lf 3326235)) (node (node (lf 12416458903) (lf 11543429204) (lf 12416458903) (lf 12416458903)) (node (lf 12953559213) (lf 7305604284502109274124) (lf 12953559213) (lf 12953559213)) (lf 123710025179345) (lf 3244369)) (node (node (lf 2214846491) (lf 123151745466422) (lf 2214846491) (lf 2214846491)) (node (lf 178126521409540) (lf 7010483408616565243930) (lf 178126521409540) (lf 178126521409540)) (lf 991337) (lf 85770967105564))) (node (node (node (lf 1138699) (lf 1105974) (lf 1138699) (lf 1138699)) (node (lf 1035923583015338118) (lf 126459138850902) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 1071965575314260038) (lf 14027448523) (lf 14027448523)) (lf 2105593)) (node (node (lf 10805715085) (lf 136354743771256) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 7010510420318724866056) (lf 106114751783085) (lf 106114751783085)) (lf 1558295504352788506) (lf 3457321)) (node (node (lf 972878685320429716) (lf 16644407416) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12819325103) (lf 8560036924712169029644) (lf 12819325103) (lf 12819325103)) (lf 6913024035) (lf 3359067)) (node (node (lf 14966579355) (lf 15435874358) (lf 14966579355) (lf 14966579355)) (node (lf 13893165251) (lf 6493992592248802672672) (lf 13893165251) (lf 13893165251)) (lf 860241) (lf 1035913685262712860))))) (node (node (node (node (node (lf 155653) (lf 1116978477548142603) (lf 155653) (lf 155653)) (node (lf 53328528793629) (lf 125358017298490) (lf 53328528793629) (lf 53328528793629)) (node (lf 15637995717) (lf 8560036935707285307424) (lf 15637995717) (lf 15637995717)) (lf 974931)) (node (node (lf 1155211) (lf 102263641767994) (lf 1155211) (lf 1155211)) (node (lf 7046832167) (lf 1026943874973302874) (lf 7046832167) (lf 7046832167)) (node (lf 14966972619) (lf 1044957171689521246) (lf 14966972619) (lf 14966972619)) (lf 17248821441)) (node (node (lf 14026940553) (lf 16644104312) (lf 14026940553) (lf 14026940553)) (node (lf 105564995960976) (lf 8191102041038283653128) (lf 105564995960976) (lf 105564995960976)) (lf 122610245066907) (lf 3375413)) (node (node (lf 50031738724379) (lf 442420) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028272) (lf 972878683977744396) (lf 175926223028272) (lf 175926223028272)) (lf 15504007331) (lf 3211615))) (node (node (node (lf 1138823) (lf 1409163) (lf 1138823) (lf 1138823)) (node (lf 12953329821) (lf 12885590080) (lf 12953329821) (lf 12953329821)) (node (lf 15638077577) (lf 828755801064947750) (lf 15638077577) (lf 15638077577)) (lf 1108019663920054450)) (node (node (lf 6346382602072256233604) (lf 1035933476472012864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102816082649251) (lf 16644866168) (lf 102816082649251) (lf 102816082649251)) (lf 1008921229322190992) (lf 3178765)) (node (node (lf 12013756563) (lf 1008892084881096732) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 5534689831825006821388) (lf 34638307581975) (lf 34638307581975)) (lf 53332690034775) (lf 3277119)) (node (node (lf 18143888236565) (lf 15301525556) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595545776) (lf 6125039689778361270292) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 108203214782563847118798918) (lf 3391859))) (node (node (node (lf 2483134469) (lf 5771788299) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 14631403610) (lf 11208532131) (lf 11208532131)) (node (lf 981897982156300426) (lf 1071957877524906022) (lf 981897982156300426) (lf 981897982156300426)) (lf 206716307161176)) (node (node (lf 1187979) (lf 123154631229524) (lf 1187979) (lf 1187979)) (node (lf 846773498580074636) (lf 5682227753418909384712) (lf 846773498580074636) (lf 846773498580074636)) (lf 52232775721031) (lf 3162391)) (node (node (lf 47832447049751) (lf 1409076) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911276699) (lf 8781316788803793485836) (lf 105015911276699) (lf 105015911276699)) (lf 1843297) (lf 3227975)) (node (node (lf 103914654638221) (lf 1116994970222805046) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235326147) (lf 6494001593950499291158) (lf 15235326147) (lf 15235326147)) (lf 131407143297191) (lf 3383707))) (node (node (node (lf 73735) (lf 9060384822) (lf 73735) (lf 73735)) (node (lf 3691307043) (lf 15033172052) (lf 3691307043) (lf 3691307043)) (node (lf 1695823) (lf 7969930285327948841008) (lf 1695823) (lf 1695823)) (lf 17249001663)) (node (node (lf 1140957193) (lf 1035947770123173978) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 7674566185375712411656) (lf 11745452199) (lf 11745452199)) (lf 1549304248486510676) (lf 3522845)) (node (node (lf 10805747849) (lf 126455380754518) (lf 10805747849) (lf 10805747849)) (node (lf 35738356244527) (lf 6051252709085342334988) (lf 35738356244527) (lf 35738356244527)) (lf 123709890896033) (lf 3424597)) (node (node (lf 4228112411) (lf 1008926169741606966) (lf 4228112411) (lf 4228112411)) (node (lf 15369543813) (lf 828753601236353050) (lf 15369543813) (lf 15369543813)) (lf 136355080093924) (lf 864776894657298443)))) (node (node (node (node (lf 155659) (lf 11543863350) (lf 155659) (lf 155659)) (node (lf 53330676293649) (lf 1116994970223018042) (lf 53330676293649) (lf 53330676293649)) (node (lf 14027382921) (lf 7305658340891777351716) (lf 14027382921) (lf 14027382921)) (lf 679987)) (node (node (lf 1155085) (lf 1035930177937129530) (lf 1155085) (lf 1155085)) (node (lf 7046733833) (lf 15302606938) (lf 7046733833) (lf 7046733833)) (node (lf 16040845519) (lf 8781695125257353756746) (lf 16040845519) (lf 16040845519)) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 11544002588) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187619) (lf 7305703361494888349704) (lf 3557187619) (lf 3557187619)) (lf 999920078253867162) (lf 3506485)) (node (node (lf 102815008792731) (lf 12482723892) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691421857) (lf 7453376395475658784780) (lf 106115691421857) (lf 106115691421857)) (lf 1099005867797004484) (lf 3342687))) (node (node (node (lf 1204363) (lf 3624304651) (lf 1204363) (lf 1204363)) (node (lf 123708011454621) (lf 1035933474257289280) (lf 123708011454621) (lf 123708011454621)) (node (lf 1044949476048404616) (lf 7453277330577507614758) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 8121147495)) (node (node (lf 139271) (lf 119860458741850) (lf 139271) (lf 139271)) (node (lf 837765199679471754) (lf 1103469878763061256) (lf 837765199679471754) (lf 837765199679471754)) (lf 6107619411) (lf 3326221)) (node (node (lf 46731190509587) (lf 1035913683047989276) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 6124985642184786214924) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 105784551419033653416149022) (lf 3408193)) (node (node (lf 1279039888305635348) (lf 1035947767908483124) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9445602263833815416992) (lf 7969714097152671875092) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 128108608643271) (lf 3539315))) (node (node (node (lf 4630814725) (lf 126453166161972) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 1867980) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 8560181054193896308774) (lf 114912724082829) (lf 114912724082829)) (lf 9445854497302812360888)) (node (node (lf 1695889) (lf 136348502523988) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 6493920521460625080328) (lf 4228259887) (lf 4228259887)) (lf 47834326425623) (lf 3293463)) (node (node (lf 84023517546408279781031942) (lf 136350985551926) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855787295844221082) (lf 7010438364923710062604) (lf 855787295844221082) (lf 855787295844221082)) (lf 53332287299617) (lf 3162443)) (node (node (lf 6936696433977169445004) (lf 5772050486) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161633475) (lf 891813891356016662) (lf 14161633475) (lf 14161633475)) (lf 9076843046387410583718) (lf 9060139019))) (node (node (node (lf 1122439) (lf 119855827861558) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 1117019159478976596) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 999903583229689918) (lf 7449747535) (lf 7449747535)) (lf 16577847487)) (node (node (lf 2214731785) (lf 15033491552) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 7305649318299359805448) (lf 16040452263) (lf 16040452263)) (lf 1843417) (lf 3277089)) (node (node (lf 14564139157) (lf 125359359361120) (lf 14564139157) (lf 14564139157)) (node (lf 11732417495893935505438) (lf 7010483400919983849484) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 8302034753247350751392) (lf 3408215)) (node (node (lf 6375858207) (lf 125359358738486) (lf 6375858207) (lf 6375858207)) (node (lf 56630687883331) (lf 7453250302382673575962) (lf 56630687883331) (lf 56630687883331)) (lf 1648378493358686254) (lf 85767544340491)))) (node (node (node (node (lf 548883) (lf 11543830612) (lf 548883) (lf 548883)) (node (lf 10625756967207516225552) (lf 1026940574290886714) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14564335813) (lf 8560036937906308562980) (lf 14564335813) (lf 14564335813)) (lf 2007251)) (node (node (lf 1206980094371930122) (lf 1116994970222805003) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1333122667527831560) (lf 136354072559706) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 1513262256791076880) (lf 3514795)) (node (node (lf 1812127763) (lf 10469425180) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 8560081958509419560968) (lf 12550824099) (lf 12550824099)) (lf 15101305051) (lf 3522871)) (node (node (lf 120409073885339) (lf 1671220) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197744801) (lf 5903633724897170210836) (lf 141300197744801) (lf 141300197744801)) (lf 1892455) (lf 3514795))) (node (node (node (lf 1597587) (lf 102263909990452) (lf 1597587) (lf 1597587)) (node (lf 123708011454609) (lf 15302393920) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 855785095410728998) (lf 1663051) (lf 1663051)) (lf 7986798647)) (node (node (lf 253963) (lf 136353133158520) (lf 253963) (lf 253963)) (node (lf 103915728511141) (lf 134702523547656) (lf 103915728511141) (lf 103915728511141)) (lf 14698569923) (lf 3260687)) (node (node (lf 10182836931262867980292) (lf 119857237147676) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1531963) (lf 7010429357724455305228) (lf 1531963) (lf 1531963)) (lf 123710025195727) (lf 3547567)) (node (node (lf 88521223397517) (lf 1867828) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570601027) (lf 828753600833699860) (lf 5570601027) (lf 5570601027)) (lf 131407277777063) (lf 3424633))) (node (node (node (lf 10000375941) (lf 1138740) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 126450683002964) (lf 15235113123) (lf 15235113123)) (node (lf 114912724033677) (lf 8560226090190170095654) (lf 114912724033677) (lf 114912724033677)) (lf 2105589)) (node (node (lf 1302663) (lf 123154362794070) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 6493929528659879837704) (lf 7449468971) (lf 7449468971)) (lf 103367511432038939215151126) (lf 3244315)) (node (node (lf 12416376981) (lf 12886310976) (lf 12416376981) (lf 12416376981)) (node (lf 12953559227) (lf 6493947545257412608012) (lf 12953559227) (lf 12953559227)) (lf 123710025212121) (lf 3342667)) (node (node (lf 8117414155484147122316) (lf 688182) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1459212463387459588) (lf 6125039693076896153626) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8121032807) (lf 94568469200907))) (node (node (node (lf 1122313) (lf 126452897726518) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 125359358738518) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 972886383511928902) (lf 6375989319) (lf 6375989319)) (lf 140753999085758)) (node (node (lf 5436088337) (lf 126459139121254) (lf 5436088337) (lf 5436088337)) (node (lf 401455) (lf 8560027915313891016712) (lf 401455) (lf 401455)) (lf 52232909840411) (lf 3260711)) (node (node (lf 14564139145) (lf 126459139424358) (lf 14564139145) (lf 14564139145)) (node (lf 12953575611) (lf 7969714092754625363980) (lf 12953575611) (lf 12953575611)) (lf 9445746396616225063072) (lf 3211609)) (node (node (lf 14966595743) (lf 126459138850870) (lf 14966595743) (lf 14966595743)) (node (lf 12027736550504384708614) (lf 999900282681540634) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7449944145) (lf 981870486713761803)))) (node (node (node (node (lf 1138821) (lf 119858311290970) (lf 1138821) (lf 1138821)) (node (lf 12953329823) (lf 1117018064396681274) (lf 12953329823) (lf 12953329823)) (node (lf 14564237449) (lf 7969786163542802956324) (lf 14564237449) (lf 14564237449)) (lf 2023603)) (node (node (lf 95118293049477) (lf 105562176667712) (lf 95118293049477) (lf 95118293049477)) (node (lf 1342104577880973322) (lf 126458870415456) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 15101206733) (lf 3211529)) (node (node (lf 14161191059) (lf 102265050841116) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856916) (lf 1044936277747367944) (lf 169328347856916) (lf 169328347856916)) (lf 15101304989) (lf 3506491)) (node (node (lf 8043492070650799079562) (lf 688180) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288670369) (lf 828747003763834900) (lf 106115288670369) (lf 106115288670369)) (lf 61029808365639) (lf 3309935))) (node (node (node (lf 1409359877) (lf 13690634251) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 119860458373206) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 936849888703545382) (lf 120410282221763) (lf 120410282221763)) (lf 2023655)) (node (node (lf 385055) (lf 9328836692) (lf 385055) (lf 385055)) (node (lf 846773498580123812) (lf 1103463281961631756) (lf 846773498580123812) (lf 846773498580123812)) (lf 1531272257522516036) (lf 3195157)) (node (node (lf 85771907383428) (lf 1035953269090598940) (lf 85771907383428) (lf 85771907383428)) (node (lf 1414164371814563866) (lf 7674512144379207122956) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15101321375) (lf 3260741)) (node (node (lf 121506572230805) (lf 102260353220662) (lf 121506572230805) (lf 121506572230805)) (node (lf 6644359235) (lf 5903651740395191353366) (lf 6644359235) (lf 6644359235)) (lf 131407143526599) (lf 3539321))) (node (node (node (lf 13221666949) (lf 102263909990454) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 14630469716) (lf 125905692565637) (lf 125905692565637)) (node (lf 936861435992506508) (lf 999900283755282474) (lf 936861435992506508) (lf 936861435992506508)) (lf 2007229)) (node (node (lf 1695903) (lf 1138774) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 5903651732698609958920) (lf 11879702699) (lf 11879702699)) (lf 66526963769431) (lf 3375389)) (node (node (lf 14563942551) (lf 15302230100) (lf 14563942551) (lf 14563942551)) (node (lf 12953559197) (lf 7453178237092054122508) (lf 12953559197) (lf 12953559197)) (lf 141302345490649) (lf 3260753)) (node (node (lf 2214846487) (lf 15301525558) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 7453205266386399789082) (lf 15369543875) (lf 15369543875)) (lf 136904835916005) (lf 85765531074571))) (node (node (node (lf 106507) (lf 442379) (lf 106507) (lf 106507)) (node (lf 3288653861) (lf 136354743648342) (lf 3288653861) (lf 3288653861)) (node (lf 14027448519) (lf 1044946176573243466) (lf 14027448519) (lf 14027448519)) (lf 2105569)) (node (node (lf 11879456909) (lf 136354743648267) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 7305658325498614562824) (lf 106114751766673) (lf 106114751766673)) (lf 122610379350219) (lf 3162411)) (node (node (lf 972878684649324680) (lf 102258474139700) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12819325087) (lf 7453250294686092181516) (lf 12819325087) (lf 12819325087)) (lf 15504023779) (lf 3391835)) (node (node (lf 12819095703) (lf 1117019159478976566) (lf 12819095703) (lf 12819095703)) (node (lf 15503843527) (lf 6494001599448057430048) (lf 15503843527) (lf 15503843527)) (lf 860209) (lf 10470088732))))) (node (node (node (node (node (lf 286725) (lf 11543150603) (lf 286725) (lf 286725)) (node (lf 53330676293663) (lf 13691732026) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277897) (lf 891813892027105312) (lf 13356277897) (lf 13356277897)) (lf 974899)) (node (node (lf 1269899) (lf 102260219002891) (lf 1269899) (lf 1269899)) (node (lf 7046750217) (lf 8486511200076538052698) (lf 7046750217) (lf 7046750217)) (node (lf 16040714443) (lf 1071984267011932264) (lf 16040714443) (lf 16040714443)) (lf 3162371)) (node (node (lf 11879587985) (lf 16643981323) (lf 11879587985) (lf 11879587985)) (node (lf 105564995944592) (lf 8560036922513145774088) (lf 105564995944592) (lf 105564995944592)) (lf 122610245001371) (lf 3391797)) (node (node (lf 85231410240267290920763402) (lf 136347495350324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028256) (lf 999900281742016524) (lf 175926223028256) (lf 175926223028256)) (lf 128108474425509) (lf 3244383))) (node (node (node (lf 1204359) (lf 136350985674872) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 1116998268757901376) (lf 15100813469) (lf 15100813469)) (node (lf 15638143113) (lf 7969759143044550311974) (lf 15638143113) (lf 15638143113)) (lf 2040053)) (node (node (lf 7526974222789667537028) (lf 12885426187) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 136354877866086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 5839167571) (lf 3195149)) (node (node (lf 14161240211) (lf 10469670940) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 5682263784414951669772) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 53332690001999) (lf 3309887)) (node (node (lf 18143888236557) (lf 126450683002932) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545760) (lf 6272613642368306118676) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 108203214782563847118798886) (lf 3424627))) (node (node (node (lf 4630618117) (lf 119855827861556) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 15034056800) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 8560145025396877279270) (lf 981897982089117834) (lf 981897982089117834)) (lf 206716307046488)) (node (node (lf 1187975) (lf 15301926996) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 5903588682303826657288) (lf 1433647) (lf 1433647)) (lf 52232775720983) (lf 3211543)) (node (node (lf 10256632915856606773254) (lf 123156845822006) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 5682272791614206427148) (lf 105015911211163) (lf 105015911211163)) (lf 53332690018385) (lf 3260743)) (node (node (lf 121506840682637) (lf 12885426230) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624729795) (lf 828753600967917590) (lf 13624729795) (lf 13624729795)) (lf 9076870068535266394310) (lf 85771235328007))) (node (node (node (lf 188423) (lf 5637586955) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 1117015860944044116) (lf 6912598055) (lf 6912598055)) (node (lf 5436465227) (lf 8560262124484747264048) (lf 5436465227) (lf 5436465227)) (lf 17248936159)) (node (node (lf 2214731789) (lf 14630469643) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 6125057697579801018376) (lf 12819226795) (lf 12819226795)) (lf 1549304248956297302) (lf 3178785)) (node (node (lf 12416458901) (lf 136350985551958) (lf 12416458901) (lf 12416458901)) (node (lf 35738356211759) (lf 6125039685380314759180) (lf 35738356211759) (lf 35738356211759)) (lf 123709622460577) (lf 3490133)) (node (node (lf 6375596059) (lf 125358956036150) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 6494019610548032061466) (lf 125907840311429) (lf 125907840311429)) (lf 1957999) (lf 112160656121884)))) (node (node (node (node (lf 286731) (lf 102266124582923) (lf 286731) (lf 286731)) (node (lf 10625612834976808796176) (lf 1035930175722405946) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15638143175) (lf 7453232293481722200100) (lf 15638143175) (lf 15638143175)) (lf 1666396739890462770)) (node (node (lf 9887580933094851559428) (lf 12483354682) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7046832137) (lf 1117018066544164954) (lf 7046832137) (lf 7046832137)) (node (lf 8781650092566125297862) (lf 8560262142076933308496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3350935)) (node (node (lf 1204243) (lf 10469408796) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 7453277314084833198088) (lf 3557187603) (lf 3557187603)) (lf 999920078253801626) (lf 3522869)) (node (node (lf 120407194837147) (lf 12885426228) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 8781559983183671934988) (lf 106115691389105) (lf 106115691389105)) (lf 1099005867797004452) (lf 3408225))) (node (node (node (lf 1335435) (lf 9328574516) (lf 1335435) (lf 1335435)) (node (lf 12953329809) (lf 12885606464) (lf 12953329809) (lf 12953329809)) (node (lf 1044953874094915720) (lf 7674638259462424887334) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 8121147479)) (node (node (lf 253969) (lf 126457528508518) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 1103472077786349576) (lf 97318390292645) (lf 97318390292645)) (lf 5839151123) (lf 3162383)) (node (node (lf 46732801122323) (lf 10469687324) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503480342) (lf 6272559594774731063308) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 12913153249393756454942) (lf 3440961)) (node (node (lf 1279039888305635340) (lf 14630469684) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1597507) (lf 6125057704176870785044) (lf 1597507) (lf 1597507)) (lf 128108608643239) (lf 3252619))) (node (node (node (lf 9463472261) (lf 425991) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 136354744336504) (lf 12013854883) (lf 12013854883)) (node (lf 121509793849541) (lf 7674755353052736733222) (lf 121509793849541) (lf 121509793849541)) (lf 9445854497302812229816)) (node (node (lf 1302667) (lf 136347495596043) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 7674512142180183867400) (lf 7449485359) (lf 7449485359)) (lf 52232641372183) (lf 3326231)) (node (node (lf 86871553228934) (lf 112162669690938) (lf 86871553228934) (lf 86871553228934)) (node (lf 855787295844155546) (lf 6051225687487578062860) (lf 855787295844155546) (lf 855787295844155546)) (lf 1585320401457315920) (lf 3195211)) (node (node (lf 8117288054694580748428) (lf 119852807913526) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235375299) (lf 999900282413105174) (lf 15235375299) (lf 15235375299)) (lf 9076870068535266164902) (lf 102263641554955))) (node (node (node (lf 1237127) (lf 119852807667723) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 16643981396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 1044939579503476798) (lf 5302214727) (lf 5302214727)) (lf 16577716415)) (node (node (lf 3288473609) (lf 1117015861950873696) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 7453223270889304653832) (lf 16040583343) (lf 16040583343)) (lf 16711950553) (lf 3326241)) (node (node (lf 12416458889) (lf 1035951071141085280) (lf 12416458889) (lf 12416458889)) (node (lf 11732417495893667069982) (lf 7231844329804901122060) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 9445746397716005191840) (lf 3424599)) (node (node (lf 10805829787) (lf 1035951066443415606) (lf 10805829787) (lf 10805829787)) (node (lf 56630687948871) (lf 7674611231267590848538) (lf 56630687948871) (lf 56630687948871)) (lf 16040911055) (lf 85770967367708)))) (node (node (node (node (lf 548899) (lf 11543412747) (lf 548899) (lf 548899)) (node (lf 10805829789) (lf 8486484160886587736122) (lf 10805829789) (lf 10805829789)) (node (lf 15638077637) (lf 828759099465662500) (lf 15638077637) (lf 15638077637)) (lf 2007219)) (node (node (lf 95118293082253) (lf 112163071459335) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 1035953273654001760) (lf 1400875) (lf 1400875)) (lf 14027448525) (lf 3547567)) (node (node (lf 10134659219) (lf 1116978477548355612) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 855785093397463048) (lf 12550824083) (lf 12550824083)) (lf 14832853197) (lf 3359035)) (node (node (lf 102815008776339) (lf 5772050484) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557171377) (lf 6051225691885624573972) (lf 106115557171377) (lf 106115557171377)) (lf 61029942616135) (lf 3539297))) (node (node (node (lf 1597603) (lf 105562176487476) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624773776) (lf 1117018064799334464) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1486230763019452426) (lf 882806693175001126) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 7986667575)) (node (node (lf 385035) (lf 136353133035531) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 1103486371437723656) (lf 97318390243469) (lf 97318390243469)) (lf 14698569875) (lf 3293455)) (node (node (lf 10182981046450943836164) (lf 9150566931048665137180) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576050203) (lf 7231790286609372577804) (lf 34638576050203) (lf 34638576050203)) (lf 15101321435) (lf 3178821)) (node (node (lf 103914654638235) (lf 15435874356) (lf 103914654638235) (lf 103914654638235)) (node (lf 6644342851) (lf 7305658332095684329492) (lf 6644342851) (lf 6644342851)) (lf 135805324288199) (lf 3449251))) (node (node (node (lf 11074117765) (lf 136348502523956) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 704596) (lf 1351717) (lf 1351717)) (node (lf 121510062301325) (lf 8560262118987189125158) (lf 121510062301325) (lf 121510062301325)) (lf 2105565)) (node (node (lf 1433735) (lf 123154631229526) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 828744803935240200) (lf 4228243495) (lf 4228243495)) (lf 1777753) (lf 3277083)) (node (node (lf 14563860629) (lf 123158993928288) (lf 14563860629) (lf 14563860629)) (node (lf 12685107373) (lf 828747003226963980) (lf 12685107373) (lf 12685107373)) (lf 123710025212113) (lf 3178833)) (node (node (lf 8117414157133615890572) (lf 136347495596086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 178125514752004) (lf 6272613645666841002010) (lf 178125514752004) (lf 178125514752004)) (lf 860263) (lf 94568470110236))) (node (node (node (lf 1188959098322862084) (lf 126453166161974) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 126455045701766) (lf 1035951066443415638) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449731143) (lf 999907981276201030) (lf 7449731143) (lf 7449731143)) (lf 140753998954686)) (node (node (lf 5436219409) (lf 1867911) (lf 5436219409) (lf 5436219409)) (node (lf 4362477615) (lf 6494001586253917896712) (lf 4362477615) (lf 4362477615)) (lf 1558297154224275530) (lf 3309863)) (node (node (lf 828750302433935496) (lf 1867948) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953575599) (lf 828753600296828940) (lf 12953575599) (lf 12953575599)) (lf 1859683) (lf 3227993)) (node (node (lf 10671579287) (lf 1867830) (lf 10671579287) (lf 10671579287)) (node (lf 12027736550504854511622) (lf 1044936278955327514) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7449944113) (lf 1008892084880637963)))) (node (node (node (node (lf 1204357) (lf 123156845821963) (lf 1204357) (lf 1204357)) (node (lf 15100813471) (lf 136351925076026) (lf 15100813471) (lf 15100813471)) (node (lf 15637979273) (lf 8560081973902582349860) (lf 15637979273) (lf 15637979273)) (lf 1859795)) (node (node (lf 112710479093893) (lf 1008911878707740736) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994520702000933650442) (lf 9150621011627589025888) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 14027432081) (lf 3227913)) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (node (lf 1387137825643986964) (lf 1071957875511640072) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14832738461) (lf 3522875)) (node (node (lf 8043618172539944263818) (lf 136347495596084) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197695665) (lf 7010456383720266088468) (lf 141300197695665) (lf 141300197695665)) (lf 56631493189671) (lf 3457393))) (node (node (node (lf 2483101701) (lf 9060384820) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 126457528238166) (lf 2886000675) (lf 2886000675)) (node (lf 120410416439491) (lf 972878685722574886) (lf 120410416439491) (lf 120410416439491)) (lf 2039929)) (node (node (lf 647199) (lf 119855827861588) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 1103473179177041956) (lf 792728653582860428) (lf 792728653582860428)) (lf 1531272257522515988) (lf 3227925)) (node (node (lf 1237015) (lf 15302098972) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 7969660049559096819724) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 14967070927) (lf 3342661)) (node (node (lf 103914386186381) (lf 981886979388424246) (lf 103914386186381) (lf 103914386186381)) (node (lf 13356277955) (lf 828747003898052630) (lf 13356277955) (lf 13356277955)) (lf 131407143526567) (lf 3187075))) (node (node (node (lf 13221798021) (lf 105562176487478) (lf 13221798021) (lf 13221798021)) (node (lf 94569074278532) (lf 1117012562409111636) (lf 94569074278532) (lf 94569074278532)) (node (lf 990906280989769868) (lf 1044936280029069354) (lf 990906280989769868) (lf 990906280989769868)) (lf 1810621)) (node (node (lf 1695919) (lf 136348502523990) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 6051252706886319079432) (lf 11879702695) (lf 11879702695)) (lf 66526963769429) (lf 3391773)) (node (node (lf 12416376969) (lf 1409108) (lf 12416376969) (lf 12416376969)) (node (lf 12684992669) (lf 7969687071156861091852) (lf 12684992669) (lf 12684992669)) (lf 123710025179297) (lf 3342673)) (node (node (lf 4228128799) (lf 126450683002934) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 7969714100451206758426) (lf 125907840311491) (lf 125907840311491)) (lf 15638257893) (lf 837755301658050588))) (node (node (node (lf 221195) (lf 1138742) (lf 221195) (lf 221195)) (node (lf 2617548809) (lf 15435874390) (lf 2617548809) (lf 2617548809)) (node (lf 14966989007) (lf 999913478834339920) (lf 14966989007) (lf 14966989007)) (lf 2105537)) (node (node (lf 14026940557) (lf 15435874315) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 7453232278088559411208) (lf 864788446912544912) (lf 864788446912544912)) (lf 122610379350171) (lf 3195179)) (node (node (lf 972878685320429704) (lf 5771804724) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 864796144299262110) (lf 855785093665898508) (lf 864796144299262110) (lf 864796144299262110)) (lf 15369789635) (lf 3440987)) (node (node (lf 14966579351) (lf 16643981366) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 828753601639006240) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 663601) (lf 10469212171))))))
set_option maxRecDepth 524288 in
private def p28041 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c46b14cf9811233e2679c08919e533ae3138cea8ca7189c3294cbf8c4e32fa660c62719811106045844081530214054458f8c52163a221c08b088509de038827684eb01c413a42ad81120ab2153c089054d0aa604482a8994f0224653464b8c4e192a0a7c06f029d029e04280a6814b0214052458d8c5216322c9c6290b25164631485908c9b189c32646518c4e1942327c6270c9d32860438ca0833b021c0ce419b810e066a13dc07104f5375633e86609ba70bbc6ab4d818dd6083a0e7c07f022606940c341cd839e197c0e64d7783ca01a41928d80998b158c662429f80fe0a7a1ffc07307fd1b5e3648722853f062c36b829e8e4f0d5c1a746d79aee1b5a1d5c78b0e4d0e8e1d5865907451d5639487548da31efc368427380e200cc1394dd1806a0fa26e7c08703f6370a3cfc0710f3d373616f83029b9707c40704dc9848a098a654c08919511ad62a2821481871ad40614dc789da15d26e2c10b08fa03826e1c10b1b8311fc0704d479a8e024a6dfc2e306091b063cd86c09b7b0e0c1074dbb810235426dcc7410d351a3e03280830d1e36726dbc6d30e8536d6276856a9af335e410a4db3877210e26d8c10b1b5936be3a1874f8f821d3a6d6c08905ba0382222c08b088936660328d989b5701946d54d3b818634ec0a44dab80ee00241f844478116111a6d4c07105be03826d3cd530429368e0f2807f1b45369606f83029b4704541928d5084f301c413c4da18076024a6cfc0cd06093676233806507720fca6cdc06507e5366600480768d731ae40614d9780ca05226cac1170279364e34f875a9b23036c06a82728d5f1abc06147a58f861e943074d8f80ca010403b4d8d87020c12392c79b0e491bd606186f50429349e00c80c31a4e1a22381c78b0e0534ae0448d2a8e771ebc39d4d8b848e0b023a5c7290e9536261c783049a8f351c06146b18d62030a694c337018634a40c34d87807a019407681a500ee1af409a4d859ace0e22047c06501ca023c03b8d838d3e1aa26c0c115028d0a6619b82989aff12b429284f89abf01c46af4d7581b635d26bec081053135ee083839d1ad91c663e187189af31b243754d778f361c026bac0c9060935ce07e8d649ae3041c1824d6f8ebe1ca43564d6d85be0c126b5c1311449353604280fd056e35326b4c2330ae9359e3da872e9acb0adc1814d6385be09ca37dc7a10df5358609889d482ab05540a883a68d2b1a543b34d5f85be1e7a6aecced0aa1247648e813114151df63e1877c9ab70be41c247b58f6e1ed235bc6b701851d8e3e187628e2f0c2c18e4699870a1a6438b4d5986160c6a68dc0fb1a351af635e87c10d39355e24080e09a8b03e46a24d0b8616342a37ec7bf0df9355611f85a304dd1bce3d786f29aa71bac34fc7af0d3d354603380c31a760532685c31b1a160cea6a7c7c50e2d1a9e3e086a69a9b015c05246ff8f821bfa6a5c22d075935260ed81a7018602446a3c6af0f7e1a926a2c085009e0292347c74b01861a3c35c46b38d66030a3a2c7af0e891bde37b878b0e91350e1dc84cf07f1350608a8d389a7f022c69ec47b01c134e669c80c28d931ebc3644d3b8d921ebc3594d398d6a33540a34d1b810a070c68d46c58f7e1b1268ec0c31a3a1a6a69bc2eb1a6b01c41394d338f361b5a698c7410dcd34be0f181469a5b177c13146d38f821b4a695c24705591d063df87409a531b4c693c7c10d61349637382108deb3474373419f810e067a365c6cb0f361bd2691c6c50f7e1a6a690c6e91a3f1f0435e42ab81120aaa666c08b19991a3634686f685570b9c15541a1810e047c0d04d1d8f7e1aba68dc0550149346603882eb0f3f091413946938d261e7a68bc023006e097a38ac08703411a5e34b87149a17342c38b4d15849e09443124cf786ba147c67b46958d2a1eea689c09908c534463d987078f861c1a348c7b50d221cbc1c2472b849600e234cc6990e55343e39587118f8a1c42686c20b070d342e3e287049a130c2413483288f4f1e9c3074d078dc21d963db87648ef71dec3e286dc9a0b18e433a4d038f8a1dea680c77b0f8a1ec267fc60f0efe1edc3d3476b8f8a1daa67ec34d069e0c541544cfb8dc21c263db870899f3095417482a899ef08a404c81d299eb0d743304cf385ce0a9a259c4a909660f5400c87370f7e1a1a678c64119df153c676c7b50f6e1e42675c67b0c9933a61a683510112091c17382a899cf12246614ce586ea0d32658c3c71961338e0458483078e111a329c6810ca533861ab835099bf032406685428e431efc3904cdd8cfe336e1ad866099b30024002800108d2132c1f8814919af1d1c66ac79b0d95334e2d685b70c4933460ff814e999f034c06c8038849709241258624999b12142234ccb80e6192c31d83fe999312340704cc7823a12e2662c47f198707d42a14cc18d06194a65fc63b0ca132f601a813c8f071efc3c14cbb8a36118a65cc0c701aa08da65bc6270c72193a65ac0db046d32ce083839d060932c60458483088115a62b485650cc115862b085570cc132be04583c1089211ec2204cad8a3e0d7c3304cab8a3e1982654c2e90555329e12682a6994b185428d86609947126c25180e09943049c0ce4c9f8c3e186c2e685c705da09ca64ec6310c89326e1888363067109ee12682e504f532662928c97895a13da64ac2690521) (q (ReplayFast.packedGroup 6 0x2e5625484be97272e4c59281a717293b7625f831d1db71c3c3b44ed986ba3b2e042808905852ef6765832517262ef40d58b469daf033c016814e8b5716ac3124ecb810a021c5ea8b9903562d4200ec35b010a0074044802f19ba38ec1614b9b810a02240438b5317ae06ac5cd4bdb858203440628304973f007401782628d2f1a5c32141558cbe195c0aa4b6d810a021c5b68b9e975718c476b4b6d9d962eac0d48b6c973f2e7c5ed4ecd8e1e3b3276bc32b0c8a1a5e34b87bc9dab00b400e813c9da700ec6c1c0771b061e62768c695097d3b3e32f83ac9d9b1ef43214b9f973e06ac5ac4ecb834a069c59a4b7583522dd2764cd8f1a46051a12ac25304aa189232ac6590caa0c54312825506a13b1e04082c90d6d3b1612282749d8739f41af80a69d8311cc1dc85a307f13afe08a8d3a9d7b0a3c6214ebb85ae07b43594eb98a8e14c275bc0fd056202a275ac1071d6707cc0704eb1873a0c02757c1071d5b07d40704eab83e60b841c9837e9d5312a427c4b8f971e0fc2197c10901f62cf2193c3270c0e0cba753c4f508713a962e282749d4734cc35580909d43078c08a81869b67012c6d94e9f81120b9c0704e9d8976138a35ec4bb0d7a01da74dc111022a2c9a35ec6bd026d15662ac81c7046d3a6609287149a77019c69d4e9780be3a562c582629d2719f43394e9185fa0d6c04d82c09d1f0b2411e829a9d1b11dc2cb83f29d1707dc744c11f029d3a1e0fc834705ce0dfa183c0fd01510c0618380cb06011cbe384872e9d0b147c05181d69d07129c26c84be9d031a0c3304e7f8662193a73ec0ff015139ee184870f063539e60ca81d48e371c6c38487169cef136c73784be9ce714647394e758f1e153a739c1950a1939c62c080389cdf1d9c3dd86449cdb0f842314e6b8f661912734c5810afe00e2733c4df097e12f409583d303ae118c10184910aa5399630d850a9cc70d5c3304e618c8a397e6b38386843708ac10d80e0836304c40d84e5d86c20e1a72dcd4f0db90cfe185833e9cb3091c1544e578cde0d3272ac07f00fa394e10581ae9ca335fc3bf87b50c89393e25484fa9c9b020c23986ae9c97021407d80e09c93007c12f4cf78a3e33dc1ae80e1010a074a723c5170a211e8e2d3878d0f45391602c80a69c87016c1314dfb821237ea720c6a70e8537060fa81091b8138fe03384cf0f5a335c0a64e3d835602421b5c2cd07060daa71dc62904c538e628e81d69c6f01041f98b8f9b7201da5c6cb8f0b462e3271ac5150a36067400f80a69c67013c0534e3185c612042f94e2f810e14ec29b80e1004e0672716c1f7023e066a650c505194115ce276856d8ae6195c2b64de9812237a41084e2b9982194c11b4e2983d20c940a34e27823207bc0d9819a9c4b03ac02380929c47066c0cf81270a15388608583029c3f13cc2a145c1806a046c08e83ff0b7b16f42e0862487930f2c1e486249a5302041698d2888af115c0e380a69c3b0b841c78e148ad3071c2b483a187420e6c3304569838a15a4182830701be028c25242b9857207246a24ccb99961b5270dc03b011d386666a8e178d4201da70ac10b0609384e23586ae9c2301bc0fe80e09c1f0e5c3304e0d8076382e03b8d830121382601d80769c0f001403b4d0f9a1e0e12702c1fd05c20e3c1bf4e0385c60c0a700c42702f5372e0378dca9bff0b846b84dfd85aa1aca6fdc563046d37e601f80769bef08041bf4df5871e0b84182437386e603826f9c2e10402370a6f8c201199137be2a684949bdb0ec41f84deb822e053a6e9c1fd00de374a6f4c6a70dd1379e00b83f09bcb12241ff4cc985de33226f1c6bf0d5137866c984949bbf0c2c19c4ddd819603241bf4ddb8a9a08426ecc5b307fd0aee15d86609baf03fc0e58457014d342e68581349b8b133c0a64d258d5e34926d9c4bb026d368e0d1813c9b430efc1ff4d9b8052097a6cbc33506fd361e2ca83fe9aab11f41ff4d49891603826a3c7570929350e1078cd18dd6332e34f80768ee3134c3b887a8997b1a6c03b43c581fe115405443c3878a0f0c3124cb783ce1aba3e2c67b196d1f0e0118cbc8f8301f46a344b381ce3522258c4b109651a3e237868e8533020414c47bf81e21252299c0831b6511e623c85328f6f0b5c6d147af80d635523d6c4711a851eae0898d86811f01f404747a78c4e332a3d0c0731b891e760ee8d968f3711a46cd479980fa36823cac06f19a101de0328076830f01fc0c3409380fa024a14dc0810535062603f8188831701fc0c543f580d60fd21f9c06b07e510de041843687e301ac1f843f980d60fe21fbc06b07ed09be034826e829b019c0a6414980ce05220a5c0670295051e0338146812301f4048409580fa025221cc08308710a76040829c8eef1edc3d3476f8f6e1dba36fc7c30dbd00663d780188e9b1ebc3bb46bf8f5e1afa357c7bf0d5d1a1e3df86868e6b1efc3a647338e6a1cca38fc7350e3d1c3e39a870e8dcb1cd437247938f2a1e4a3b8c7950ee11d9e3ca87668dc71e54371478d8f421e62345c7c50d151ca6394878c8ebf1ca43af473f8e521cfa3c5c78b0f391e263cd87888ef31e6c3bc46ed8f361bb2344c7c10d111ce63e087388c1f1eb430747a98f56183a3d1c7a90c1d1a2e3d1860e80331a2c00c46898d120062343c687003134be08a80671a5d073e0ed81ce9ac7) (ReplayFast.packedGroup 6 0x1ebe16a87ae8f5b01ac3d64f738a323dca130c05f04c13ca62338f289eef07ec7a54f4180863d0278dc51f1e353dd61718cb29b9b040c6e64ec381fe3b0a6fdc1f51bf5115e07d84568f3303943cc4ce586aa339276bc1fb1dad3c9e33d8f26994307ec6504dd780aa375a682c67b1a09329e1728ca69ee706542874f71832a14343118350983701fc040833e961f123417480e095df2c3c577828318352c3e13e827f161d3dbe24386729edb393c4654f6b8c3a0d2a7b4c5d50c852136116884c9ecf0b7c13c4f658066007c1314f63873a08da7b0c24504ed0fd61d883f49ebf37ac0c04f5d890e0ba42f94bbd847e2ef25efc67d0ced2dd602d813c96bf2d7c5ba8bde9eb7040c1824f5986a20abc6744ed7824e3b5a664c06d01f23322719c0f91c650986157858b048e09827abc58500713ca61d98438981b30341418f28946716d413c4a27809a0f5a511ca271446136c5194a2789b213745134f55844a0d7433f83a691ab01fc08a81e31a4d230e46a88c309ba22e246ac4df09b623527a9c51f03ad3d460da80a6897b12a425e4f4f85f208527a6c55b1c3d3d2e283819c9e93097c2c84ec79afa1c0c7634b5f835606945af4f31899e3cc47a24f478ace05f27a2c1eb1b37133c0a442b5856a366a0e2c1c50cc11fce28f87f29b37006c6cd4f4183563d027a1c081047e1a227a0c0e701213cfe35f86d49bc7010c0738de29e7b14b439486ce9e771d1c3c485309e732cb479bc28316613cd61418289175d3cce13f8bb09c1f3be41cfc39f1c1d3cc636787290a613cbe31786449a23190c688831c9e5b315c1418c669e57009c00d813c9e5309fc60c4b0d84fa2c32793c6390c953c960ee82149003200438b42438f661c1c41a4241848609043454f238c7a1742790c7470e8a3354359800d02912c562be858e960f2c545834f1f9006082c45444b380fe12ca78ec74f0de1173e38383208b97173c30c85ca9bc706ac6f14f1b8146118a75fc1e31d7d3c6609e81769e2f1ecc56ec70706352b165628ac703522b72562c1ab034a2b126f1c0911bc604da675c63919d53c5610181769df70d6477d4f0d808201dc720c3d70e721a7244fc4f1113d304e7208090913f227c3e28639066219ec609864a9e17129c25e4c1381ae031c038806d003600a42f1826318262c0c579827d1e15304e06b80c700e2006c01482631e2a304c1448f0c9e2b035c063827f05060c1460e489f913e3c4e19887c49c6f0be41c44bc189962f02617c3b11c6d303660682891855227e44f86390cf6192c2f188c6982301c40368b0118220a24617489f8c7219ec3258f130bc6035c06383051e2a0be444f84d911393c56039807100de30ac5e284cb11b13c4e2f185e110e609a447a4f1184d2212a787c27d04fe2c4a784cb031e12304a786c30518613c2e1828b129e130a246184f07919209a44324f058e720f52780c3311e013c0e2f182629e0313c43e24eff91b609a44344efd84de1b2c0a64b1584fa2c52742c35f1d093bee28c819503a13be606b80c706093bde1ba8ef586aa0ea2779c5190cc13bc676d87169ddf0a0c13f8c169ddb01cc0388eeb8afa17326d5c6a10e8e36aa1b5c1df06d53ba61ab834c9dcf14640eb4ee588ce10e41ea8ee38e761d42762c5bb1d893b762288ed98782110276bc5050e293b5668a8d349ba30d646554d5589ea062a67bc1e3022a053266dc3cf0c4932562838cb0977b0b441374ba98246053a5cec05b0b212e6e11a84a10ae12e4e1af81d31c72046438a4b6d890e0f3c2214b69843621325a4c1830675240e037806d046605e2459c07104ea00bc07041af8ef606ba448c3550cc1222e31e8672911318b432048778d0a336a303c42f1aaa10ca302c6050c0e3b72426c51d0ae120be0f98e9e904315f4410481986be028c16043e587ba0f9401c4683803e3742326c0250c9a206431c864d8c9a2244412835b010a022416082c305e2095c48488770c861ecc3dc87070df635644178c95109919362ed864d0ba600942eb890309e23302326c63d0bb600942e989090d06193242ec76b09a920862ef858c903700bc69a48198d0613c4327480d893a15d23d4c7a90ece12f2404c51f08bd1f5e2a18678863f2ea45ce81a71665034628a8b9a804b3b5c1988909063e009440680d1062218c440c87d71012136c40d4809901220760988811863a200638787bd0c890346406863106ba3b7c410881909be19143d98763044a021404381d3039a14640958b951039009643f881101a200bc69a839d071e02140438025039a217440040259daa034c06880cf004a021c67b88b290bb2da45b68337177920461ad87e3810a0224160431f9022222476b83311212217418f87e306b618c40688085011200bc0438d350bb63b843dc86fb1116095c16082f1071e0e741488b6d177a0c945c981a503522d22445c35b1d952226198890910ba204418f8ed4906b0c2418e431f9dbe3b6444582571dc604ac41a8309063e1c3c3de88889dc70d6c0428089010e07341ce82c09dbf0d7404280871dbd222664e84dd11112d665d181a716552d1e5a38b51064a2d625dec085010e2ef45b648778c6218b443b4ba78f661c1c6ac4b9b8116021c29b850e96d302245cd8b69034e06a45d34b69973602140448b2f034a2da2770c5db0c853b7e28e822d03a5))) (q (q (ReplayFast.packedGroup 6 0x310a832c1d703aa085c38a506381462022830c2270ad92c2e6148eef16150f0e18c83c29f9f14747e7505f82360474312505d89e2192a82dc3b31e1939b628f8e6c86e70dcc61482871615416628f8460a0af09a454f50558436038404b8b9286e70a141478af886e30dc41b9505386be025c17e82c0a0a312d4221504f803600ac036807307d210ba826c56b0aea14ec10d504b85d20d3a822c49d2089412631d868109d6411e2f0864a901b1a04275880c9cff1a042778e7e86fb0d641be818d0699411633e851d09d6089c2ba4ffd893a371a7d2c4a91ff93d5e1bd8fa506951286250849901c1160e2c18f5692b7137426f895a90bb21743d84e5189ba39424ecc62f0c622762821cd6f09293aa66818ea89d8f0b247634e6b8c6239aa820c76b0f61405e80b8704a07f401c07050378cf63e1c81b85428eef0c2431b8776a07b0ba4682503b8cf6189c6e8503984d2169a81bc67b1a0a12347c35035890a150a24fc48719b6111a24bc497093d35260398d48a027404c754435186a225da819c5250aa140c61e483fea05f0bb476a502d8bc63c9a728c62f1ca140ae2e98ffaa053037c17487d6a04f12342a147d78cfe1f5a812c4850889408e68f8742a02f340c27c50138efe1d9425e435186a240262f18ffb89e23c9a7fac033006e12e27e6c5df0b9133f61ba8cfc9f571214221435186a225627c9c24720253dce3438f498e6e0f5a737c5230ced33be184832a973b18c473784bc905f33bc32246698a3e027c7c943e78a3e008c04f83e708c51956184863106510d467fa851f06b20d440ca882f0cd20d341a786230c420c5c04485110caa027c1f38b9d03a920be4178f7286a30f841a84d1b80da01bc0be4ce9862a0d2a1a8cff50cfe3d24674851f1f9a116c037806d00523d24231833306b2402468d81b502fa0d442108ffa99d33fd428f835908c633a4042809f0c3a19947d5834aa0130d640bf8177084206e42c6862106a133a628f846319d2021404f9009202d3eae7d580d7054a405a674c3590c3e188c25c8591032233a27a4c037004615fc7a45021888a407e24284871f1540761a6834f01120c5280dc08701120d3a80cc48d1985405e1ac8315007206441a84315862a0c5c01c4cfd869e0d34044861d19f93f7e7ef900ca02b0dd41d3446388c61182809c2dd055133f633f837519fa0d3c7d2c2e90ce919560ca83591fea10f433186690caa3e9467e501181be150a67cc34b19f21892807c1371a420842806c67f06ea19da805c3c10885402631483150b02189273ac5251cea32626a0c0671a81401e11483a89feb18a46e84cbf89e232fa7c5c67b1fe939c61aa8f8b0cfe39c2802c0550149400e2c2862486a30d441a682e705513ece1058fb2a00335743224fff89ba295a7d5cfab05513ff6256895a8d231a443214ff785e23fda53fc62d0c5e29fa689c51f1a253f667ec86409f5716047d54e6b86121e947354ff981f60292738c3751ed539761018e5c94c3164c2c783e71ce1294e5298a60905f0d6428b843b032a3dc4286861f0c4633a41a6859105ce114415481d31ff200a44174f9d9f3a3a0a7ddcfbb10693fee310858c9e2f3c5c64e4ff98132088c0e9472f8e5e0c827fbc20307113fd631c86729fe73c2c4d44ff186120c6a7b8c51906b23dc266dc3cd19b529d626d84df14e93fbe24380e09fdb186c2864feb89be3fa60988fbc9fcf015c053492389ba248a7f2c2f105793f8e26f8fbc945311ec2b54a23944628a27dec6051f79268e26d89a29fc303fc0534fdf8c3a33927eec47b08853e6e0988f9a9ed73dac33b492b89b624aa7edc33302ed3c5e1848f169a0f341c7414fd98f661df464c45cf8b9e1912231c44708f6118a676c55119da1902680cd0109f53f5e01a84469d030d6c7404fd58cf63e1a7e9c033006a0ab406f84469f8b036c06e8fc49ceb1df473a4fd183060cfa24fc49f01c13f360158fcc9f9f189c34086609b0b36143224a5389ba294a7e6c0d9088d399e28f87b30f761d8c3c98e669f9719fc3394fc98c7a15f42e84fc7890e0ba47e2c2ad006e111a53cc4db14f13f0e2ea88889f830f844104fbf83ee047c0ce4fbd8c8a3e063d987070ec63e027ddcedb097d3e2e1ba8f8a9f7312742b545cf8b9e1eca7dac13104163ed27dbc1311f6b20d439783889f670e246b3cd670c853e862538fa09f63008c1314faf8c22198273bc4a71ced3d7e7af817e9f1719fc7c54e818c4e3a027d6cced0c8d3eae12385909f5304c47414fa78bc217227d2c0d700713e8e275856a9f4304c473b4f9f87c2164273bc62f1ced0f8e1f184628487090c64e4f9d8ed23e6e38788349f330f9c12e85909f2f07bc0704f958e1220d27c9c3e708c53e4626f84d911bd3e3e16e83049f1b082c0d64f8b8cf219dc31e8f5c9f13032c06482ad0066066a7c3c6390ced3e1608c813c9f0707bc11b4f81897e183418e49ab89be13644d54b938a3a2e4a6f4c0e71bd134a60f28d289b5703c46d54ee587663b9275dc0691d753dfe07682109d7311ac75c4e3f83d638fa717c1fb1c5d170624585c08d1f03c43474f63820e3d8a664c08519913df602280929e8701a47a14d5583ce35527bdc0eb012115660fa85589d6b0b8475a4e358a3a38d2706c0eb1c190a6616982989ef311cc21c453388de14ca23cc1ed08f1) (ReplayFast.packedGroup 6 0x19143dd87930c7e01bc036884310d20c2440883bd82560c9e2a882031fb5090638c833a80930ef419389050c2223b406c80d50cfe230c02485430cde144c2ce862b0c8a1eec3c987b30e0e1844063801b0b4e145c66e80a50ffa154443d82411069169e32287bb0f26031c00d80a70aa2218c184881104821f9a2cec4ff2001144e308835d0cfe3bca024c62b120a23b4193863d118619143d987190cfe0ef430d85a70092144c28c850d03063afc33c83610676223a289c0490c5619143dd87930c36035406380270036066c28685130cbe145c2a880a7040618ac31e86450f661d8c34b88690b3a1f6c40e88648d2f0c24013801b027a19fc037806d1e2e204412b81770d2e0b14161838f1eba19e234bc81502621f4a195c1851afd0906038806f034a06ac5a340498c5618f432287bb0f261ec438887b30d2e0d842a7855101ea1f3c43d876b0e221df438c870700c60c24194832b04d2236c44684ad193235fc38b8d591bbe134c12083b908de012416888d48f9f21b468488e48d2f19fc33c863d1d7d169e33f863d06ea3c421dec32711da241434b83bd0c5618f426e86450f661d8c38385250a4618642d388e50f9e22346ac88c904ae3c2c1e9859111e91f3e31e88750c3639cc3fd88c90c1b04c441a45a78c5618f426e86450f721e343d98707099e149433f81eb0a46186403980710b4e18344428d5904ae231c78385910b1e106c625460d8cfe0dd433c85e70c7a18ac783860c8b5339c428545a78ec6137474181310b4e16a23e4c7c9183639cc3e745a98c2221b460087da8b4f0e0403980710b4e09a45db8c4a8b4f09a47c343bd8cfe18f431588690612230c32287b30f721ec43b1878d0e2222e443488db03d6148c77f85d906520d8433c85e70b52169c23a8609077a12fc1f88cd720e90cee185833a8d2f0c9c482862b0c7a2bec43488db06123bfc2ec869706592bee33f863d0a460c9c476890509ba2bec43a830917560d84788cebf0cf12bee476890509ba0c9c31586450f621c4443d830904d20cb22cec61b0616216c73987db1f522192193c84311da167448285230cfe137431586450f721ec43c6871115f63c44415863d109618ac19683270c160d8433c85e70bb2169a57dc62b0c7a212c4158523099e09a426e86450f621c443dc878d15f60d841ba883116130c441944afb8cfe19e42f3860d8bb216a22cec90511da210c26e862b0b3a3cbc3d8883f0ed6129c269459d91da2414788882b0c7a212c42184dd0c5601c403686450f621c443b5860d09aa4164582866b0cde2c2457d859d06461a2a306c60d099a0cb282cc62b120a23b442184dd0c7a212c41586450f621dac1f687cb00c613540a1883f09ba1ecc3d887bb0ec61e4c7858551008203b403b869b0d0e0c4c2bd868a9e2320ac31e8f10a02b16546174c0186ba3bca5dbc07300da01c457e816d02e62edc60081310266350e0768d42920b18e4482500181aa009c448866106ba066a7d1c4df20013e1e03980711872133c6204f7d95f2168c58c4ed19da21902790c31106c60ca275fc0d901ae17ca477c8c3119a13644774dab88d236aa730c67f2029371e0519058901b146c406484d8d0a2132664c201199103a60748f7c8ab303ec2ac47618cf61d8269cc0671a7115a607f8568971f019c790479d9b5633543ce8015000a2e3a4fdc07f1d7d271e029872a90ff0bf417d80e090fb19f428a909290f30dd41d482fd19f91d8631c867305de3e1a397c63d0be219d2327c4ad030a13e2187c30f093a27222fece310cf113de0988716861f17f433e8dc7130a147448a89d50262193c4f0851513d212b425f87690e1e0c74186830f06421d843b58d030c0a17f443e88790ae6148c27c84f709a613541dc8d2f0d8e0964344464f8bfa19f426b909b0ae917f633e887f10f6426c4fd85fd0ce62f7c0f982ef0c9e27fc7d181091aad193e4fd85fd17be07cc33e867305de08cc4e383612136080c43f887b0462038424085ef0ad6135c73045fd8c9e27fc4f0862f0a6e27a425685232136080c33e8233138e1cbc2fe84f9030a270c4fb894b0c52398a2fec77f0f021ed439986430bfa0e22327c64f0466271a67dccfb0e2d427633a82e91eae0d3c092819c8e5f089c48a464f8a6e27a433e855f13f6193c31389e1095a14ec29e85232136080c11389150e5e34141b083870e5a1df427c81851296398c4e1472f93aa21fc43d90970e5e08c4070472f922a080c176816702de261409882f9159a2ecc1c4827f0e5d398653f8e6093f718e44ff863d13f618ac308909b0cfa175432187b30e0e252c330835f1cc624544e189851ac3358438b4e5f9cbe190a84dc51b1391426621d850aa12f0b8c757509586f20ddc07050938a6e15c280ac355202942461058550a11f0b1416182fb05594236157834ea11702140458460a113021c0458510a10f186c30e8128a10b03e405445c38b861892841c35d045a38e2840c58104b6163a83fc1930276075283ec25f161541de0459076a0f708041a64f7b808e3dea83cc1f90e2939260198e48a0ef0f0401c507582220522839c2e7055941c617582749e5b3cb4591506f899e3afa836c18f0a193bbe01e807696172c2c5758eef18150f1602c83c4a0d307fc0bf4b0ba0d22c2a835c2ed04e941a6144827d15f1419e58e8c610506)) (q (ReplayFast.packedGroup 6 0x13f45a448c58802163245ec8bd09b6137c46b48bd917a13744624ba1894e136c25f435381160224043834f06a6197c311851096bf2d7c5d049098bb624225d1c03107fd2e5e30e86210b8d2426815890896b32d645cb4b6596ca2f4c0d48ba298130a1c147828d181140fe1f0908a96cf06a45b350398c724172809c1a70421403e3a283f2a00702240438db68e4f022404387269b6f0d541a747ad8f5a36dc6aa5001806e00d418c4fe58c7a400a788c35f1e213f7e1ab8fdf054633a27efc039033240727edc43b0a6a142a7c6c2b11a893e1e2838cc29e5718c47668ff09e43105c2ba4f1f8e821dca788c87f207d36e66dc859e9e0f08b42b74eff8a8a1292771c7410e6d3afe22a8e44982703ac609859e9cf703c46c74e5f8c62397a737c8c311bd39b609f817c9caf08c42ba43bd80960ef26edc635207137166218bd1064a31ba6bcc1f503de3f7a69ec1191eed140e1b18c9b070a0a5c7f243cd879a140c2234c3386ea0e9260fc48d212d2c260fd907a960f09a45844af5983e2c1c57a4c1f98660a0c13f8c1e986730541448c3295b30194033806b15b1349e2a582129a2b019407782c9018533c601b802f005200841ac8ce8999718bc2928cf0997304440ee900e991b197c1604c8b9dc60f5a644c04f21092e7626f8b9c97b318c47704b5799122f645ab411d823204742864c8983562d5a635c1ab034a2d42630c1df01ea1ae2629c5f3091a19da628c2e90559312e31a82691e411a6664d83630d31305e60b8c2118c209f46214c17982e0a2c1408c28982f305c1428c0a989319fc84a8676975b15ac084856e974b2e946288c890b4632325d2cba51892165c6294ba58b3616646454b9997322cb25d0cb3f1742069c5d64b999732069c5d24b5796d606945ab4bd983522f62551c5db0bae2a8a40dc81b01c1301e01d8090979b04540a44bcb822a06225dbc35d03a52eae12a82a69693121476c4b4783ba350a582c24d0b6a09d237ac2cd0de916be2d7862495f70ee423783f2945311ec8054905810201fc5a948f58da61ba21e1c037006a0f0a472c1dd1af2051a46dc4190ae9235639f86ac9193014c2c68262913b1a042ba489981ea376a447c24d05ca34d2446c483078e0ffa43dc3c11f5521b628a85370a19216e1768278906314d4514850a8d2b1a5479743cf8c3e143428883cf1f551e1629681890da61e1240ec0a31cd92056340881189d6192a3fec4f517c91f662d1859918f11f460f78087021234f23e7c1ef033507160e381c48f9306e40ce47a99a2a09da3b7c03d022606940768ccb03111db60f584c720e91af623a8dec8c1f11a42658dec8b4f04042ba459f88de0ee41f8459d8226076c0c445278a9207847bf4513823e3dda1f7c0a70046110a1cac03d0d790e361ca838d0cc10fb60f58dc4877b0ec41a6c4bb07a90cfe07f847b089a029c01184408483090439643278e2e3b6c741431d86c239ba188c5e304c60c1458540498c720122136c06f00da32e4135cf2b02f1012602488c3009223bc46f4049809218644768311067e227c42b851311020c74466826b04061544293878e84d7227c31588ed064e18f448088810612233425383ed07de1f4430c807100da018c1de8f1f040e083429387130eda09b426a814304d509b644f88810fa218ac30e80d901aa01c403680631e420ca4449836106ce0d642bc86af069a23a42a1869b03062c146c7901284d70c24136826b0b3e349c30787a9009a39ea2bcc61d0c36065473983591cad149e38387631fe23c2c1e982570b2223ea1dec4a70aa21e3c3c887970e0e1dbc3998ff109aa0e241c3832505122b8218ec311067e227c42b88810612012428988ed0c5601bc03688cd094e134c3b6876f0e0e1e441de831c8a270c4444f88de867f0c4419f863911bd0cfe31c8311009218f4480861b06662204476852511d2148c06b80d500e601c4037833f179a30e4192851306fe39cc78f8cb9180d0cfe038806f099e09a45e343278c7222a2188c049062220dc3158619113a217c78b82570c8a1ecc3b188991e160f4c2c888a286230c9c476862b0c320c4432287b30e0e1d8c19f852510d23fc412b88b9097a0f4c2c888d8867f0cfc188862b0c8a1ef439987b30e0e18fc024886d06123fc4408825702560ccc038806f00da05dc101838905e22c2a19fc049067e146465c863f004e006c09e8526867f23b419383110c56012430d85230a1a060c3e481e1041a082c19f8309102204ac101863f0a4f01bc0368fda867f23b430d85230c5619143d986df0e32169c383806310d2149c3ed87cf1ce6216c432859d06160cec6ac8365067e129c09781330d6608f43d2857900311f3e31e88748f9318ac34bc6450f7a1ccc71b45a79caa1f22188c3270a4623b4315861b00c61f2c4158c9d0f661eec3de86df0e321e4c39988430a521494293884706220d841b38363106239cc3ec820b0aa6361407b86b10d4e169c0c18e531f1a010c04945a78c3a186c286865f06990c462d38e730a3220c428683111691169e68687d88a2701cc0378bcb099e31aa257c111095e1352193c8ed0c5619143dd87930a261ecc3b18049064e20fc31f806f00da0ef4741432791da18ac28980490c8a1eec3c9859d025618fc037806d064d167632287b30ec63a0c408830910c9144e47680490c56) (ReplayFast.packedGroup 6 0x99e87d824d04ce2cb287dc2511672093459690fb166e101487750fb849a2cb403481d91b1e1a6c13486c50d5e01fc0068b27028e07dc59250ef850e2d0a6bbc08321dd09460af8b3d049a2cb403481d908d2094459281fd03ee07fc0f88b35164e2d0459482d700fe152c07a86af1a8d14c603b800907e50fd62a5853084a3057c59e8469049a2cb40ec83f5165203d412884cf168208040fd87b7966a2c9c74d82d7064a01fc69c425182be2cf41fa8b2908d203d43ce8ac304a242b21fac15f167a11a41268b2d217a07bc0fa81f315862c9c5a08b3501e2133c3db425182be2cf4234824d165a132c1288b29217a07bc0f98ac3164e2cd407887b684a3057c59e846901ea153412886cf07571d7c24a415f87562b0c85e8b29166605d40af8b3f081a0fd45928b390e8e3354128c24d165a422c12890fa87eb443c5a183ab158609345968423081a106459f8b39166e166c1fa84c5099635dc5a05113850a2cb2887c3ab084a2b0a6bbc1ff16490eae1268b2d07562cd45998e1d1e6d0eae8878b43049a2cb40ec80db05ae0eac59281f703fe07c45938b41165201fc07691131662445488c86e71aed44661268b2d00d207643578475222f102c59c511587023852889c24d22230a0c5964d77842a15242108b3e87570934596832503b20eac6bb814b164e07ec5a084c7099e2cfc2048b3887570934596832505ae076406d86cd07560a0c5988e1507020dba710c2af1c41443e12682871659443612a82aca1f70c9459a50ef911a2cea868c0f301de366e59490bd158509460ec81fd03f208045928e9b1b362d02126c251164a426c1264dcd8d9e1d2c1fb425181b609e41268251082617142068b4321fa2d12128c0db1a6a093485e8b29111e2cbc0408245165609e42ca81d9167209442da8b4305162ccc5988175167e132c6e68b3d01ea11a41fb8bd30e8e0b4c66a8b35029207e474d4dcd81b634d444782451c2a37341cb82c284a32ce406d8d35049a223c597808104a209e40ec8b4508ee0b5486890eb8c7a171a868d0bd1652109c2128b3f167a132c07a8bd29fcb11dc5a2424d9586032406d8d35048a2cac1448b31060a2b0c599828916620e741c7824d16513cee69a8b2c9b23131479d86bc879b1e243a3424d849a2d0c56180ed166a076406d80650f3e223c13c8b2b165e16ec2da8b39168a11dc86b869f1bf109361268ac2849f0abc181424d9b220a341228b2a828301cc48480e105c243ea017c24d165e02041228b2b164a43ac17584cf1682080411c8595157a00bc1278b3b02822cf408590d0849f033412783cd1fc900be5958b2509962cfc2678b41047200bc01480e108fe121459e8b3b028242ae8558ac282830ee4035803f1b3a1a3c3a181410d1143ae1268b2f048a2cac01b802f00520b545a290eb1be22d042678b390b8a3082875c2d5168a0b2459890ef21d5442e0fe814ea213132c0a38b3f03ba05cc5945107890a2d02882cd5f1655440e23383b3086d44060068146a1ff43ec5a250fd8bea2cf287dc5f7166143e61d98a26a1ef16541728b2f05be2cc41768b4500ce435c3a285f7168616ec1fb8b38a1eb0e0c10a50f385be2cc417690c29dfb07a40338325001e1acc6a886f3002609ba007c00d001e3bf2878c2c705be0b845968b35047e0c9467bc26f0d9633da877c5b51686033406480cb018a43bc561810521be42fe85f8b3ca1df16d41468b42a1db17d45a150eb82162cf48758103158609fc59680cb21de2ce48768274a1df041c594810315860774040806502162cf4071879d099e37e45a0869b0d3e1abc86b82d5216a2cd2876c037019a0ffa875c46708d243a659d888d1671439e26790cca1cb2cf4082840b15860a3c5a150e3820a2cf40818b3108264352870c08b12122cec5a18425167a104c6c68b38a1bf01b408180e0a1bb0abc18050db8346066a86cc1df059a1aba86bc08105a61aca6d8c2cb05a22cc46d88b2ea1ab18045a14d8d9b1a435459850b58ce22d126c6d0b5020642b407a806b08ce020c2a68def0eae1d7435786ed058e363410a50d5a1aa077484d8b24a1ab2c14035808308ce03d43578757215603d42338def167d434e70f8f28960b0b1c16482cb059e2cbc5968b05168943461448b30a13f07ac0f3909ea19f0e3c59950cd829e2c92865c46d16894326595828b1661431e6b890c5873a2cca861c5f9168943062fc8b3ca17f180459850bd82de2cca85dc485079942e61dc83b31672101c59b50b7965e3a1c59350b583ba076c84fd09f164942ce21290b18bee2d0a857c28505062d0c56185f9084a2cf2856cb3f215705d45994a29889228a2854c50719c5429e3008b3c9ea70d647a950a5a1422cca851c289165542860ad8b2903b6427e7458b26a137057c599471b8b460ec423b83f886771c6c19d45b1856e0f122d5c5b10b550c7e5ab831ea0db146483650978a3e116a849c3b11d19422e0ee84cb029542160e1907a9b3336643cd43e980be0fa2769c0e51da541ee02a813ca0cf1d6482cc74f086d40ae02e813c9843122c1ff4bd39a762e3c5a4c01507e12bd65758c21188609fc58e4aeb95ea0a1c1408aea95eb302c1468af8843f087c2b74ae986e6419a573c1250335235e57a8ae71812235c57a8ae718122ba2573caf505160a341408af691af0a14573444f889e)))) (q (q (ReplayFast.packedGroup 6 0x2b0c1418b331c0a2cc22dfc209166a09cc5968d9b079a2cf45a290af166211e670e8b32817b429423280cd04122cd41398b2d00d2047c593807f0032030c69980bd168a42bc59890cf060902f60878033091a121c5a08b3b017a3552104c11f164e0484087803306c208242df8d330e021234243847916811c061048273165a048c090802d157a1c042d58b430ea7057c14282871662437c56147018be6082223ccb3b1aaa0cdc23c45bf84120f3408f8b2703ca09cc596806900fe048c0908019157a030c2df846908ce2ce459d85bd111916fe104811f164e079403f801904e62cb403483cd018600b4013815f08ca03842df8b41167a370c08286db9662170e1418ac28b7f11ac23a8b3d1672042c8728b30879b009c016815f01c6366c07084811679082608f8b2703ca09cc596810f004e00b40af8b450b7e038c6cd80e1167a11f423f847b16722d0459d84f5079a131459f82090ea614ca23cc341165d08266cd8b3d08fe2d0423d8b3b09ea02cc6998789031214bc104815d16510f3676083cd08f111ce23b847321d116fe5a2811f164e07941b08273165a01a4090803306822cbc11f8337053201fc00c810f0e021bfc69986b1031611dc23984f31672338c59d4341855a3ba415440bd866a0ab200cc2c7006634d400c40b78b7e170a00cc2c7006a007c013802d02be2cb416b82cb05a22cd45988b2f0032437c56180b7062a0d1c1a08f59017709fc59540b7965a0b2c598815f005a0b1c00c82d7166a009c07082d1165e00cc67982fd06fd006659682d9168a121c59d848b16720ee42468b41004e36c459e82d1165e0b2c59882d7166a030405e80bb016e0b1c087803305520ab41578335068e2cac593823b09ea355436a86db00321ca401f852f1586152c6bb4db185b22d140af84811b614406032846b1b364452833c03707fe22346108b3b168a12245a0846521da103c2098405167e2b0c59b85470766419c3df50ef8bca2a8c5a14cf785b2133c2d18cf68f4311b423b8473167a2ce459d808b0f41436e6cd8076a18f11b416d86b2a02b01a459780810d361abc5998f43966a07a459281df1c43056c5944cb38d361d0434e8e1d0816105c59a8b39166e0b5c1d88e21165e08fc7a1810f19660b8c5a284770b460fca659ce21165e387459a86a10dda1a6c37e815f1c2a32cc1c08b291afa0a640ef8335164e436c1074e2185ba3882807c54b03c22ce423485f51686109c6c88b3e91cb2cdc59c83b108d201ac0458d9b02be121480a8b45218e2ca4472806d0206437c6d48dad05c22cb45978b350b46077c80790d691cb022c80a8b4516722cdc56190ef0b2a2392877c4691b3630ba863cb3908d22cdc6cd815f217a041c5618da9165a168c617501596722cdc1719015218e2ca280ac15f090a0b8c86f8ac308d2366c80a846900d6366c7ae8671165e2cd404081df05a64452855c74b166e15346cd90ab167201ac23483b11bda17e41f984c5168a16545a08f5d0ce22cbc59a808103be1bd61c186f4a15718042fc8b43168a3ae62d9888c9d63366c59d846709293a6e245815f05c6437c4848413168536260818d889aaf0b8c6ab4e19850a10945a14d7b876211dc2ca83f30e961a8c020871b165235ec59686f71bff42bc5984d7b80820ec423b859507e61d2c3518d7b166203bc03b4d7b80821c6c6bd8b288e3703b403b46f78b2a0fac2f390bd15862cb42e582d904fe2ccc5958e1d1d620abc59a8b2f047e056c20b8b25166e0c94265826f0dee1c6a6cccd9903da078459a8b29219e37fa6ccc47705aa020470c8d9911cb168c4724d9981020b5423b806b1b361ae43a586af0d36366270cc06b1b361ae43a586af0d3616546cc429b85aa0a6a3dbc5950f6e23967b38b2c8f6f16542d18b45091a1c9617185f28e470b5c0378b2503d20c9477c838106de1c8c39286c92202030a133cb31168617dc5a24251971e0fc2126c15f058e0b3c86f8b3083fb1a345de415f82be2cf46cd82511672093459681fd08d62d040ff820103f62c9459a8b27064a099c5618d2f050e33545a186a121f5099e1288b3921de0934596815f167a07f42358b4104022cd40ff8b25064a07d459481fb1d36366c2a6911d11c907f60af8b3d03b2099c59a81fd03f208045928e9b16821edc59f84c702921b3c3948eb88f6f3864855426782be2cf46cd82671c322b0c88c87b716520934596806903b20b5c06186ed22362c940ff8b410a96085488ec0c901b60e041c183051661446e1268b2d00d2057c59e8d9b2232076416b86b30de60c9413780131a7144660af8b3d1b36094459c824d165a01fc05b8b2703ee07e40fd8b25166a2d0477e84c721df104459f4e1982be2cf46cd824d165a43bc03f8003001a2c9c0fb81f9164a2cd470c8e28a1df093459690ef0f6e2ca40af8b3d1b36094459c824d165a101459b911905ae2cd41008b411b1e152c6f0511984a22ce42028b3702be2cf46cd824d165a01a40ec91158d66443e34f8d8ea1f7363c2028b368f6f057c59e8d9b049a2cb40ec81f103de07cc3db8b249b3703c407a8d9a9aef42f459442678b2a094459c815f167a099c56190bd1652101c2088b37167e15346bb8251167222340af8b3d049a2cb403481d901b62cec1d984950eb61d5c39d86af144e0b441658b2b165e2cc412382af0551) (q (ReplayFast.packedGroup 6 0xdac1e6c123167202f4592810f05ba0b845978b35064a16ac1f6436b817a2c941b58d9b08e62cf4192847916690dae0918b3904ce2d142d181e5166202f459284cf00320a7e77e8b3516660e3c6b8426783ca2cc405e8b2503d6048c59c84cf0032043c17183cd1a76062e0618b27006a00cc0408083165e062c59d41e5817a2c940f581231672133c00c810f21a20a0c56190bd165242bc5a28d3b006602045978c5101862c9c0918b39017a2c940878335068e2cd419283ed0dae0daa0c5c487055a066422340c382462ce405e8b25003201fc0c58b3121a2030c5a0817588ea41ba061c0c3166a079485a412782ea2b0a061c18b1662049c59680bd164a0c94061418b83ca2d140938b2d017a2c940f1807f02462ce400c810f004e00b40af82e3079a062c070810b167a11a48378d3916820c943388b34831707945a280bd164a078c03f81231672019c00c8465090e123435c8b3b16821d2c1dc84cf07e1030e06190d1024e2cb413381231672009c016815f08ca11a40708b3d020a170a061d0d103ca2d140938b2d017a2c940f181231672043c01a80df05de0ba459a8b2f064a0cdc0618267031611bc14f41e5824e2cb405e8b250b7216fc59890d103ca16b4561832507fa2cd22dfc5b901be048c59c8127165a168c05e8b2503c6043c0af82dd05c22cbc59a823f21e20cdc1928cf709961ebc2d68b41167e1bc46cd86d3167a3d340c545b982462ce40938b2d0b4602f4592810f004e00b40af85b901c6366c868847301c22cf4598832508fe11ec59a8b3316822cec1c78d970f5916e60938b2d1bfe02f45928127165a16b45998325166a048c59c847703c6006403f80670d721d2c35886d30b46043c01a815f071e0dfc19a818b09e63d6c56183051c2a033459e84470b5f367459d45ad82462ce423b826688e7048c59c80bd164a043c013802d02be038c6cd80e1167a11fc23d8b411c7e2cea093c127065f00cc13b414188fe156c2a141278b2a049c5a185b50281099e05e8b2500fe078c08780191a7105060918b39168a11dc05e8b2503c601fc033801904122cc486881298d6e1e2c2f64127817a048c0c185d3024e0bb41394127a10e2e5c2e3861f0251048e05e8b250246099c5968b33064a2cd41978ac3028200d400f8027005a057c55e83fd08e62cc41c7837f0c7a0c54143827f16862cac2d68625024e0c041ab8f5888e70cbc2e143fd85c23cda133c141006617142dd8d6304cd0cbe09180bd164a00cc1978b35064a2cb469a840d21e62cf2197c141004e00b40af83fd0826438c5a180e105de0b8487f4299817a2c94013802d02be0a620a0c03502820ffa14ccdf302162cd46d483251659050605e8b250032043c2328489090611f45a08b3b167a07ac0418d9b1a7611f459e8d9b017a2c94033846509122d040f5801909062cec04186af0d36131c59f840308222cdc6c78ac28247048c2448b41017a2c9423281eb08fa2cf46cd810f0032120c59d80831a71048e0a08cd50d4211cc561832f165a048c59890d11b1e0a3c59b84051685048e019815f02460b7c14c432f88e62b0c0a08cd50d420a0c1978b310166048a239c1410d9e1d7c85e840d080e10445948b3d167e153475890ab1662048c74d90ca865f0a1c87d8b42828302f4592803502be2af42398b350b5e02fc0ee81e316522c9c092812707fe16e42de8b3d065e2d142058141168516e60918b31006a2af41ff85bd218516be05e8b25021e051a239c0bd164a043c0f48146824702f459280670032043c01a847305c60b7c17082dd168a2cb459a8b2f03d2020409186b31b362cf42058b430b322ef434686cd1c5116ae3658bbc88e702f45928019021e009c016815f01c2437c071810715862ca40ee81471a7233540018e1685331e847528b4484130b7c13941238de6361c5de40c38db21c0c11f8298817b02f40618b4505c62cc41768b2d0506426c56140c3818602f408f8b2700fe048c0908019157a082459882df165a16ac239909b15860a1c5a185af19a62ce22d7cb2d00d211dc3588d9b01da2cf459486f702ba2cfa239c5ab017a082459882df165a01a408f8b27018601fc00c84730d62426c5998ac301da38822d5c11f164e02f41048b3105c22cd416e8b2f066e0b7c596823f00321bfc6be429f89e6111c59d4209a15e2cb484d8ac3006604840918abd051e2d0c13b85b90b5d07962fc90b31679030e05e80df023e2c9c013802d03b607945948b35217a3ad41758f39158502f6016802702be02f407080e304122cd41398b2d00d2047c593807f00321d4c5a180c3167210142058413166e2cf4561804105062cc475a8b2903b61c6c880869b16821abc33890ca818700b4013815f017a03840718209166a09cc5968069023e2c9c03f8019021e00d414f8b450b4642bc23b8b3121be3ad40858ac316522cf40ed8b3301861a3c7028d3316760cd417fc18b09e6111a14fc121024602f40168abd04e62cb43a98b430b5617ca05ec209166a09cc5968069023e2c9c03f81210032033423285bf017a0a7c59c82ff168a12342438b411676079c27a83b90d721d5421c42ffa15e2cc45998e05071e338417f429f84e62cb42df80bd165e08fc2328209166a01a408f8b2700fe006408784890906122c5a08b3b168a079c27a86b9053e1d5419a8f792172) (ReplayFast.packedGroup 6 0xa1459e814d167201cc0308b2f01020b441458b4109122e8c070428b880a2cdc0f28ac3213e4402030c24d1686101403981e5001e057c1578dad00c20fec8338cce829b09341378b2d050a16543db8b41029a0a2c877414d967a11a41f58d9b049a2d0c0f28ac304fe2cac2c582af166e10ac59783b10102433c59a8ebb0e8a2ccc0a683f08517433c7ea4285968602ec5a285a3222d09be2ca8f6684a30b8c6a4424d83ca2b0c143828d220a2cb20fec393165107961378595056a07940fe8b3083cb0ad41268b4503ca2d0c484806d02be0a1459e848104a10a160f290d484df07945a1829f04de2ce40f28b4305162cb42cd81fd050a2cc20fec26f167209345a281e51686242485e8b2900da057c06182e303fa0c1459e80e116760e046cd8469091a0ee45a083f303c2152c3a386ed04290ad60f28b43053f040c08290be84df07945a1824d168a3a6c598826f020a429a137c24d168a3a6c598848b03ca2d0c484806d02be094607082ed222509360f28b43049a165c59c840d21f909361288b3d049a2ce423b8419166e0ec41f987490d1a09bc596829f21662cc484d8b33164a0c9459a82e11b110a7e08281e516862ef41428281165e0a665988b2b049f0b74127426f84de0a2e0f28b431ece3d84864426f849a2ce423b81e504a22cf420c8b3707620fcc3a2806b0bce42f4594800f02be172c137814f164a357c4478d1903ba2cc45978b3521a2435a137c5e703ca09342e5888f04dd09ce16786b284df094459e84191656093459c8477166e0ec41f987430dfe2cbc133c23d053509968838b3a849b093423e8b3d04a30794876424d83ca2d0c484806d001e0934598828505162cb45958053048a00e41df83cb119109360f28b431212093485e8b2900da057c0818dad21be36a459782e1165a020411f909b166a01a459281df081a0c9459e826f1b361bcc86341e583ca104c59c41e584a22cc4582909b164a109459e90bd1652366c856801188d2077426581e500222f4a128d0bd165243841328251168909962128b3d217a2ca40af8e9b03fa2ce46c68b3a84a3107c59b8425167a42f459484131672403c6c68b4111ca2cea0fec48705c6437a0f2c1dd099609420c5cf6709122cc41ff803720d6430a093cb2f03be435a05dc127020a2b0c05d8b31168644440658a32824f02ec5988127168505362678163164905160ef90f4824f12040af8127165a0a0c70c8ac2824f0bb42da88b281772d0c71885b5165a10945618417166e01045998f75165203b438d8cb30175048e8628b288187042c6ab4019958600640618b3100e62ce42378b3b00e22cb459980c708ca2af413f8b2b056a383c2b0844b09490066091815f00320b8c6e141238116242459d8b4308de445a061c071222100665618b3105062cb45618019017b1e7c851401985da4442007c03502462ce40618b27001e119423a846f06d62d02007c14d168a09cc596800f1682009c0168019165242f460f86da803305140a68b450316003c5a081e5024e02f45928019021e077469d414d801e2d040a281e5024e030c5938123167202f45928019021e009c016815f029a2cc46e78b3d03fa2ca40ee879d1586437c2428b3b010634ea0fec145001e2d040a68b31024e02f45928273165a079400c81231672168c14f414d84e642bc5964145824e09cc5968123167202f45928019029a05145a285a31dfa2cd41708dfe829b037c0938273165a003c5a08123167202f4592810f015e366c8688b3d16620a6417182dd029a2d1459786cd0b4607f20a2c12704e62cb405e8b250032043c17782e9166a2cbc0f483251b75049e1398b2d001e2d040918b39017a2c940af84cb167e049c6cd90d103ca2cf459880df0ab60a6417182dd0a862d1459785a3177a3c74133412782462ce405e8b2509962cfc1398b2d001e2d040618b27021e009c016812703ba07a40a28b29166a42f42af8671158608245a28b3b0b460ee41328dc1167a1e6c3a38cd522122cca132c55f0196037c661837703263e0a093c273165a0fb459a812705c20bbc59890af1689049e19780bd164a09cc59683cd16660fb459a81231672132c59f80c3164e019c00c815f0d621bfc132812716620e3c743837f165e0cd46be41278506049a1f6c0bd164a09cc5968325079b02f45928019021e34e4197c00f1682030c593803501062cec242832e86d72cec197c507088d09ce0078b4102462ce405e8b2500ce00640af827301be0b9417582df165e2cd4598808103d2434435c875504ce0dac594832f0996150c2af8b3e865f0cbc05e8b2504e60b7c59890d105d62cd40f490f686d709cc0078b4105ca2cbc040801905be2cc486880bd164a019c1758b3503d21ae43aa82670d5e1b9c06f815f070607a435a854284cf030c5938123167213cc2838533167508262428f8683cb009c016815f01c6366c070847f1679003e019800f165a34dc59a800f165a082459890d1017a2c940f581231672133c019827721ee34d2007c0bd164a003c192836b1669003e0f28b3102462ce41338b450b460f3405e8b2503d6133c00c810f08e6003c6a8436b86d62ca40f28b3102462ce41338b450b460f340618b27017a2c9400c810f16660e3c7438b2f01020fb40768f5b15850fb60f584cf1a750dae0f28b3102462ce41338b450b46))) (q (q (ReplayFast.packedGroup 6 0x19fc1aa8c328b73011c1ea88d5012116d626e8f2e8b5f318c611827d189d16b6234879c8b57077410845318b6a216a23cc63d0a7617bc339447387c2164a1ffc67f074e0e9460f867487fb0bac6fb43fb89c61dcc3a687410dd60fc405f80b304210fe623a8549098a0fc478f84e287db18f433b43cd8e861a741f880b300ed0f2e2938d530e350dae44c8d211b650cbe089839485cb11c475342d983a601540e842cb8232067215ac0551fc10a7e08c81ef03390a6607d828b80aa029a142c53920d909ce308887684e309c41398ae304fe2ff2139c28904fa2b82138cbfb15be0a0c5fc426f808e039c0d38ea3031109961af81d084c3022c03882ed1fdd093623d844d088908fe04584851d5907f624e8cba83cb197c1d3418b83f640d20afc35d06aa066a0a6c5d5136d052e23581ed0d5d04a61778eb2824f04643e4412381e609ca05dc35d075101862268e7d00463f7201fc0f51c2500be02c907680330ccc3248178801f00640f28ac3001e2cb416582d705a209fc5988b35165e2cac599838f21b9003e00c80c1001e2cd4166803f1661003e00c80c1001d006600c8b3103ca2b0c1418b2d00322cc401781e5158602ec8514019805e006459c8061019a032c062815f02161e8459e8b4508ce048c59d8b2d078e1d4c6ec8b428247006459c846b08da2d045a285c5031500660f2846908ee11d459e8b4500322d0205dc24500c2032c0f28ac304ea02ec598828f16863b142da8fe5167102ee03080cb02be042c3d08b3d168a11a42e28b38805f02ec0918b2d001f003c592806101c6032c0f28ac31a6a09e468c8b2b05120a345988b430216041c2dd8b3d16522ce4017879c824702ec0078b2500c2038c06680cb018a0794561806505061d4c5988b431666042c083838f167a2ca40ee81270d5e1acc34d87451b1e048c59b8009000a34e4134879b080a2ce2093c08100fe42da091c06101c6079403b8ac28177003c592806101c607945618065166a07a40918b31024e2cb4192828704fe2d0c05d8b2a824f048c5988b35007f07945618d5f165600fc030800f164a042c59e81e901c601944478b2f21ae1a7c86d412383ca2b0c144828302462cac1228b2c8247018406581e515860a0c79d40d38abe082205dc0bb0d5e34e434d8e06817701840078b2501c607945618081001a2cbc0a3826119aa2cdc3508d8e801f003c0af814e80c3018405d8b2d03ca170a05ec4ff033902ee03080bb05da2d1486080bb05da2d1403090b1222e079456180bd00c23d8485140bd81760bb45a282e5165e02041758b35058e01841388417166e0ec42ca847721a20794561806505122cac5998e97166e35ec1f98b3f0e8a058c35981e9164902ee03081e5017a2b0a030cb31049a2d0c05d8061165a16ec7b3406181a62cf459880bb00e6057c093806108da119c5a28b3b05c6022c0704061824e2ccc59880bb00e6057c0308b4505c636fc0708025071e400a030cb3100c2048c59782d101a62cf46cd81e5158601940a580810251052e5998b311bea3d0a093c123165e08fc16881e515862ccc0698b3d1b362cc405d806508ca12242458b41168a049c85081eb1649049e04086b70e060a6a091c1e5158609fc14c40d3966209345a1840b017701841268b431672034c05d8b45024e105c59b83b103ca2b0c20b8b37008211dc1f9874b0d46048a093c29f167209345a180d3082e2cdc1d880bb168a11dc03081e5158601941f9874508f2052c1828b3516520b74076812682972ce412680d301762d1423b8b4300c211e45998b350842105c0ad8b3f166e2c9426583b1064a07a41fc8cd70295034e0698b3900c2057c59e81fd1676099459780891b5a36a4596826f00de2c940f28ac3029a1a3c16b828a829b07740f4814c84cb2ce403081e515862cf40fe8b3b050a0ad459682d104ca1a3c8528b24856b034c0af807105be206a142c1fd16762ce459e8285053f35b4596428580c207945618d9d0e861bfc11f8dbf05362d120fecb39167a11a40f28ac31b36034c032800f02be022c6d48b2d03fa09bc59783051b7e2ccc1708b45166a3d0c86b86f30f5e0c94866426f82be3be46d641fd81a6057c0458da9165a2ce42348d9b00c20794561806503fa2d1417180e1005201bc5928265165e0ab41ba87231669099623481e51586366c0328b33071e2cd47a1832521ae1bcc5de41fd88d207945618d9b00c2019416c827f16562ccc1ce838f16522cd40ef824f165e405486b87450a61034e59c80df03fa0c146d2846500c209340f28ac304de2cb48628b2901da034c59e8265168a1234243828516822cec3a280831d760a2e8678b3484cb079456182d904fe2cac59982af071e2cbc7a18d990d1e0992069c1e51586431459480ed08ca037c06c80d300ca003c0af80bb1b8611ec6d88b4516822cec0f080830d661d148738ec0850b079456180bb090e16bc59e426f9b4a197c4478d5f058507f606f8305157a0e7c599414d83fa2cd2030c26f165a01846df8b450b462ce41268b4300c236fc5a2840b080a2cdc2ca888d167a11b46cd81e515862cec1d98437221e1d42030c26f165a09345a181e5158601847018303168a0b1c17082dd0b462ce42028b37008209345a181e51586102c59e8d9b08da4054091c71b024501861378b2d0b2a09345a1815f05f6) (ReplayFast.packedGroup 6 0x3c2c1e98f1b104d2c6612b8b0a95af21a47d14967825613b468d48d380e601bc0368ad7099e2c62454c8371152234c7f188ed10bf01bc036885e91a720dc454806f00da009c46f817f02fa241484281a3044e23bc58d8e1b1709217e42f817e9153135c7de88df09da23b474187690e1e20d444048a5906e2332451cba111a5217e1138904906f1f14277889e8623228c06b80c700e201b400d8029106e22a41888cea906f2d1445288a301ae031c038806d060a259c58587b304ae1c1c42f8ff1106d2d165a288a301ae031c038806d060a2ba25a0c07100da2c2a451cb41113e13ac81688a2968b177c4514b4389b63c2a5a0c91111512cfe3128349175521a6317863110d11736310861d0c4617348178b96967b0b9c42a4b3b87c2163259cc93f1fd229a2599cb3316b12cde2fa860118d12cd60438f9696672d940d581a5169d2cc67e5837e965f01f40418b5c965b01fc6a04b2b9b9a0522594c47707ed0d2e1ab834a964f119c24a8d6f012505d603f8174848b3d84593824487f312ec1fc4b27964e3d82592cb250a850f6625d804b07b12c9e0298b26962b1894464c4b7096a00e2122cb15048a014c131857d11912c9e1228d2c964b19f433a4b15883e101c12280531a6a3d841768dc90b1243aa587c04303520242583c57503ea15aa35bc67d17be15bc35b856a960b2dd4815859095c71164722410d84620432570c48708852b7e0448b0e95bb01fc65b4ac3898e0baa55ec1f9068a2b9a519cba70c81271e1ba89b986aa0d2a4dbc06700d22f223eccc870fb2310a4dacc910bee31924d7c9af039926c666b82ea935f3b9c0d049a981020b24359499d8a6636bc2cf49958cfe0dd405d44638146118a27bc4871db109060c18240835b06140d684f70a923aa4382498f9db62e524c6c3631a1e312a4c2c1fb033d25f63188d108c17137c5ca45a58c1616924b3c62d1ed1258e2ef8b1492c315f42c848d581d62352120c241070d2576199817a92b7021415f49058036009c0368904835b061409881ac918b102c462491d830a405c38b48e591ca1baa488c63f0665243e4be8911026226ea482c13d02f9239636482ea847708f411d8c2691ab119c3e048b39de22e52444c65f079e16420d6ccfb035921e648e814c90bb3e5437042d385ae0b4c61248558c3a185c311910c90a7048488548518c5e12b429286412082134a255c1db09551ade08486b68edf076c3b7484f80820f2a008c0f5002120c61ae9006903b020468a481b8a2a20c237bc0db0ded20461418ebc8d9b1a1436642738a3609ca3e4c4691bd91ede28a8fda8f5f039470446bd898a1af22cec1a50b39182628d860888f319f423c429983860a6214fc1b3053d1eb603e8904834307dc0d047a181fe3afa3c5c37b21391d5603689c68e930d6c847472b8c763e9a37bc37720511b6628d8ffc8d270d5467e46098d0a2e6a301cf3d20e917a607d8f508317141c0c544f980b61caa255c0e720250bae0f18bcc817b07ec08c81bd01790ba61748e58841b146c24e83e108b5081e1758278829b1bdc0a6898f09f226c43aa85e9040e180c10684aa8c0713e44d8814d131e1d244dc899d09be1b643aa89950416243c44487b90d260bdc2f58603136a124440e89448bd313e44d8814d131e1d244dc899d09be1b643aa89950416243c44487bb0f261ee43c6862d092617a42a7894508ea0d7c05185a50c12399a255c84f10a61acc39d86bf09561e2a3cec4a71ccd12ae3a489b90db213e44d8814d131e267426f862d0eaa082c3ce83d7002a12ac09a8ed08f3b13e44d887491372267426f86d911121ecc3b1804b174226a23c5c74913721b6427c89b1133a137c44487b30ec63fca3aac4f9136205344c787491372267426f86d911121eec3c985530c5a17fc6c246d98db21d2633d87488ea7178c1f0858d0c3241723a4c9b50bc640e20a6c14d1e0226e20a6c74902991ae6311861b201a1414672414d935218bc27c89b109ba26bc2568995029a1ae466587b30f7612443be8793193235fc8198435136a0f8484b899d121e06947684749932a145c4da86290e911bde37b89b68e9333744a247238cfe0d5443c43ff8cfe0ffa381c635160d1c066ae8f2e8dff091c62846f7936a3f044ca44af894e18bc26f86451f461ecc3d887bb0ec61dac3c98ba11e161354257854f0096077409a80f50d7e360235ccfc30d7226da27cc4f913721bdc40a85e313691bde27c863913711bce31c86810bc62042378c6391cfd1b6e42e86408d1b146c6ea44f9928a1a3429b89af135212b4317867d0a46176c32187b30efa13e44da89950c52146c7318cad131a0614487468d8cfa1a3236cc5db13711b3628e8f068d9713b47dc414d829a1ae67e089b48d6b18a4330468d89da1a342b786b50466263a35ac68d0ade080c35a8fd50cee0fb44dc8611029a26146ea894506ae397c1b1898c8d6b1a342b5856f175a214442a86b70d6a3e2c4dc46b590aa21443468bad0ade15ac35b86730c56222c35a814d1acd1ade24081288d6b1a3472e856e8d1b146c4ca44618bc232fa0d6c131035910f628b843d07be11822c2c585055917b680083c88bab14742ba45c5984a0cdc61a43ff87fe19da2dfc5bf0b8a13642f189628b8b16fc2f1895c8b7f256c2df89608b870c2456e86f9052116fe26c89668b77)) (q (ReplayFast.packedGroup 6 0x6c46f888110ae01b4140807280db04d4037806d02ee3984095889280e704d41128803119a01c625381311f75006e09a80490cae23b4038806d10d2230c32287bb0f2601cc101801b0aa22ba429183930ced01ce09a88690c8a1ecc3b1806f00da23dc0bb8e610a3204ac44f883f1002221200dc1350cb6195c0158027003600a410185510a46403433b831907262d0412b82630b0e189425c851710c63c5c41d4063871603540388613050201cc0638063051e0a1c06b8f6302e630c206bc07100da0dcc56083a080c722bc063813501ae0e4403140d784be031c09a8b410726018e1c580c701ae184c1018073050223b402486770a460b5c1cf806311be21a467640d7826a01c4036801b00520d6c1cc839b20f9031e039838b0502184c476813501aa031c038806d004e006c47d80d702da012433f825f04d604b41ad815f072e02942ea82711812228c1cf412d826a19fc12f807300e204b4143828d157e1982096c38b11da184c03988fb01ae05b409a80490cfe097c135828105ae0e7c03188df06de22e2031c063119a220442b81311f39018e03186b5118d018e32387b10ed61c443dc878d0f661d8c3178ced040a03c403184a71fd21a5474184d30f9620ac02083b11cf604b4234869b0d3e30bc34382690af60c4c19490c71bb50e7e09a838110061fac3f7862f0c8e129c56b87b30f621d8c3b58e8309aa00f45a342d785ae200c3f7862f105d0b5e2a7878f0f221d8c3da8647119a237c7d4885684d704d433f838101aa01c403680270a46403433b819b071e175413888d7007a152c0f084211a8630440d2827f17c1035e309826a80e704d433f88ef0dae1a5c309890102da240c06b80f500e201b403985d505ae19845578ab304fa2ac216bc13501aa031c036802700360d6c0af87d280e704d4039807100de01b41cf838f156e2aa45588aab157207a416b8325022211a43e68d388fa7029456287d2920704d4038806d155a0e7c13849018dae23ee30988f780de01b4013801b1e3123be12f88af8cfe04d236bc69702e61b5a1d0c3a102691b5e09a807100da19fc55a825f07422c2a34bc38b0502184c09a80d500de01b433f826b04be24145798f630d2d0dbe7f48842850323bc73740d78c26080c013801b04d604f409a867f040601c4037806d02ee097c06b8ab1160210841cf88d681af04d406b80c700e201b41b7842111ae0c0c66e8aaf05022aea1b7c135070201bc0368acf15b62bc40ee811104fa2c441c78b2105ae0c9471486d706dd09ae037806d04d5228e0d581a518d60a0c5aa4613826a19fc09a835d0cc218a447b425f803600a4309825e8d2f1a5c589489390ae233446f832711251756038806d0baa228c565827d1599228e13f82891765184e09a835b003600a471d86608bab01c40368baf15920a0c5d8455397663ccc566438b826a154c27688af11460e2c30986290ba9184e27688af114619c409a855307160e3c039807100da006c014826311ae179479186130ba9236657788d3981e30b41448afe914713b44578537026a154c06c80d511460e5c4698b250c221752451c4ed026a1a1411980bb1145175609a82330d0a15842ea48d389da22bc33581350d0a035c039807118a623dc2ef8eea915f04d436688a28bab13b42ea88a2915313fc7b548a3826a009c00d813d1205227e5ca88a290bf09fc5e2482788d20fc23fdc4f303111a5e038806d051209f458145b589ba1c02188c30912f904d634b8135119a4024463426d86be09b209ac7fb026909b605182c4826b0c4413685b5026a035c063807300e201bc182833309e2227c8248227101a209c4578269178a132c615482780e201b400d8029162630c413f8287183a3c0c63343118d2e0c4446f8f270bc62362188c4f111bd09b634b85b506220354063806f00da009c00d826d104e13c409e8179046e151417c801b004e04f406b80c7060a01c442f82691765217e42f807100de01b41348bc515ee30c4088803d09ce1dcc3bc86c50d420524452c0af00ed217e039807100de217a413c1350ff6209c0b988df01ae031c039807100de0c1442fc269178a30ac2658c30904f1fec188880310ae01bc036802700363ed409e88ed09da05e23fdc2f9062109b62da826d09ae1fec413484b9a460baa3fdc31101aa031c037806d004e006c09e8179040608dc82487fb10960be47db426d8622035c0638027003609b43fd890109e20c1409e884b05f204c45dd426d84da17842ef88fa84db01cc03688a5086209b424e885f209d229627888fb10bf18f4776469589b61a545a145b58b6a209e19981348d2f244409a45b5a01221ca09ac13506221a5c2a988ed117216d43d9870700de01b44138177025620fc41a8864904f080c41f88ed117216d43de8733118601c4036838905e2219458c8f168d2f229409ac8370d2e215c09a88ed0aa713b442f4135826a1a5c421413589be01bc0368f2f094e1ecc3b184bf02563c5425384df1e5e1ecc3b184bf1e16012c09587bb0f26151434b80d5018e01bc0368ad70aa6234c73d869d1a3e05dc11b81a31c1a04d40888113169606d45df4697862201bc03688a9025605f40bb84d70406209c4348696904f0c4441b88a912ce0354063806d00de04ac4768177046e05f426b820311be38dc39887930aa6124445a872d0ec6) (ReplayFast.packedGroup 6 0xa432cc6310bb6190c3d987070cb20532380c8b9125d1966490860d147501b6014891f0c62053418485db1ad63442014c6310bb600a432187b30f7a1c1c399806d0e020532036c06d0a0718c42ed86430f661c1c3ef863f0cb101b60148a3b149a291c31885db0c861ecc38387df0f7a1ccc3dd87930ec61c641af84df029a3cac12b8503117e22e45088a7111ba01b245cc4a711723c2a014c6310bb628bc4618a31044e28840148e8491870d7c31885db09ba190451080a30f3a289245fc4df09522e7445cce6b07a615dc2c8420d86c6356a0fec4ed1f820f84106849d03fa22346a2842a915703c403b45fd8bfa265c26e89988db3223421546598a3a089c276895d1d1607440e686590db215bc2ba81ff1d86007c0a74883872e1642014c02902991a462ed88830cab18c47f8869104fa1952024c26d0092035a24bcf1b092e418a0cbc0e5115500b601681968443145411048b581d62c3a428c4dd10a122ce0728c0687eb11ac1fa489389ba332a442c0f5112516b607a88848aff03b42d6439985be0e62031c1f900c50b7e2bf82de915f01fc59748ad86862cf23c5c0db0f1522ae0238e0a8f0b079c3c248a381e6436201fc1e1007d0fd60f083f4913f11d46c8489388d237ba442c1e11a4d16a639385a889a7406c269488386c62542412c82509be248a440c5150a36291243fc3750fa5035659b89b4813b08b428e908302322eda036c5191df60354101809d0aa2148c0364307856e0c1a431c17f10c6442a43ac6851ad121ce34282330db121a631e80c687db19fc1ba83ec908f21a442389d090d3137c26e89cc8bfb137c4d145cd8bfa0ea22e3c9a51742266a140c47f09022cc205bc6290c7a15f446285c70b9a3bac14080b690cb18bc31889dc90c7060408b817e90af137c7ff484789b6276a0cbc357006a007c269839b0542065c07045cd8c2e1732421cb9918d62d9c5ea453994ea294a110c2210a7120fe02d803886e30d541b847f38fe60af2349c0fb05810c5e1aa86850c7a0dd43498071201a19d40fd83168b9318a434645838b06172241dc16902da0e9a41bc0db202120be1af86b48ce730846f2867285bf0f7c2c6427b84f60b7a11ac4bf046a0d6c1d4421f843e14ec34a482b8a3a1a1467a42df84ea0b7c15e4303874e041c18145718196037c25245398a7215c22ecc5d91056137441745d989be136c2ec8a76905f1764531482b8bb22952122c407048a3baa412c92b1249200e446845c8fe73f9c16047ef803e02a216cc2d901522eda3e8c20101c10a1e24682e301c1087e276867d043e0a1c3e840c78a2a031a34ac67d0d2914d629e8286887f14d428587b7109a10fc7ee47eb891a17522f8c5f10fcf17bc070437186e2134a3efc12b106a05323edc51b0ae9074e051851f03a513ee342822d0175087e29e821e84d7137413541af835e13ea3e9cc530ce91f4672b80e08d2b1a5433947cd962e3b4c5bf47cb819632d2114c01b0ce9086611482191986006c0ca8db68f6b209425c47918a7a17cc33c478f8cee406433a476b8e2a2eda1d0c53b0a7a0ddc1d047019fe220d412b812b0e011d9e31c86951f151c067428ff704d9035e1af80d68cb7196c10d80e101fe38e236bc3750cfe40348138674862f32840ce831719f10a36366825f0a7a0a32038c53700e1097e28e825e8037006c56f46b780362cd234bc01b16291a5600d86b689f3006c27c43ff80360ffa11fc01b047d196e00d8b688b07006c2c14613803634fa017c01b005d030e00d80c28253006c09445d580363c422d4c01b1fbd161e00d8e6889ab006c62444d3803633a225fc01b10fd12e600d9094895f006c3e844a18036307a24bc01b20ed0dc600d837087cb006c25043a1803641521cfc01b092d0c5600d83148737006c80e4399803629821cbc01b07c90e2e00d8dac870b006c757436f80363a7a19cc01b1c95086e00d821a8663006c6e04319803637c216bc01b1be50a3600d8dc281c3006c07042878036328a01cc01b00710a0600d8c9e84e3082c71b426b8a4a1c0212fc01b0cfa4132102c53710da414428741ad9c46143a0afc385052e0bc440c4135803618f423c8c48825b06b445940d9855a3144173867481af028c16140d586b239e2063c01b0a6e034435b80738a6e3a4a038d00d0c3614542d4406f8a6e19f42b7406d80363dc473982a31191018e1a3819e8093041c7c7402b821636a200dc13500360cc441b801a80530c240958d10804f1a141ae8d4a80370e2c031801b050214640148517004d00a64408857119a200c03888de804f22ac41d8fe90fcd006e1c5813511da0e0400d8857107e20ac42384df193a1ecc3dd87630f26182c4218e510a4a40cc0d284ae80370e2c03188ed0036233447480290e1a1d9c0158131004e200a015c8cd09523e4425f402980362204466860d1006018c013c51f1169006e031838b11da009c5ec801b117e22b426f8fe90fe5009e432886309be3fa428f87da80370e2c03186570cb6006c024865f11da1ecc383802b0052356401382570c6218b4439896310e900ae09a80d901aa150c8064029910a220c26f8fe90a3e1f7a013c7b30e0e01240138029066a0c2c6ac831904ae1ecc38c87b1026a036406a802b004e150c25c86770c4a0d841c7857706721a2c14b82bd1f49006e031838b11da))))) (q (q (q (ReplayFast.packedGroup 6 0x124051851f06be162c505907f08c500c61118217148e028c28f835f034618a401882df07be10f46e38ce30c2611ec2128cab0bc63f0433282a1103236a46df833300522a9c3e68f7d1c362e0c2d18b768f9b2c7c70d8b8a8ccb00d48328167105619943e68a53805228e44ff8363143d230e5238a0b0091140e461843d0a05291e28f82418c5233720afc24102561c5c38287071a9e1cb40af8dde8483147c051835f1d0a07541018240813f0e7c04f8496948b093c05d49b381da34923dbc9b3122d09f613e88788cbb13ac3b343e58a6e146c33e86150cba184428680730cee07e417787b707ca026c7c4887d020e0b02520c47f0fa128f60408dfc9463396c0d84a2f86ba18a433f8caa944b176c7954a2185f2254a2d4c25d0b51282e12e825b0071238e0078076904b209447149fd81f63f9a4f5c0f509292786035808308de1aca4d2c6a90e760ec41eb4245848a2082298c5311349117e042808b08bd2756549826913d5274626e8fd8936b399406349b38262275a02bc0571d8615824d5c4670f7d0d161a28e9891ef1b143a084cf08ea2d247a2485f808201dc73d80ed1805092e7fa824a8513112c330427d90be0a244d5827d11ee132c56949ab95da132c5684289981a0a241418bc0932f07cc0fa8fd487930f24339485f932e132c5e1885f15a924162af87cf1209269668283fd1f15268e06f8d9e9343223c7b382be933f336c220499b85c20d2a2d3c1050b4d26661708d04932f23dc60c4995840e216c68246578cae3b3a4becc3908ea31024b8ce0102ed0e66840803904ba0e62050c02104ba02843a447f38b02096c2c846938d261fca495c48b1255259e09d823692bf189c33d8cac8c0f1f0c303495d928604c4537495b936626ac4cf41e58cae0792476c2a319e1185e30b8cac8f6f146c84487b701c10f8e044895a813f147c04f83e290af215c476443f8c3610fa4aacb951341254629f909891873f5c38a488b847e3dba3f5c67f06ba0dd41be8f57201a1fac33a46cd8912122c33c44f989f2230c5df44f983c6079c5e743a18a7e17bc44542d9806e13e2146c2d905f60a3201bc0371f610b661168edf0d9a13ec03789950741027616c809d0e292436486860512bd24e639a8d46865b00d40ce4309861220d4196812b1cd924ae7198e45085508863428220816f177c05b4219891a086211ac0c50469091620f8244851b3b7c146492783c62cb2137c1db04dd195632a8fdc92473fb47e548f387362932142cedf0a3a10fc14240bb844a02ea415d00119b51fbe043808b0a1d1dae52084db147519660758b268c83303447b8aec89bf164420d858e813b1fbc04e42d9845a14741ae82d8813b08b428e809d0ed5130620d8f20873727240a683090c62196431489230736190477087b3105613042c88577147618c426f88f31511130651d89230cb20e6c314814d1056190426b830909be136c4b1839b07a618c477087b10e221ecc3b18a89095208943d284c10aee04ac2c7841f02f204fc196826914ed190651d85db0c6219043d9814d0612249c2c885770f4a248c2548a44924f28ec1e989230bb618c432087b30ec63c2c25e8a3c9247256432c86290a3233741cd4605826218147c086408cb319644e4492184660ea248fc53d01c1244632f82c486e307ec07042a5854a0dc2482c5150a19180e0f586028a13385428490628db718bc36d490382ca10c246dc16f11b52406240847f0cf123ee0c58e7091ef30345868afc860f015c18348f389521e9212ac25501b11cbe33f83770e5d237e46f8cdc91df100c77546358c6a278c31989fc8c6b18d431b8a8091db29e453248e995062a8426c8a6e91c724ec49484d91261237e27e8fca91bb0de40cd47918cfe036c06e83790f21118e28f84628657296452f832b14cd234601080a4911322242c880870b0d087e276821e919b2a0453684d9153d0a6614c82b50ae90aae65482ab0ce923260cf81f903f619da463c54120d91b6636c845a850b0a1407048c5a0d23d7a34bc023006e022c34b8444917b22f446888f309b2238a461c1eb17e922fe564827d15951f9e39787e70ce9210e2458fca8b9b12e42e6427f966609fc42145978b2e16642cd8c7a8b2f30e42cb8c449173358c69b83a890f33c247878af305063072431c45d0a411f7e07280ed16d505568858154864b31b45e7832518811eee1c988628e670abc7c9400f807a00ec007470181da085206ac0d51926319c2fc8c8e840b145410246918a321ad232ac0350335140e0c98038805300a41cd8915029a27547d089e0873700a4187802913c200a44f884dd0bb618bc32089c912960d7c051879d13a900a60a683090bb618c40148d1107362434098895e8737140c1cd8029029a18c42ed86430f661c1c3d887110d2225521cdc029029a0d444b8890d1fd6257a036c089010a2f6a014c7bb005218c42ed814d06121f7c0368d110736195438088788cab18c432187b10e221ecc38383630ca91c061ab85c8873718c42ed806d0c861ef439987b30dbe05347958257061234443dd87df0e0204c45328d0d1f660d841b182f114160d5c162808d0142394c0c18ee9073618841ef85908e0300a40a687df124e24e426f85db0c62190c3d987631e56095c38047df829a0c2401486310bb6344449f813114d101be28a806e8f77) (q (ReplayFast.packedGroup 6 0x30e428280fd1852024c61e846900ca228c34d841b02110a3e00180c90242053a0e9c0c90196033419c83e716ed05162798f291875042657c87af012b2ddc07e8ae880c715346d3871a8007192c5bb8093187a03f46148399012630f422f8c3908d2192c5bb8095187e0a3c57c80fb17fe03f46148063028a1c6c001810900ca077c45181d2828b024c61e864b16ee025461f80fb17fe153407e8c2900c6038c35086ed0ce2051461a445f8cca30dc3258b770126117c61e4665812a30fc1478af90c962ddc07d8bff012630f42a680fd1852018c1e982e910be1a8c3af85f91356311461d83c71bca16cc219464b851e09b22dec46718750a5e14b8bb48a5330ec279846712723ca2147c093187a0a3c61c81030a1330a4300841318850e1608a82dc851f024c61e846902022ffc07c8b77012a30fc03188850eb61d643a2874f0d4e3d045da828f00120fc418ac4cb05bb054c5e3428f81f22ddc0808bff1e822ed407180c901220c540d18247834e13cc082c2cb17c90256031810518720a3c5bb8095012630f40818c29073201ac0498c3d08d204240808bff020630a403e88a30d4a0b7204ac28f16ee041461c8063019a032c0628af90a0a2ffc1c28c29048e02541d887af00763902282cb7715f200ec0498c3d08d2038c23186a90ea21d6c24a854519be13cc18ac0e301923d04048853306290a3e08280f901fa2be461482e9186e0a3c20d8c4285d303f461480f915f2024c61e8c3908d2038c06680cb185e16542fc85f3188904160498c3d081e310c0828b7701fa050e3008c28820b2b040668063081e310c2018093187a0ba4614810702062ffc57c86690bea3114082866b2061041661b8093187a0234621806301c6032456085bd217630ec22e8467092a151466f8ceb09e614142ed8be514862ea44e5826f02862f1a031c093187a3104031854b0a8e2ffc61f81071852041461c82e9881e091e0498c3d0c02310a082cc410192032c0668093187a152c5ff833916ee040457c803b00ca041c6148547187e11ac07187990d521d1440882f50f8214a43e48095883630da031cc4100c630e40828b77012a2ffc080866481d305445e3409580fa01ac0498c3d08d6038c04a803f1a8d02561748093187a11ac3258af9020630a416682c9186a309428187590d4e038c0748c0b048e31441a38509012919a6231875a85d331141748c29020619963258af888c71a7c3d742e9812617e461e410580c630e46208093187a03f4614810505d20e662fc8c4485d3310461d80fb17fe078407e8c2901f22be40498c3d019a032c1748c2505921a3c2ca85f285d303f407c80cb16160acc72c4105812630f423580e3092a03ec5ff80f915f2024c61e80e3092e03f461480cd15820b341678c35188a04142218b6d0cda1a5a082c0fd18520b2461282cf188a03e4174406398820e640318c3b020a2ddc07e846318510ba604d82e916150416620839900c630ec33286a90d3e118c614810302091996620839900c630ec1e380c50c962be4081810118522ffc16782c9188a30945708ce301d23d0428b8c0b176a0474123883e8c97024c61e846b01c637843d74509834e2f92031c093187a11ac281875b0eb21a7c3a786a700c630a407e8103020a2dda031c093187a0b341648c35184a14245bb8063186e101440885d1880e2be2031cf291ef613cc27a81a300c62f92284c2f101f22ba40498c3d080a440c61b4503812630f4071849488bf03f422f8c288733024c61e8c4107322ddc07c80fd01f62be4614850308c626ac61d450395f22ffc0498c3d01c6125e032875b0eae1a7c01f800300ed118e0498c3d0bf218046228eb918850e661cc8bff07cf04041f3445f8c0210f62028c4287cf2be401d80e31b050f7e2028c36873301f40498c3d188211ac1cc803f00ca01e457c4399812630f40718d46862b2ed414b8c3a85bf17e4614416182c22f1a16ecf4102d62ed214bc1a3034e2f9408c8f4a84db3b4c57c422383c2077c62081098ce230d2082c7af15f1024e08280ff16ee04245ff8af90076024c38d4217834e0242049c69d0d4e041457c80ff16ee00ec071809283ab3a2c5e341d38dce03bc2a68f4e8327075414b8fd082bf0d8c0af413b84da1bfc40c409f8c76192a024c36f00362c92018c31510a900ae0188e8506be074c08c8087148e028c0d18049013e035c40c825d04b6282c2c384971aea268c1d782df07be10f401580c3084a371c67185d10052178c1998aa70f9a3df43ef8f0d1c362e0204fc04900623a141af81d30232021c0518629013e282c1ef843d1b8e336c1a48fc51d31027e0188e8506be074c08c8087148e09b409d83e70b0e16441ef80390546027a09dc26d05ba0d7c01881d30092291c31481950a124432024c61900923e7a04fcd750e29012602480311d0a0d7c0e98119010e028c50583df087a371c04f8fc50e29027e0188e8506be074c08c808704b60124150818d013d012630c8f990c3a00c4742835f03a604640438a470146035c40c825b141635d424b843d1c2a266c38a4031948e028c28f835f042e00c43348f1b1012117c1ef813b03aa012412d8a0b0322064c2818fd301be35c440c413b80623c6c1ef851f08be04ec46140318062088c28f903f01460d7c1cc813b03aa064c1f084628447291c28f903f0062) (ReplayFast.packedGroup 6 0x133c62080bd0836310c484831317ca01fc19486a90d66134461484cd16ee00ec10b44d18002048c1668c45063230d2266c16b15f201940b48bff02ae2f1c0ee8c3d01ea15fc2678c41017a106c1898be500fe11a419486b3058e117a194cc4307d62be43a2869f0f5e01dc5bb800915d22bd43cd859705c635ca189cc4315f2062c0fd8c3b06261a7c3d78b7715d22bd40dc8d4c8627242400089e1058e038424680e2817b055c5e3816917fe30f40b58af90afe133c620846907d603d40008c37085a010473d83b1185e174c34d869d0d3e1b143538e2516ee0c4c5f281b9017a062c22d828a862715fc26684d103ba019407a807f022a34bc34483130af61e943d18713218e0ca2272c9b10f91128607a854b11ee1b9c2d5445f9ae62bd21efc1a303860f7a1f3c16917fd0f7e7068b768747068c0dc8be500fe076c0b580f500022be403280411cf6350c34d86a107021bb410884930d5e0b1c17b830518510e667c28be4868711542248b7701fa30ea174cd310b3d0b666d5839919aa2ffc175829f17c90a9e2098af91cf61a8c3af8253052f26ac61d888d0b66311423687be851f23140fa80e10e5e08da129c54d0a8e2ffc6738c4083a739ec1d98f050d39052e000814588f61292092c47f0949046e78f84e4820b0bac5f24101899603f66dc87ae81f305945ff40e38bea3112049cb9f05b1001e0ae8bc6800711b42358c4509423102000c00716ee03e457c80fd1852000462081d317fe024c61e80e30202309400182b3161504060f0854b08d620743768f4e8007001c5bb80f915f2019407e8c29000231040e98bff03c2024c61e854b08d6000c310861d0c46038c0658ac104a60a9c59f834317ca30d403f86f4800f000462081d317fe07840498c3d0a9611ac07184950eba1bb41088101176a074c5ff80070192068c0d381048203024c61e80011882074c5ff854b08d6038c02181ab20860242003c4f3000e04945f2814516ee069c0d48bff176a0404083811b00b62c2a08dc00309e6001c0928be5028a2ddc0d48bb50236368a0a2c00309e604945f28007034603ec5ff81a5176a046c83d4125800e068c0498c3d0002310423580030192049455e819b186a0d240f68c25028a2ddc07c80fd01f62be46148bff103a152c1c186ed0e010516001800703462af461a81250192066c1a48c25000231040f68093187a11ac07181451852040c57c806508c6435a0a2c003000e068c09280c903360d2455e8c3505a6000462081ed012630f4071814b15f204045ff854b028a43d20a5c093187a0004620846b01c6019401d87c0800f001c5bb814b17fe0404109ce1b15f100be394802e8297000462081e1012630f42a580e3042205160008c4103c2024c61e854b08d61b9c084c7830a5d02560358c38800f024c61e80011882000c07180f901fa03ec57c8c2917fe01942a5800710a630d41d18383059a16b4373814b0ae62282017c6ef0421001e0498c3d0002310407d8bff0a9603e457c80e3178e16ac37586e70d3e23dc42f810907be30e2000c003012630f407181d317fe0a3c0008c37000e2be442f80410d361a7435086d10d4e1bb40a28be5005e3dec6a1821116ee151407e8cdf185213cc1c18189186a045404a402f84262ddc0e98bff028a2f940d28bb50006046c017907a828b000461b809303a6001c57c885f0d361cd40178003187a0324092819d1eee0512109c001186e024c0e9800715f2217c34d8735005e2ffc0018c3d0192069c14b8be5187604940ce84f31e51001e01781d317fe000c07c8b77000e069c0d58be5176a0494022c051027900be0008c370006074c5ff828f012630f407181a3005e2f94022810301f230a45bb80471ef6344c35586ed0bf231143388c3507460e0c1668897042612cc2a68469187e025e2088c38808b00bc5f281a3000230dc00181d317fe0a3c0498c3d01c62be442f80411c1a1a6c3508d4316ee1b4437680fd042230a42a2838319be30d42798853031204545e3402f8346000461b800303a62ffc14786210c3a188c0498c3d01c6032c560802f15f2019442f8e0d0d3e2ddc07e82e9012e02646148b3f192a309461d8467135100be0d18007800230dc00181d317fe0a3c0498c3d01c6040c07c8c2916ee3dec35586ed0bf231143388dbd186900060178af90002107461f4001805e2be407c8b77020630a400181d317fe0a3c0498c3d01c603242a680450346069c14b8be518762b9c2338659066a0d2400080071d8e3092022c02f15f2000c0e98bff051e024c61e88990dde1d7c1f38045077e221461c43e7812630f40e98bff00060a3c2a6802f15f203e46f48b76851f077c0ee8c35012b214c5e3404581f22ddc001861d0c46031456080450086302c5da811b0ea900be0e98bff012630f40648075051e2f1c0ee802f187e15341cc8c39080a042435086a30dda1d7c7bf83e71876025414bc1ab052d0f9e0498c3d08ce140a1ccc4cb0afd09263b78be4805f074c5ff828f178e077403a80650006024c61e80e3080630e4234850501fa016461482490d3e26a461282530732020c03f8c3b17ca04940174399800601d40e98bff080630e428280fd185201941478bc703ba024c61e846901c60164124869f135230941cc88ad1869092603a8003161604241248e94873301d40e98bff0806))) (q (q (ReplayFast.packedGroup 6 0x2f94076871b109e076c34d8c410d5e11fc0ff805b858e0382028c0551b2a001661d803b186e00e45e380050842102c2128c3f18722be4265804101fa167c5bb87470e96335435182eb0e3626745f28bff09e607bc0934005978e30ec0318c3f000a014402d8af480c700e40b5840915f230e403180fd0b3e2ddc3a38ae915ea335405e8d4c80c700e42048c3908de05ac57c8c4300ce020c01d8c37099e310403181a307ce040623f804118722424033800101da07745a38d8f185e1a6c2cb86d10d5e19c41638c3501c20d940fd8ea117c9018e01c8409187211bc0b58c43010603a434d874115f616542cb8671186a05a45ff88a31c6230a2002cc4312122f1c01d803909ae001426384cb188230e4206806302fe0cc46fd872f0c0d018e57c84d7007630dc0d1819716ee070c0bf4005978e30ec0318039081a30e42cf874719aa05945ff81dd029200142cf87430e7200ec61b83b307ad018e5e38af900c603a434d86c505d60e62074caf90f5e2ba457a8d4d16ed018e01d8c370082068c0cb8b77038606e45ff8be510961c6a01dc039082a10642008c3f15f230e401d8bc70996018c61d80fd0b3e2ddc3a387a119aa02f60dc810480c72be461c8c3f178e132c1a1814a807700e4000803b0892051201dcc3b007205442008c3908322be420a8c3f00761e845bb80fd098a018a01dc03902a22ffc2008c391876106457c8415187e068c01d8063918a310201dc4c505d2149a01ccc3d007630fc01c854d17fe05440318c37007630fc5e380bd010a022c4848b771876310c20f840515f2040461c40bd978e30f401d8c3f017a31040318c3701d230e426582b9083e2be416c8dab09e633541758be50a0e267461d42b9807630fc0748c3d007215344818bfe854b123407040e9987a018c61b8039007630fc2a68bff017a31040fa805d0002101424480e11b4218f4152403980c630dc61e80e902a22f1c01c846908ce30e461d84050116310c0018142807302f462080e903ea018c61b805d007630fc0008039099630e41df840509123794621863d12120384152c5f10e5e259c2c1403981d2018c61b805d007230e415c81e317ca06cc7c24039817a31040fa8063186e017461e8001077e1014203848918862be448480f101c20b1c4fd8be5023206cc7138f83054a00e215cc03b187e30f466c81870d360ae44558af885730594074c063186e00ec61f8c3d17fe03d40748407083e054c61c8c43178e132c234801103ba0b1c0c386e71e4a18041c0828f9eb630a20c3c7410d8a0fc400a8148801303d4000828b08a230ec23384950eb61d6434f874f0e36002421b40e9807605fc08b80bd0f2a310205ec03b187e30f42a3846b017a068c0c38bc702a62be407880e917fe149c1d586ee81d303a40c3c0bd034630f4235803b187e151c0318c3703d6131c0c38af9051e1b14179814917fe00141e54187817a068c61e8063186e101c61c84a101f102f661e846b007630fc2a38063186e061c5ff8151178e0bcc05e828f898e0ae4147843d18710bce26381eb0d8a1e0c561852d17ca13cc14f428f8a8e0a3a15cc0f103d6336447b8cbc830f30f401d8063186e061c61f8bc7098e080c2a3817f080e107c61c8c4311ee0a3e3b985db09cd061e61e80f508d600ec61f854702a62be424a80c183c203d43ad875d092e1a7c37687af1bf21c045bb82f3181635346144063807630fc61e80631882151c23580c117fe061c5e3815315f2085e73d86a30ebe1efa0c3c46b0a8e131c1fa80f50f121d7424a40c1987a018c620846b007630fc2a38151178e131c06081eb17ca0a7c279852d02ca1e1c57c869f1cf503060318c41007630fc61e8151178e2b0c66a86a11cf602f60b28af880c7018c5ff8165000200ec1e9806317fe30fc61e8af908560f7c24487c5117a1f0c1478de480c7018c5e381ff1bd5018e61e803b187e153407a80bd00c62f9408c81fb1eee14a40ce4063818230f401d8c3f0a9a12ac5bb818301ea3c9405e806315f2085c3ad8885092a30e423684670826311461d8c43199222342ed818708c227ca10bc001017a030461e803b187e15342558b77010a060c07a8f2500c62be43a286c90c1e34bc61c84131886061c18c80e2830f0f4c61a8363070630a46a68f8d0572164c1a78a18818330f405e803b187e153407a8ac10dd61ba437787450d4e1d7c3078495187211b46228e2516ee170483d40bd83ba30f401d8c3f0a9a068c44c86eb0dd21d1436486d30d4e183c7bd8c3916ee12240dc8be5022a34bc0c38bcb0f8a13cc2a18201186a3d541b18a2280c7077461e803b187e153407a8001008239ec03186a307021d7c3df846d05f231146df8c28807730f426b816902d6055c5ff8af9178e00ec61c8403081e30dc6218e7b0d361cd410b8c4101822f9405e8142842f39ec351875f0a9611ac3df40c18912062c0fd90d3187502f673d869d0e721a6c3628909008230e40ee806501ea0004560807f022a0bac6978637017a00fc3578c4108da119c6228c3b063217041e38c350646030434482390072016c5138c0a81830ed41db8770817b39ec34d86c51a5e1a8c3af804100020b1c06080bd186a27ac2a58c4109121f4205ec00106ce0b4c5a381a3034e2ddc1589004807705a45ff8157178e07740b58af900ca30f407a84690afe) (ReplayFast.packedGroup 6 0x2ddc5f2804f014e38d4289845a800b01540028bc7022e054c57c8ed300a100267458be4800b004461c80a9187e015400285450002011408c8be5017a002461e840b01d21a6c35086c50dda2b0c620849d0ac60a2c5ff84ab16ed002605e8af9008a004461c8009186e2b04031846d0b82311205ec045002230e456080bd187a104c62185c101c502f6008805d881a30e2022c13f00aa017405e804515f102f6054807502fd01760b28af91da642145bb4051a0f62dda020c0410e35004602a801116ee014405e8bc680a3014402a80050a3602a461f8009186e0fac265849d187a116c21584e517ca059408c8f770ae5004602880050022127461e4051815230fc0048c3700aa00041458b7700ba30ec0288bc702a62be40cb87af01fa1a6c262873502a231042998bff03fe091a028c05d187611bc028405d800201541458b77002230f41f580a9187e00142a2805d178e132c028897d0ac62ffc08a8d3d17c9045647284aa80bb02a461f8009186e01540a98af90f5e1a6c3a086bd1882144c0a2405180aa02a461f8009186e00142a284cb1bda1d1c66a877905d6139c5f288f302322dd2008c0a9187e002461b80050a8a11a40758063092a2be43ad81530e8a183c5e34009815230fc02a800500020024571851b0a2a2ddc0288c39002230ec657844f09ee30f4620856d12fa311407584c5053e05445f284f9178e05d408a85eb1655004602a800100122b8c5bb80050a2a02a461f854508de0ee40088af902a62f1c0b284cb17fe0fc40ee80e702961d1c5c781a719aa1bb45f2908b1e4a0b2c1b381f9186900462378055000200245718b77015230fc00287af01fa1a8c262875f188205242ab8c3c801302a40048c3d08322be402a87a116ee014461c805d187e1ebc34d86c5027a045c08c8bc717ca132c175400980a230e40548c3f00aa000423480110eb61d5c34f80091876070c5bb87af15f2054c0b28bc717fe132c0ee818683871144145401180a230e423480050a8a00443df8af88023014461c80a9187e11a424880050a8a054c0b28bc710ea2ffc265801103ba03d416381870dce3c9417b828e829300142a287be801302a461f8055000a15143a2869f0b3e132c18a8bc715f205443d78bff00122dda028c5d100a201543d08c3d080e2be407881c30eb61a7c6fc8c0b1a9a05220e1c0550f4230f4000828b000a151407880f88373114461d8467080e101457c8c4301e203e43ab86af058e117c1b940a989da0012031c0050a8a085a02ac05500c62ddc0e180050a3a02a40b5c67d0ae9055e2798ce28153055c61b8055187a018c5bb81c307462ffa02ac157186e018c5bb81c317fe06e45f281db000a068c2a2805515f2010402bc0ed19a2084202ac40d000a30e424e8157186e0ec40b58c3f00d6018c5bb81c317fe06e45f281db00fe072402a81a3000a000456080a900ae0adc75b856118163094620804d047a1af43a183850d11015e2a28ac1185203cc10886eb0e8a1af46208057084a305a0abc06316ee070c5ff81b917ca076c0d1800502ae1004136828988322be2136c54501da084437586ed0d3e09b46fc8c0a84db0f1422a8ac10b620acc02b8c29184a25f440e415780c62ddc0e18bff03722f940ed807f034600142a28c3d01ea084437586ef0d3e1d7c1368c3900d611a4692815715f237e407c82f518160c1c6144157987a09b461c846900c62ddc0e18bff000a15140d180f502d6055c61f426d8ba2018c5bb81c317fe06e45f281db000a15140d18c3d01ea0844377875f0dd61a7c03a8df9181603e41838149880a2ba207cc4510b7a1252059c415187d018e03181a30425018e07c8149187a00140318c37016605ac61f81a30a8a101c61c846902af0b740a5c1dd0b56132c0c386e68293018c082c419186d02ce073803a80c7018c07280e701f22be2031c063178e02cc082814597ca00142a287af0d421bb4255815117fd04160a98af881670754031c005008e068c2a280910d561bb42d5803b844e2ffa01ccde917fd00165608039007630dc0028063034605142268b77008e023c57c816b084a10340a98c3f188630e45e383b1099602cc04886a90d4a1d1436488f71d1a0bac6208c4517ca06ec3338288816700e403181a3028a00142268b77007630dc023808f15f2103461c816b187e054c5e384cb0166039c6f68bff0e8e06cc66a8104828b00e40a58004824f17f44ad4063800a00e40008063089a0a2a031c05115f200040b28bff0072103461c816b187e054c5e384cb084a310c002847b007612942ed80630bae29f47e088cc80c7118466086510c32163451585d714ee082c49640519da62dda002c00500a2055c61f4051807630dc002815315f20104028806316ee049c38d80e903862ffa093c005007630dc61d83b30d361cd409381ff03ee31041728be4824f1a6c0318b77000a02f40288c431212000401c800502a600ec26b842f08fa0384163806316ee375c57c8065187630dc56081a3038607240dc8bff0cc22f94076884f03b639346208667188902f608b907a80c700140a9826c80a300140a98af9007630dc61d83b30072102c61c846f00a22ddc3d780fd0d36131439a8c41087211fc0ff8e1e80a330ec01c840b187211bc01d8c37000200140a98af900820194041808500a2068c0e181b917fe)) (q (ReplayFast.packedGroup 6 0x10d405f8c3d028a30fc2a38523000a2ed4719845108a630dc25d89250ada15ac340815912522f1c2ed82091886104c61c40ad811a2ddc21a80bf187a051461f854708d600145da81a31c66114461b804b097602b424a875b0e760f6a056c0bf187a30fc0468b77034610d40a28e3308a230dc0028bb5009635142a3846b030602b405580f501ee2ffc6148159056235345e38c251816131c11e8603096206ba0a2caf901e200e205fc08d16ee000423d844d017e068c1f740bf800202345bb844d08f60fbc0468b77017e3104226847b187e06d45ff8443020b15240028bb5075e0f041e38c37187212ec26283fa817f141c126408d987e00145da8001011a010c05f8bff01ce06ac0e18009188204145f2850703f632bc3098c37097605145e38cb90a8a062a0a2c5070a2605140d083591c7215c2082c0bf17fe070c6208005176a06ac0048c3f0226076c0a481ff02461afc6d98105186e1ba465786d30ff5048e3758122817f02fc57c87af02c205445f24161817e10d40d38c410a0e331421a80bf034e310428381611872121461e80090346144c66181ed178d058621a80bf034e310457c816121522f920b0c005176a06a40b540bf817e103405f8483187e00145da8c3d001206a45f28159178e05848548c4082c303ac23584c702c102fe61f81d5083230dc05f8159178d02fe61c83b1000a2ed426582131bda02fc83a86c70e720f62109c4bb00863c143a142098eda335c35e41d5987230fc0028bb5187a00240d181a917ca05645e381ed041231042a381d483db00145da854503aa31040eec5071eee00d466641d588d207ac09e41c3886a069c0028bb5187e039c0f081ab0a92002410884190dd630dc3a286bd00b9069e57c80e50071065e226840b081a310c57c80ef18520c1c5754187878e379404580010be100e661f8c3b000a2ed457c803d007230f42a3846b02eb378403b41198f061d0423585471876120c2438c39188a13142fa8b290b42209c27385eb0c8614ac1dd8add1a0102460028bb503e207dc1248bfe807330fc57c800108f600e4252847b000a2ed401e8001158211342258b7700ee023c34d81a3035606a439086c517fe2f943b686b71f062f1c1638381071a38b461a833503da0db201cc49d15f2024420b8ae915ea10041838c3916ee046401c8be48123151461f8005176a00f461b84bb00ee1a6c35087410ef21af42748c390816176c62140159b7201da004c005176a00540888bc70226002200ac005176a010c0bf8015080e30f461c8469002a05d461f818701d600145da80430002024435486ad0e8a1afc3af8137092a22142a384d917fe31041fb823f083e310c300859705c630a20c3c175187a03ac0028bb50086024435486bf026e00540028bb5008630f461f8c3b011e2be407580910d5a1d7c233849509b2304c2038c3882ff023c57c41758426107400acc3d186e383457c8005176a010c00a8c3f012e26947bd40159ef61aa435f80eb097636cc00a85b882d700145da8043011d058603e8005176a000408881eb1a7641d416386c70d6e1a9c7a08bfe82a31a74353815082a7159c2524151800a2ed40d488b2828b3efc7a981a0828310d4224844d028a30dc5bb86a90d561a9c03e80e70d921bb40a88be5081a05020a8c005176a135c2488113095609bc73a82eb02c105060a881fb0a0e05020a8cc3900d600145da8001188225f40f080a90d6241d41638bc703ee184a0a5c14b08462be20a5c14b187200145da80ed02a21a6c35086ed02a6068c0d58b77067e141c62088f703a9054e23d8001094a15142ad821103c231020a8c0ed000a3bbc5da414b800a2ed42118af9007a03b46688c3908462be40768005176a00f45f281db034a135c24884350422105403b876f186e1a6c34f8e750e821b1409182eb1bda2f1c0ff897c820b00145da81a5022630fc0a58db3020a2be20a2c005176a11347a08b7682470004309847b000a2ed436a81cf024630a41c582e10b89048e0028bb50226076c36a818909e600043098145188a048c6718c388247076c03f806b08ee048a0a2c2e305de30a40a28c34829700145da81db113230f4076832f186e32bc279876e8293080c00284d702f505160798dbc827b0444798411988ea11ec2a28005176a0004046804302322ffc2b381ef0d6e30fc16384c5028a02bc0f681eb186a2f1c173811f184a04f404881a303360cd40ac8af911c61a6c37e87411bce35f209ecc3f0d521d1435e813c828b30fc44f813d945230da08cc07d08ea01ac0028bb50002078407381ab1a4a084416386eb0c261b240fb8bc7099e41d201cc005176a010c2a281e70352045461f8567007104560028bb5022611d4262878509e632bc61b80bd8d7a408c6d940a9898a133c0b08c3e802300442038011187a2be40788005176a00f4202840300ee310c34d86a10d8a1bb40548909000218042fa8c2904a23112054cc3f0a8a00145da8063188215b43b681f1178d018e0028bb503fe07d40fd8bc717fe2f940d285aa80ab05c457c401189da0042028ce7b1b2626aa008c005002205f461e84130bf6310a008c01102b2011661b8c3d0a8a2be473d86a308661d7c14b4011802214740b540118ada2ffc61b8c3f000a2ed425d81810022104c62186530bb624a2008c1ff000a2ed400081ab034a) (ReplayFast.packedGroup 6 0xb60018bff000e113461e8005176a004461b802d17ca01fc0ed805b011a011402a808b00020b1c0708201186a0b4c1668c2905622344154408d800a2ed40018bff005a2f940ed807f008a0154003844d187a114c0088c370116000478d81d106b2016c16380e1040230d416d82d31952311202dc469076201ac07a804b0d5e3d22016c045000e114c0068ac1005a06fc330855d031500b602a8001011601140fd80e10a0e3ddc4c2801f014a0dec0164045800e113461e8011186e11a40018bff01ea310402781e10a96084424a81a30eb603043a2804515f10156003844d187a11a40018bff01ea00145da84850876310402781e10a96084424a81a3034a1d5c5f288f71f7e2f1a003c00317fe004461b8005176a00040038c3d01ea015406e8465090a310402781e10a9608440d181a51c66029c5f28af9003e39ec0ce869b09e6042202ac05500062ffc0068005176a016c61c8cb1192a13cc2088be50ede2be202dc05500060034002805b15f238cc644808d0aaa09942839024811b016c57c8c891c66015400180050316099428c844480b7001c61e8469002230dc1d8806b00aa148c0018bff01ea00145da804b086a39ec617869b0e821b443e4863300b615140c58be500fe044c0ed81a50f5606240e78687192e12b4185857b19fd016e0038c3d002230dc73d86a10dda11a4035805500062ffc07a808b000a2ed4000806301c20b1c02d8be50a0e111202dc07f03b606944d9405580062ffc0038c3d01ea310423581e10a96013c10881a31c662be461e8011042e30da027c011186e0034375869f1cf62be404b8011186e1bac34f8e7b15f21d14620804581521f22003c00317fe0034204814a80070034000804516ee000c23d844d02a5000e0088c37001a022c0008c3d009e2be403280f11cf61a6c3688055000e30e424183c702ba2f1c00180e1047e1adc0ec81f318822f947648c3508d62b741b482fe8007022c0068c3d009e001c61c8483081e05745e38011186e2be473d869f01b630f457c80f100ca000402d8c3503d20234001838b21ae3092046cc43028630f202dcc43187a0bbc0714007801a001c234800d00aa004461b804f15f239ec34d86c50d3e03c403280011e8a31042af818b047e2f94163807f03c61aca02ac005176a0444003404f82e20032022c005001a00445da804517ca06a40b88af9186e012c047404580fa00340028bb502ba2f1c08880d3188207ac02284af058e013c61c897d099e34ec0728054809f10240064045801a05745e380d3188207ac0028bb50222019c03e8011186e000461e800901d6068c022846b1872120c35b8411081e0b1c68e80e8808b11a401ccf45099e1b3c3a58dec802300340028bb500222ddc2018c39007230f400480eb035606a45ff8be502e22be4471869b02ba2f1c47b80d3188100e620a800c80230044006841b082a30f4621848701c50046228900a801b00e402d800d080e30da006c0110346016c1e38483007200345f280451882079c0028bb5022602345bb8c3f1b661aec36286d10eda06245e384f30882113461e836b017d004602d808d16ee00e40278045188200345f28c3f000a2ed400080a7089a114461e8c370a8e12ec05684e309d2131c31f8011178e20940ac81a517fd02b60028bb502261dd43b98d1f0d8a36cc3b681a501ed016e0468b770072013c0228c41187e00145da80011872131402d80a7089a114461e8c370f923b8c1de405b808a310461f8c39098a25f401c8005176a00345f28113011a2ddc0d180bd186e114420c8c3d0a8e1e1420f84f3188613dc2cb85cb20c229da01cc045188200345f2808d16ee30fc21a800115f200e40a280ef187a30a423d844d032e0c1c61c805b03463bfc08a405b898a00145da87a111e630dc25d811b0d7901160028bb5001a2f94089808d16ee30fc0008ac100b611342288453187a30dc05680a3015e2be473d80f10d3a0e5439c81a5077a2ffc61c823f03ea10cc36c8187008a0a9c2db88df0f9502be02d808d16ee114461b844d187a30fc0028bb5015e30e41de87370e761d043ad860f110a03de5e380bf82b22ffa057c05b011a2ddc05680a3000a2ed461f8451186e12ec025800d17ca044c05f80af000a2ed40d28bff03ea104c0028bb5034a2ffc61f8c370976000462185931c56176c53540bf80b602345bb80ad0146113461e8d4d0a1102b60028bb5187e02345bb805b08a230dc25d804b089a30f40068be50226000405680a5034602be6d986c30e7e0f6a056c005176a30fc25d804b009e2be473d869d0e720f6a02dc05b00463eaa02dc87b186e12140028bb5001a2f94089808d16ee30fc00080a7034636cc35d86d100b62ffc22284f3031202bc0f18395178e02560ac8af880b700145da8c3f001a2f940898db30d7e076c1b58c3d024607fc0a4400d801a310402d81a303b9016e05f8c3d187e02345bb800d188212142838edd186e00145da805b178e04446d986bb0e82183c8548c3880b70034620811f0f2900fe39d875b1109003605f8c3d011a2ddc61f8435000a2ed42a380ad01ee06d45ff81e1020a03d410886eb0dce1b243a6876d178e07dc0068c3708a2110c24180950231003607a854703c20844375874d0d7e1b9c0458435000a2ed40008db30016003408c805b007d03de056808d16ee)))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc0038c3d0a9607840018c3b010600145da8001080e2be403280130372003201fc00b00122ddc0038c3d0a9603d40f08003187600041dc8041186e00fc61f84c5104e1d1c3a286ed0eb6013c44c4041800630ec1dc8007001630f42a580f508e2014424a8af90eb601143a28826807f002c0048b77000e30f42a580f503c2000420e841b06521bac3ad804f042100360d18e448017001c0f08003187600145da800b186e012c01f800d0846102457c8c3901da01dc34f89e0801b30fc0058c37000630ec0028bb5000e01045f28e8b0019010608981a509ea36cc79f859c807f001c021803f00822be2022c0a9000d010620684231872131461f403f808602c41638005176a002c61b804b000630ec0038471007e01dc34d8057187230bc26288f7187e2f1c2108041008a310c61489090186165a02bc005176a0004204847d081630fc621876d12122f1c0708045800630ec0fb87fd0121010e058804315f200145da800b186e012c0018c3b000e11c403b869b0d421d043bc8ded1872102461f85491d39010e0018c3b001630dc1d98007000a2ed4206842318720fe461f404180020b3416482cf186a309462280891ba500fe66a86a1016200145da800b186e012c03b400b8166002c00381e1000a2ed42a48289002700f402b400b800a2ed40d181ab0f422dda003c0031876002c2378467187230f40038401186d001e0038003187630fc0028bb500262be401e871b0d3a1ce425d83b307a9004e0018c3b001611bc61c846700890036002820302f5002e0098c45001a30d40ef8007187e31040018c3b010600145da800100162be401e80ed0e36016434e86a1059a0b4c35386ed1852006c021806303f62ddc2a68be5056230f40d2832f078a30da005c013188a003461a80071882080c002800100ba002c02082d300b6006a005c007187e00145da8067001601ac5e38c39080e30dc25d803e80bb31040038203000a03d407380f3187a2ddc61480850186016e0ff817a808331040098c45091a003461a81df000e30fc0018c3b010600145da80010d661ac4357873b0d4e1b9c0218b77010a01040d28be503f603841718c29070608542a68c3d081a106461c8055877a30da020c1df000630ec04186af0dce1acc39d8899187a10640208c36808700147a08bb48027003461a81df000630ec0418005176a0b6c0098c3700aa2ddc02180e700120a2402cc06500b101560068c3505b6077c0018c3b010600145da805515f2019401e80ed00b3347438d4055802630dc0068c3505b6001c61f8407187201ac02a8419187901560ef80031876020c00080f50a9a3184692875f009f068c07c8e448027001c61f8005176a12ec0098067001600fc5e34045881a30f201fc00318760ecc0028bb500960f5439b873d0e6a1b0421c813709e6068c0d28fbf17c9004e0018c3b0106001c61f800d186a077c16d801315f200fc07a8c3d084a310c02087370e82424c02e4041800630ec1d9800507b22ed201fc0031876020c0ef82db076600145da84bb00961acc39d83d4802701940768d1d008100360038203000a06040028bb5000e30fc0098c3709763104000800d188a332418c8b77010e378c0898be4801b00145da8013186e012c62082010002003423f836f184a080c16a803f05ae021c0428be5039a0c7c5bb87c7096500fe2128c290bee310a009c00d051203b40028bb5007a3104006871b0d3a1a9c0098e3d16ed004e34e8d1f0d361bf434f80ed000a2ed401e80650402000423f836f184a0d8404287a10632290416b81a3188a0b1c614829b147a0a74747801303b6342a006c007187e31040018c3b000a2ed40008c3d001203d42a68b77010a0c64622800d15f200f4028871b186e1a6c35185f900b21bf43af8c2901f23adc1838c2504ce302a006c00916ee001c61f8c3d188200145da800d1872011461b803f0779011661e8001188200245bb8085063231142fa841f18850036000808506323114100848901c20b8416f4007800e3102004c005176a06ac0044007801a000c61d800718720ee4237806b010600145da8001082a107420d8c3d15f2310c07a803d00ee2424194869b0daa1d0436283f30b2e0c6461a81df1146435c612801b03f607fc5f28bc7022606940e78b470d32051a006c0031876001c61c846f00d6020c0028bb5000230dc006847f0846108457c8c4301da30bc6c789090b2e1a6c11186af058e03840fd81ff17ca2f1c0d28100801b30dc0018c3b000e30e41dc846f187a00342138af91cf600b634d8735086d003661b8c3d1872310c0068be503f6004648480010c0217d46148287188900364848003187630f407a8005176a012c1dc846f00d6020c0008113034a00245bb86010bea00346148c4518160b8c18c90f9186a1cdc6948687184a08e415882a8801b000430085f5185231141718d64800f000c61d8403186e0ecc2048c3d01ea10447868af8800700145da800d00062ffc0038b7703560024204800716ee000c5ff8005176a06ac0048011186e012c006814b028205fa003c00317fe013c62081e1000e113461e804f008a068c003844d187a000c5ff804f1882152c235802d187203d400684950822030457c404f805a30e40018bff001a00145da90a908222f9457c81570edd01160018bff01ea3104027854b0421) (ReplayFast.packedGroup 6 0x186c285886d1d1607bc028826100c62a8c18785e51b89018e7ea833280a3011429b8bdf0c3619f433c85150a16121c06585f2808b08c40688515008a0bbc336821e808b07cc02280df06f601cc30d886d1d16145429b850b1f16009c33e82270f9e00d402881710ad61274221404580e6186c068867d00c5010e29b8515008613b44da4043804e14dc28a80431f1601cc30d861910da3a2c022805080c70384276881a80a319f41998f471b69011633e81710ad628a4212858c8087121c2f98f5d090e14dc33e8515001a0bbc30d861d10da010c417834b0f9e00d436584428087121c006861b10da14dc1778f5d0cfa010c221900b006a01147b582270f9d011601180351a2e2222021c5c9036e07f2013c233008a018c29b80710cfa145443e80270086248c33c83790f6a18240284043804e21f402280710a6e145402180c90c1201441024043804e21f4022853700e2034428a84d50c3621b402180db093a0142021c537008a034409a85f2804f21f429b867d004e13ec5ef867905c6042c021402790fa018c02287b500de03441bb835d0cfa14dc1bc865b0216009a022c0630a6e01c433e851501be033406e806510fa11ec24c8901090201140d640658cfa0e8406e80cd01be018c29b80710a2a08b40d6847b090e222c2b586790c3624141c88393006641c40b88e491615018e29b807101a219f428a835b0d6a0194031806700ee142c03580dd08f6121c0cd887d0cf200cc00f85e9072641cc7b282be810f176c553406b80c6034403b806a80c7019433e835b0a6e01c4068828d109a063c0318377010e196c25f802782da009a043c515087e0a0203bc0710a2a0f9466e406b8a2a14dc33e807100ca019c285835b088600d40cd87cf0192088409a85cc80cf186c25b88dd0ced01961ad85370cfa1454436850f124612d46528ae080c719f427d8901097d0176244884280b719fc77b40598bba027a02bc51b1cc501564478d190579014632a8e22809f1edc4c3404b8b2e1f62022cb31013a010e30d8284808318a443b403f80560d4201ec269000100ee01d89771306274c4ee8fa109b639dc4898f2f02560d7c051879d1d0a089c4f6403b805218c44bb835b007a00ec28f80a3044a075c322812b0f66090c3b185c6807700ec01ec8730a7100ee59c814c8073147c1af80a30326035a00ac85711d1004e28d88f28023086c006c53700e60bbc5ef400b84f218f476a40098e4a02ea003c1cd0a4100160048c8118fa2e2462f8bf717a2119c07582d1124d000e2458481085100060048af9000a2ed401e8001001a30dc2008c3d01e201dc351875f000630ec23384051886002c61f800717fe12542a38c4103ea0042006c00b187e00145da800915f200f4000800717fe000c61d8ac10976074c61e840b001a1a743d780e916ee15a4574400d800a2ed40058c3f0976002457c800318760ecc01e8f048017002457c8001000630ec2048403187a003461b40098002101c0058c3f001230f40008003187600145da8c3700960ecc25d83d51dca1cf427987790826310c2ed84e90a8a094a005c00702e22ffa004c40d0003001c5ff800902b22be40028bb50026002c0008003187630e40038bff158203f42cf8b770e961a8c77780ef0ad230a2009c00717fe30f4004801301e20252009c0031876000461c859f0e961a8c0038bff001200145da8eef0129002e00080091872001c5ff8003187600145da800b187a056457c803d01e20052005c001000e2ffc0048003187630e41dc8005176a056457c815d007a30fc07e8b77079a1e8439c80548003001c5ff80091872002c01c8c3f098a310401f8013187a33143e28825000e2ffc0f88003000a2ed40008ba9029e3a2c00f8be51c8e06a40538b76802730e401c8c3f0012001c5ff800b007e056457c8005176a00f400081f1046e130c264800318760ee4237806b0106004c078803b186e01dc26e84d90d361a743a086a71a3e2bec0a78e8b003e043c5f28687027222d42bd830d16ee1a2c3d28ae31ff21c143898e810612275a01fcc39007230fc2628c41000e2ffc0048003187611bc2a28563187a025401dc005176a00f407881748073001c5ff815d0011002e0038bff001205740058c390072068c0038bff001207c40018ba9029e3a2c087803b0a32144201dcc3f098a310426184c915f200145da803d000630ec1dc806b000e2ffc0418cc50f8a30f409380f100ee1a6c34e87410d0e347c57d857b061a04dc34587a509b2136c3828713061227ca01cc0070075002e0038bff02b2002661c800717fe2f1c004800b099605c461f400b800630ec61c800b0b3d00b61a390728017000c61d83b908de41643a14009978e30e40018c3b000a2ed457c803d001600242cf400b80722be45e38c39099e132c6208c3f000a2ed401e8003187630e41dc846f001630f4078802d00ed002e61c800717fe000c61d8cc5001613cc22a853316ee118c3a84039800a2ed457c803d178e04440018c3b18720ee4237800717fe30dc01c8c41002630f466284f3191614ca009c0031876003673d869b0e6a440a005c00717fe157c000812480131d1c3a58cd50d46229483a4007800e002c61e854b01ea000c61d8471000a2ed401f8c39001230dc02583b300a2125457c875b08221cec1a68c3e801300fc61c800b0012)) (q (ReplayFast.packedGroup 6 0x330a03ec61904823e7c290407b85f6041c33f86190c3a3ba405f8d791d160b2c35b86cd00de16442c7841f09be05f2037c6390c7a2a8c2f28c850cd6012a033c67f0e5e0e840704061a006193201fd00d0dae0d54584402f88fe0dc2016c35b0585006e00d802d1dc2006c318862f10d500b63d9802d005e23e4120877d007e239c28b88b0807f01fc0418f6c805f01fc00d87b30e321b7c03e8823101600bc1cd8807102e306c0d8880f007e1f52017c7b30e0e095c7f88806805b00a400dc02d00ce006c409402d8036201c037801b005a207c72a86e30e6209c2016c06f0036003403088168037053400d802f005a019c03088c114ca226c07b877b1ca9018603f807d03620184370886f0e121832030c07f010601f4078401b805e00b400d807f01061fd43fb87ed1c9e1dfc384807a805f01fc041802f0dc21b743848d031eda00b400d87f510922304098883510dd00be016801b00fe01f401780610fea21240d888c0805f006c033807f00fa1f94017883880c3006c3ff807f01063db446587810e3e241c313807f00fa02040d8882d193620cc1ab868d107900b60a6806700fe01f404c80ab005a226c0d8813110b900b604c802d120e19ec05580610c4e019c03f80831caa082c37086e30e121cc47f8860d07120e1c12b82f106c23f5444383571cc60b1427f84fd0ab22f72016c00d0156026403f807d016a1c34371802c816b00343068a6481570034438809900ce21844338e5502621b843b28e8310d5026600d89070cf601843f086271cc6145c00d87e880c30184037407b8fba3fc43f882570eca129c26c87771e1615dc1e985910ff101be00d87fe80c3018403f807d001a05340378a6480c30184483807f0102395436e8d4f18360cf41b088411caa1b943cb8fd50a46211426c909080c3006c033807f00fa01843f2406f9462306a030c83918361c74371802f8362226a016c1b114c9006e4838067003600b41a8802d0c4e068c05580b9016a01ec03f80810c7219ec037901f01f202647ea8f8b05561eb45f88ddd105604a45eb8061088e2fbc279854b005e14ba04cc0f900de407c016867b0c72189c03f8081020204146828be9105601fc04087ad00f604242a08fab038a02645eb80e105c62f9c1c188a68213127c8008ccc820b01fc04080f9005a01bc08087ad00c22fbc3388bf30402407c03d85430a3204141e7809901c20b842fc8be6820b020403f8bf307fa2f8c39588ff111a168c5f541018cf618e415540f980de062c7ea876103f20dfa037c02d0cf618e403f8083010201bc1558bec80df00b4037867b0c4e06fc0e0866080df19ec31c808300fa02041558b7c805b020c03e808101f20404016810500de2df44578fd50ec241e401982ac80df407c082810101f2189c08487ad0c72257c7ea806f133d0426082802d02023f1c7c54105805a040407c807f00fa020408281fb040222bc5a98fc71a090416080802d01f240d431c8627115e1c5474c8ed7006618942a1807d010602045be80df091a12242c2810511fd00b681d80f900fa020c084808116fa0a8c457802d031a040481b410982024082082cb8d04ea2de2080c35f0c4e19ec77940f9814622c200dc01b06be3f3a00dd045209213ac28e86811f9e006c07c856f020206ec0fd8e8902f2109479341018a3a1a04275856f06b2412408081c9191239f400f879502f1040647f807f00fa02045a988af194e3d745a88b630b4616645ad840b16c103e603d851d0ac6197200dcfcf06b223fc28e86810c4e01fc03e8081113a15ac583822b038a06dc5a988af0036329c5b18b510b4622345ad406780ce1bc448340f19c9e1dec0d8406780fe020c03e806701e23c0447588cf1c9e1dfc3c087650dca21640d88805105203e40958e8311c103e678082251d0a22da07bc07f0106393c64c88ba80cf01fc03e80f11e022164033889518361c7437180f7100a06c446740f791fa0d7433f869080cf19fc1aa83750d72238407b8805032a15e473988c7069e19d400d80670e4503de42c807f00fa233c0988d07036103c678088f081df145c66e40b181620532076c4d3065a0d3a075cd8b058903a6190814c81cf18b432187b30f721c1c3c685a506350396476835081c72a94528802b12f5036e0e3865681a707d415240d18816200a063c6270c720f22060c4891bca17843d340bf86b60e9415789b8817b081c7b383a481671dac42b8873005102c638b8a1a815f21e4320827d09c21dcc3a0859f11b102b62a98f35117d02a61718998814b029407880eb158d029657280e516e5027e6ac8a1a813b18ec82340978a3a20ba04ac98f106902463188cee80630224018408f848a258a046c62f13a1022e7b089a080cb03740324077822e0552031c68500c501ce28b895080e329fc31a406f83f20d12035c67f0b99019e116821880cb037c1404063819208d2028c1310952061448e831d0675011682b89f280870f74410402786ba19fc41883a903ea17c2008c2831645003600684ed10d1003600684ed00dd003606885370cfa14540138043045606cc436850f0c36003444580108087009c02185150a6e04740b2867d008a186c30c850b111a01442b58a29160a1794217405182d2009a022c02702d2031a021c5150a6e034432e40278086009c29b867d0a2a01147ea8bdf0cf2) (ReplayFast.packedGroup 6 0x398c50787170e0e1cb410689de81cb29ec4b2802b125a3fac3a98aa680833c04020409582620252020ca7b12ca039453b8041147d03964d38aa714aa29ec4b28feb125a00ac51f40df92fe09a44d340dd8c0a295a020c51b0081033612e8f990735006e00d8f728187006c69c40bf80361a2205ec53b009101f63f9907280c33c042f2403d885a05c421440398c72265c29e856d0c922052017c981135a1c0c4c5402d9af2016a013c7b30e0e021a004c96b007a00a40a68009004e00bc50a8a850bb600b412b89e70c620c44321812b0f661c64479803914b63fac499402d805a3562017c027001205340178a1b00c23fac5044061923600ac501402f829a002401782571ab21c3c3de89d91dc100be33f862906b6258c03d861f0c32160412a827b057a0bec3e9838f00022a4413489e8804f2a344408240801305342ed80090166018449a860514b90026017837506b619fc00480270c3a18f44e380b512021b3405e85bb00b605cc0b784310bca02e403e40bd855e01f454640b58c3a271c37b863d06ea19fc2f9867916121f5a013c00906ea1c9c33f900d0cea123405a84bf004e07ec6db40b586ea19fc3c7805a804f0dd433f835b0f161f4c15788f312c600ea004c3750e4e0d6c33f80b5201a19d43f5848d0c2e002439780270baa07ec84688f2801340341ba867f0cea123400440b586ea1c9c072867f0c3a18644e38ce506fa1bdc0c885d5019a2a34522888280c313b4146403d952a00be278902d151900b64ec8ecc801718f431c8aa70bae09a4005866b005a0532005c61d13720a847748e8b0c720d6c023800b009e19fc31e86790be6037423289010d9a0b2c01783a9016a05bc0b980bc805f18e431e839d0e6600bc2f2857300f900be62c8bc9180a31345dc8c5503d6152c09e402d80420d6c0058639009e18f4030867f154e09a42eb861d0cf200f405f82fd018600b415880df1dd22c247458e2f11f600bc25f807d0d9a17946238bc9182a2e9462d89b718aa2dec0f482590bd6235206fc02106b619fc31e8639154e09a405f804f008e002c1ce82fd0bae030c01682b105e219e42918619130a037c37c82930e92250c5528033160a09fa016c6390c322a94120859115c600b206fc77d152a250c50f864f1505030e17882570b8502fe33f835b009e18e402386790c7a0ea40b781730466087466287d70d9a02d405ec431017317942c5842a816b18e41ad80470cfe0ea4119816f0016013c31e88d700fa179201ec35b05f6248441b400b809e19fc31e86110c363d9c005885b0752037c33c82331985008631e8639154e175c30c86110c3a186c199803d040e223c0458f61001609dc1a580cb0042029c0558a5318dd02ae7cf85e4809718e42a2863d154e02ac49b8931122e209429282690bae250403e825700961c2c38686fb0f260a442ff854e815718e42a280ab141a0cac535877f00fa1c2412b804a8157020c0988a13025a29ca041c131064e3a0c4e28f9b0ed1013e02780030c2203bc037c63914a1000e308804f01de003431e88f304ae000c2fe85d91e56211a001c5db0c22013c07788f304ae01bc31580030106027e0a680999466281a043c09f0299020e30880ef11e6096c31e80610cfe186430e861b1dd226e40cc85a90a0213fc15086790be61b341cb83d08007013c30880ef11e6095c0378639008e19fc31e862b0c3a2a8c2f2803707d2020c77489b909fe0a841578679075217cc0b980028107264c5198a0480df184433f8660809f19fc30889590a2e1982025cff1009e0c82023c0050cfe18f405e80010c22198428b89c90c7218f40238269010d011e28b86390c7a09a455388f304ae3cac0a640058cfe0e9c119867f0c7a02f400289f1007a2a72022ca9704d227b2002c04b0c7a18e433f80bd0002011c02283a7074a080c308866110ae176c00285e500de057464140058cfe148c33c863d00c2087425f84870d9a030c7aa861d00fa02fc15782b7033e01fc641815d000901fe2c58862800b37145e88c79000a31f45c484cf01fa2c72037caa30bca37144f3826b13b9012e33f8047074a148c33c82e30605011655389d5008a149402540478c7a18e433f80bd0002020c1d38203074a011c315806f00fe09a44a640838cfe0e9c10183a50c7a02f4023862b0c7201bc03f800104d2020c7d1826b139d020e33f83a704060e9431e80bd008e18ac31c806f00fe0004134894680ff18f431c8aa712de09ac4b4406f817a01bc0418aa680df0004025826913b63e8c4e6404b807a278a023c67f0c7a011c03f804b00de29ea025c2030c7a18ac025808394ee176c0598cec8097000433f862b0c32187402585d30c8601ec3d98257017e1c1c040826912fd02066ac803d137901fe02382030c7a01fc2da89e5007a2a1a03fc047040619fc31e826b00fe01bc54b407f8406011c135814d0cfe18f431586190c3a01fc2c7804b04ae28944f7407f8ba601ec12b80bf143602cc519407b9f3e0e6a023c2250c7218f433f8aa700de012c12082fb020e018403d807d055e35342c580470d6e372c661832518da31745fa83371389011e33f89010d9a011c11f8862808f31cc5c38c7718fe389402389a48097000431e86190b1a0204366804b0cd601fa040ccc31b4201fe642859b18ed01be31c863d154617940378c850d9a))) (q (q (ReplayFast.packedGroup 6 0xbc25c809b0a4100be016835b003a001c002802700aa003c02e802f0bb6095c0598a7f0c8e1ecc38380310bb605347f88a33121d00c62ed86470f661c1c07440278c7e007433f802d06b6009c1d6825b04ae001c02a87e306f20ddc1b0800f000a090400183810bb641cc03082c120a6072c070805d005e00c40b180b901663cb2018c1a302f2176c26b8a7f001200c4519814c8063286c01884ad142100c653f80b30bb605340388a33142209ac728852501ea076c36d820f11ea3a82013c01d005a096c003800f000a090433f8391004e036c06c8c8c804f176c0078003000a001c1c88203005a007412e825b04ae0d6c02a837906ee0d8412080b320e60b0434984590672115c02e8027007900be2f78fc8804f177c0048a7f0c8e009c01887b30f6214943838711008202040174007801e00b433f835b0006001c3c783a880633b340434027809e009c3234007801e19fc33b803b003a00b412080030f1e150c01f81e503f605b401883e107360c1c003403f805a003c33f86770076001400e862900061e3c2a180cf03fe05e401883c3007e010e1f0839a807f18a42c4905f141500c6007867f003a00ec33a88210e49003e059802d000a00c40228003003a18f430c80470b1a00242ed803f05f635cc12b864d0c5609040078073034201dc0e68b5f0a420344021842500b7117421a805a808700b417e82fb06b619fc021842b12020e7c0ff806a80e7007401680050062011400785db0c8e1ee437d807302f2176c32387b302561c1c31e8619007e095c07440738c32176c31e803f05e2095c03a8294801f00b40028031001e01161ad8eab0089003e00e802d0c7a1864023858d0842000c00485db007e00c417d8d7304ae18ac002800f145e117421a805b0c8e1ecc3838087011a03740a6405b8c861ecc3838087011a24ba007c01d0cfe00b431e8619000600242ed803f00620bec6b982fd04ae0014326824106b6148400781cd10760d84337866d0972191c3d9870700b5003e00e867f005a18f430c80470b1a090400185210346109c21085db007e00c417d8d7305e2095c0028381034206f40bb838f0c8e1ee437d800f088a40942438678801f01cc14a8ed3001e2d1c6a181df169901ce05280731c360a52039cb6f158e416c5b84047803a000c1e983e10012176c05986470f661d8c25e8a3a80870e3c3dd4031805a0d6c0188043008d00c60018009005a0d6c00e8031058219fc30c863d007e095c0668005048218fc02180bb075227f4101816f08ae08740b985db167602e41f586cd01661f5c32385e70f661c1c043826b0082039c0a6404380060024018801d005a186431e803f04ae001432683610cde19b42ed80b30c8e1ecc383804320a612e402dc0870bb605346ac8071092228440468851086a0fac2474043829a00740168619006219b42ed80b30c8e1ecc38380050c7a00fc12b8087000619bc1bc837700120d6c160864d0c56090404c8d59073e3a4422984b9091e0fac42880dd123100c600e86190c7a00fc00280030dee34aa002c01d0cfe00b4120835b00060dd42ed80b30062187430c863d016a00144e38ce5120223ec01f82af0566016c05d816f02e601fc5c88ed3164500fe31f839b0156163a018c01d005a0dd433f835b0006403436b803f106e07ec31087d3069e03340218030805b0074016895880cf17b433940639742173c4aa406186ee019469590530971013e7d68550808b0e74023403b8cee123433a401d80762932008c4790e5e0dd41f6900300c6247a001c011001a000c29c88f304ae0182001c011001a000c0278865008a0d6c2a0853f0cfe145c0a6801d1f5e14e425f86450f661c1c0338257057a0b1404d84b90451019e6ac8f17138101864c98f1713ed013e0a68003008a013c00885db11e6095c79589f6809f19fc28b8cdd0fde185430880730a1a19dc7e584b905fa3a4409d8f88808b00444bb4003802225dc008835506ea0d4c4328003201a150429f85230cfe19d4078800d097e3bd4101822f02e6034c2ed80b300ce0bb40308c5719da0112008c0110112027c1cd862901ee013a044c089013e0e6c12b801109ae176c32387b30e0e0392044c09f0736004407b85db011103de31e872f1042177c3cf88ee8113022412040f180060ffa072c9451ab2253a04fc6290a2e3374016ca2f0bb600b2008c6290cfe300400885d30bbe0224120802c811318a402780b30a2e0e6c12b8a7f013d013e33f835506ea224400186750cee1f4c27f904a805b0534059890c802302cc2ed867f0c523004078835b048203bc840839b005a00441ba834b01ca36da008c0f10cfe420431480ef073600b4600804f1a6e315c008838f190500461ad8c67058238cc008404f86b619fc0018c830cee009429f8541097e1a4c1d4402d86b619fc157802d01b241cc027402d81120d6c33f8375054200b477a800310fe08bc3f340f181e211cc1cd40f184ae053478b894a81cb2af41a488a880e318fc03886430f621c443d987071ab2039444980411a1226f2072c9bf1a12285a017c0e50a4a00ba072c04113121c0c4bf4041947e269c53d8965005624b452a804101ca3fa433d8aa681cb29ec4b2802b125a29540728a771fd6402455340e580821a040598aa6808329ec4b2802b125a29540988041145a18a40728a770a36) (ReplayFast.packedGroup 6 0x2882000c95f0001007e2788000803b19ec000401b800628d200cc5e10001005e00183008027178c00040118c920002007c00312a500367fd80008017265400040098f8a0002003c0011ff6178c5344005800e0002001cf010003000c0a6801700022a8400d8a6e8003000c0068005147219fc00b800f000200240058a1e801f000c0068005147219fc00b80010012287c1aa8375003a1e2c009400b8052004443f40058006002c0028aa10cfa2944007897a800b000c0a68017128627fc537860d0e0e0012005c003143e002c0048aa08017000c50f814d002e29bc4ae832715050026001800d001219f40a680171286002c53740178006038a009c67f0fa5002e0008050800f13bc0038f270bc625da003c681002e13bc78987c51e4e001c0058085003e004a005c01709de1f1479386f31eca002c7c58d05040200340038cc5173e008c0a7853506f62e4c7898b750031002e37980171eca00dc00686390016331c010400b802e13bc3e28f27004a14f47b2814f0016008c7898018804b002c2778f27000e120401180170f8a3c4c31c868117be1d842b78e1d0cbe03ac03686f31c86128c7088018801713bc0038481002e1a042b185650ec21d9c5cf80590be5001e00384ef002e3c9c3798037004a002c7c540258d020302003c4ef004610ac00b805f09de3c9c2c58263001a18e40034023802e003431c8053000e1bcc131401789de005c011810b020e040c17e80c9018a02a431c86810f8a3c9c12f87db013a009c3398024804f3c9c3e280350f86053c00c4023802e02a42778f130609005e31c83e3002e0afc4888023004e13bc34a4027801a14f405e4023802e244434084ef0b4e128c086801789d63c9c3e28f13002e197c15e851d0a360f8c00f8039004e008c29d892b1f15009e2758f130f8a0f8c00b8f27003e00e428d865f057a14747199049001a032c07d802b004e00b47df814f006604841a0402d87c6005c28d851d1c6613ac8248f130f8a3c9c00f80fb00560062013cf270f8a3c4c0138018805715b43e280391e4e38cc3e18de50049009e3e280391e4e1a0442980c70049008e070836f2079007e28e851b1c6618e42b280ff056a155c5ef8f8b1ba6006200bc4ef0d020f8c3b3853b0a7a009c0658017001a18e402480d7012e293200bc3e3001a18e43b3853d0a76009c0658f270f8a3c4c340863f0a8a00a4298809d003e236c76e87a1080a13040b3815b10f2190413e802309ce005c3b987410b3e209c2d7402395b2190413e80af015a21e427380230ee61d042cf88d280472bbc06f859f026604bc1dc80bf0e85007e340809d0f8a008c14c801e80471a0404e849d101a05bc36c401f8a7a3c9c3e28f13001a18e43408e33014e007c011814f0ce610ac662801880530d5c3c540278672038407f889c804b178c789842b0d06053c8158018800f001c1254021800e024a00ec007062d00560038dd08027001c15d400f800e015a005c48b1bb1001e00186270c522a92002c72d04e1000600180010c722a92000c00100de19f431c830f12f6025c13980208007000c0144001800a00040144005829a18e40028007002a002c4b98a490c7227cc308802b0026003a005c00b00dd006e4ff8a8312ba3e72005c63912f6001c31c8611005627fc01080ef0016012a00ac63914dd003e49d80951515001e31c8a6b000e003c31c863d154e27e41348a7d153618442eb85e512f20054547852500163744051866301163162005c02106ea002a00ac6110af2004e0778020801f18e452740078c7229f454d80831282293c31c8a1d13f2184428f897919ba057c51b40058c720052001c02d003a0904000801304ba19fc04b835b00060014003837500223bd43c882fd049e03b2003c0b3000a007401682410002004c33f835b0c5218fc003853b0a7a15842aa800f004a12fc1d4866f0ce212e403c80d50bbe019c05c400f8002001c29e853b003a00b4120801304b619fc002835b11720e9c1d6866f0ce212fc326857d1f99001e00280010ae6001400e802d04820004009825b06b6128c24d80b70c9a01aa002c2330003009c002801d005a095c1cd80a106b63b2c0598007001e19fc314808f00f611cc1f0861f0b0e109c20987a904aa043c11d82bd05f61f4c1c7800118ea31c403483b1009a006a013c14d0bb602cc0038075000a000c32387b30f721c1c3b186fb1ab2286c78b89bd137626fc317826b1ca2224c25685250db6018c14a81db01e6044c24982f50185001e0598027000e0ddc016802f1ae60e4c1c7800506b600c401d812b135e05da01dc01d006228bc2ed86470f661d8c3838005000602c4004860b14021c5c4c84031803a00b412080030a42001c013867f005e176c0028257001e23241bb8d7307260e3c1bc8fc107c200243268a7f00620e7c5ab805a805f00740168005004e003c001802f12c229fc003837906b63b2c25f806500ba10ac26b80090bb6191c3d987070ec600ec09580b10c1605344008311137500ee00e802d000a009c007839b145e00bc003838f07260de41ad8ecb097e019402e842b0b2625c409f85db09ae191c3d887110f661c1c1b0814d012224546b089c2805f010c00e4027800e001400e802d04820d6c013839b057a0b1422c807c804f009c016835b003a096c3f18007000a090400190730582)) (q (ReplayFast.packedGroup 2 0x1c49f800300022932003c011000e053400289f70c1a1c1c39682711531000e0088009000e0534001890b001e25247da800512d900260048011129100262ca800b002e00340048011001d002600e8269000a002417c898d186216fc4ab80151435004e00c800c8023004c00640098022007c00440038006) (ReplayFast.packedGroup 1 0x4c001801114d2004400d89f5000a2a5c0a682f91f6a24f4525800112e9000e008801b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28041 : (runProg 6 (evenMask 217) (s28041,get4 s28041 0) p28041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h56 h64 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4108 u53 53) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z751 71),(R (R Z5532 u38 38) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1845 100),Z7416,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u56 Z2897 56)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4362 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z974 20),(R Z5809 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2013 71),(R Z7761 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z365 71),Z4702,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6813,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2330,Z3522⟩,⟨⟨(R u76 Z598 76),(R (R Z5319 u90 90) u91 91),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1606,(R Z6993 u28 28),Z1606,Z1606⟩,(R u121 Z2542 121),Z3741⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4228 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z794,(R (R (R Z5604 u38 38) u53 53) u117 117),Z794,Z794⟩,⟨(R u100 Z1861 100),(R Z7529 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u121 Z2962 121)⟩,⟨⟨Z292,Z4443,Z292,Z292⟩,⟨Z1051,(R (R Z5848 u53 53) u117 117),Z1051,Z1051⟩,Z2071,Z3355⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6851,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2396 u106 106),Z3606⟩,⟨⟨Z651,(R (R Z5382 u90 90) u107 107),Z651,Z651⟩,⟨Z1652,Z7064,Z1652,Z1652⟩,Z2630,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4275 u90 90) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z825 1),(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1919,(R Z7594 u28 28),Z1919,Z1919⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 Z316 7),(R Z4559 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u118 118),(R Z6410 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R (R Z2161 u46 46) u58 58),Z3417⟩,⟨⟨Z506,(R Z5045 u50 50),Z506,Z506⟩,⟨Z1475,Z6898,Z1475,Z1475⟩,(R u127 Z2443 127),Z3642⟩,⟨⟨Z687,(R (R Z5425 u50 50) u91 91),Z687,Z687⟩,⟨(R u65 Z1692 65),Z7202,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2656,Z3868⟩⟩,⟨⟨⟨Z87,(R Z4319 u91 91),Z87,Z87⟩,⟨(R Z913 u84 84),(R (R Z5768 u50 50) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1975 u118 118),(R Z7695 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u71 Z333 71),(R Z4615 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),Z6780,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2263 u36 36),Z3454⟩,⟨⟨(R u76 Z581 76),(R (R Z5275 u22 22) u106 106),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1553,Z6930,Z1553,Z1553⟩,Z2488,Z3707⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5477 u53 53) u91 91) u107 107) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1750 100),Z7315,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u100 Z2700 100),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4192 u22 22) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z773,(R Z5543 u106 106),Z773,Z773⟩,⟨(R u100 Z1849 100),Z7490,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4388 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z982 20),(R (R Z5819 u53 53) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2021 71),Z7821,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3319⟩,⟨⟨(R u71 Z369 71),(R (R Z4716 u53 53) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),Z6817,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2339,Z3566⟩,⟨⟨Z621,(R (R Z5331 u90 90) u107 107),Z621,Z621⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6999 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2596,Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4247 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z798,(R Z5618 u107 107),Z798,Z798⟩,⟨(R u100 Z1865 100),(R Z7578 u28 28),(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z296,Z4462,Z296,Z296⟩,⟨(R Z1072 u117 117),Z5958,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u57 Z2089 57),Z3375⟩,⟨⟨Z436,(R Z5019 u106 106),Z436,Z436⟩,⟨(R Z1363 u28 28),Z6886,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2408,Z3613⟩,⟨⟨Z657,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),Z657,Z657⟩,⟨Z1656,(R Z7072 u28 28),Z1656,Z1656⟩,Z2638,Z3839⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4283 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R Z5736 u38 38),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1951,Z7612,Z1951,Z1951⟩,Z3117⟩,⟨⟨(R u71 Z320 71),(R Z4570 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z6734,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2197,Z3425⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5216 u22 22) u50 50) u91 91),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1490,Z6902,Z1490,Z1490⟩,Z2461,Z3649⟩,⟨⟨Z695,(R (R (R (R Z5460 u38 38) u53 53) u91 91) u117 117),Z695,Z695⟩,⟨(R u65 Z1700 65),Z7225,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2661,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4334 u91 91) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z926 20),(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1984 7),Z7729,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 Z3247 127)⟩,⟨⟨(R u7 Z337 7),Z4642,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z6795,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2268 u12 12) u36 36),Z3470⟩,⟨⟨(R u76 Z585 76),(R Z5287 u22 22),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1564,Z6934,Z1564,Z1564⟩,Z2500,Z3715⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5484 u53 53) u91 91) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1763 u106 106),Z7334,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u56 Z2831 56),(R Z4079 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4200 u22 22),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z780 u12 12),(R (R (R Z5555 u53 53) u107 107) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1853 100),Z7496,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z269 u38 38),(R (R Z4408 u53 53) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5828 u53 53) u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2030,Z7845,Z2030,Z2030⟩,Z3333⟩,⟨⟨(R u1 Z389 1),(R Z4952 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z6834,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2346 u125 125),Z3572⟩,⟨⟨Z631,(R (R (R Z5363 u38 38) u90 90) u106 106),Z631,Z631⟩,⟨Z1638,Z7032,Z1638,Z1638⟩,(R Z2611 u118 118),Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4258 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z802 76),(R (R Z5634 u53 53) u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1869 100),Z7584,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,Z5978,Z1105,Z1105⟩,(R u57 Z2100 57),Z3384⟩,⟨⟨Z459,(R Z5027 u107 107),Z459,Z459⟩,⟨(R u76 Z1439 76),Z6890,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2426 u63 63),Z3618⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5399 u53 53) u90 90) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z7084,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2644,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4298 u53 53) u90 90) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,Z7621,Z1957,Z1957⟩,Z3121⟩,⟨⟨(R u71 Z325 71),(R Z4584 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z6750,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2209,Z3441⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1498 u125 125),Z6919,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2477 u46 46) u64 64),Z3665⟩,⟨⟨Z701,(R (R Z5466 u91 91) u106 106),Z701,Z701⟩,⟨Z1706,(R Z7255 u28 28),Z1706,Z1706⟩,Z2665,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4343 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z956,(R (R (R Z5792 u53 53) u107 107) u117 117),Z956,Z956⟩,⟨(R u7 Z1992 7),(R Z7744 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u7 Z341 7),Z4667,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z6801,Z1182,Z1182⟩,(R u100 (R u76 Z2288 76) 100),Z3500⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1581,Z6940,Z1581,Z1581⟩,Z2504,Z3722⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5490 u53 53) u91 91) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1787 u36 36),Z7340,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u127 Z2869 127),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4216 u22 22) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,(R Z5566 u50 50),Z787,Z787⟩,⟨(R u100 Z1857 100),Z7515,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z2955 121)⟩,⟨⟨Z288,(R Z4430 u106 106),Z288,Z288⟩,⟨(R Z1044 u22 22),(R (R (R Z5839 u50 50) u53 53) u117 117),(R Z1044 u22 22),(R Z1044 u22 22)⟩,Z2058,Z3341⟩,⟨⟨(R u65 Z418 65),(R Z4970 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6841 u28 28),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R u126 Z2384 126),Z3591⟩,⟨⟨Z644,(R (R Z5375 u90 90) u106 106),Z644,Z644⟩,⟨Z1644,Z7055,Z1644,Z1644⟩,Z2620,Z3789⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4263 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,(R (R Z5648 u53 53) u117 117),Z811,Z811⟩,⟨(R Z1897 u53 53),(R Z7590 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u7 Z310 7),(R (R Z4554 u106 106) u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1116,Z6002,Z1116,Z1116⟩,(R (R Z2131 u106 106) u107 107),Z3390⟩,⟨⟨(R Z464 u12 12),(R (R Z5038 u53 53) u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6894,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2431,Z3633⟩,⟨⟨Z683,(R (R (R Z5413 u53 53) u90 90) u117 117),Z683,Z683⟩,⟨(R u1 Z1672 1),Z7105,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2648,Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4307 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z878 20),(R (R Z5759 u106 106) u107 107),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1968,Z7630,Z1968,Z1968⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z329 71),(R (R Z4598 u50 50) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z6757,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2243,Z3447⟩,⟨⟨(R u76 Z577 76),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 Z1536 126),Z6923,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2484,Z3690⟩,⟨⟨Z705,(R (R Z5473 u91 91) u107 107),Z705,Z705⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z7297 u28 28),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,(R u20 Z2675 20),(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R (R Z4353 u53 53) u91 91) u117 117),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5798 u53 53) u107 107) u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1997 7),(R Z7752 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z6808 u28 28),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,(R (R Z2318 u46 46) u61 61),Z3509⟩,⟨⟨(R u76 Z594 76),(R (R Z5301 u22 22) u50 50),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u127 Z1589 127),Z6965,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u57 Z2521 57),Z3729⟩,⟨⟨(R u71 Z745 71),(R (R Z5497 u50 50) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,Z7398,Z1791,Z1791⟩,(R u56 Z2888 56),(R Z4099 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,(R Z5534 u38 38),Z758,Z758⟩,⟨(R u100 Z1846 100),Z7418,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R u56 Z2903 56) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4378 u38 38),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z976 20),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2016 71),(R Z7764 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z366 71),Z4704,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6814,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2332,Z3524⟩,⟨⟨Z599,(R (R (R Z5321 u50 50) u90 90) u91 91),Z599,Z599⟩,⟨Z1614,(R Z6994 u28 28),Z1614,Z1614⟩,(R u121 Z2547 121),Z3750⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4231 u22 22) u50 50),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z795 76),(R Z5610 u106 106),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1862 100),Z7552,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2963 121)⟩,⟨⟨Z293,(R Z4446 u50 50),Z293,Z293⟩,⟨Z1054,(R Z5855 u50 50),Z1054,Z1054⟩,(R u100 Z2074 100),Z3359⟩,⟨⟨(R u65 Z428 65),(R (R Z5012 u106 106) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1353,Z6879,Z1353,Z1353⟩,Z2401,Z3609⟩,⟨⟨Z652,(R (R Z5383 u90 90) u107 107),Z652,Z652⟩,⟨Z1653,Z7068,Z1653,Z1653⟩,Z2632,Z3833⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4278 u90 90) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z827 1),(R (R Z5723 u38 38) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1920 u117 117),(R Z7595 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z317 7),(R Z4562 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u118 118),Z6713,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2191,Z3420⟩,⟨⟨Z509,(R (R Z5052 u53 53) u117 117),Z509,Z509⟩,⟨Z1484,Z6899,Z1484,Z1484⟩,(R Z2449 u107 107),Z3644⟩,⟨⟨Z689,(R (R (R Z5427 u53 53) u91 91) u117 117),Z689,Z689⟩,⟨(R u65 Z1694 65),Z7204,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2657,Z3875⟩⟩,⟨⟨⟨Z88,(R (R Z4326 u38 38) u91 91),Z88,Z88⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5769 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1976 u118 118),Z7718,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u127 Z3243 127)⟩,⟨⟨Z334,(R Z4616 u107 107),Z334,Z334⟩,⟨(R u71 Z1165 71),Z6782,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2264 u12 12) u36 36),Z3456⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1554,Z6931,Z1554,Z1554⟩,Z2489,Z3708⟩,⟨⟨(R u7 Z716 7),(R (R Z5479 u91 91) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1751 100),Z7320,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u100 Z2706 100),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4195 u22 22) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z774,(R (R (R Z5547 u53 53) u106 106) u117 117),Z774,Z774⟩,⟨(R u100 Z1850 100),(R Z7491 u28 28),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4396,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z983 20),Z5821,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2022 71),Z7822,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3321⟩,⟨⟨(R u71 Z370 71),(R (R Z4931 u22 22) u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z6829 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2342 u125 125),Z3568⟩,⟨⟨Z625,(R Z5332 u90 90),Z625,Z625⟩,⟨Z1633,(R Z7000 u28 28),Z1633,Z1633⟩,Z2602,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4254 u90 90) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z799,(R (R Z5619 u50 50) u107 107),Z799,Z799⟩,⟨(R u100 Z1866 100),Z7581,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z3018⟩,⟨⟨(R u7 Z302 7),(R (R Z4514 u38 38) u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1073 u117 117),Z5962,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R u57 Z2091 57),Z3376⟩,⟨⟨Z440,(R Z5022 u107 107),Z440,Z440⟩,⟨(R Z1364 u28 28),Z6887,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2422 u63 63),Z3614⟩,⟨⟨Z663,(R (R Z5388 u90 90) u107 107),Z663,Z663⟩,⟨Z1657,Z7073,Z1657,Z1657⟩,Z2640,Z3840⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4294 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R (R Z5738 u38 38) u50 50),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1952,Z7614,Z1952,Z1952⟩,Z3118⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4575 u53 53) u106 106) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z6735,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2198,Z3427⟩,⟨⟨(R Z518 u12 12),(R (R (R (R Z5218 u22 22) u53 53) u91 91) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1495 u125 125),(R Z6907 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2463,Z3651⟩,⟨⟨Z696,(R (R Z5462 u38 38) u91 91),Z696,Z696⟩,⟨(R u65 Z1701 65),(R Z7248 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2662,(R Z3911 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4335 u91 91) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,(R (R Z5777 u50 50) u106 106),Z932,Z932⟩,⟨(R u7 Z1986 7),(R Z7734 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u7 Z338 7),Z4643,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z6796 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u100 Z2285 100),Z3471⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1574,(R Z6936 u28 28),Z1574,Z1574⟩,Z2501,Z3716⟩,⟨⟨(R u7 Z723 7),(R Z5486 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z7336,Z1765,Z1765⟩,(R u56 Z2832 56),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4203 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z782,(R Z5557 u107 107),Z782,Z782⟩,⟨(R u100 Z1854 100),Z7497,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u121 Z2951 121)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4414,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u20 Z995 20) u28 28),Z5830,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u56 Z2038 56),Z7851,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3335⟩,⟨⟨(R u1 Z392 1),(R (R Z4960 u50 50) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),Z6835,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R Z2347 u125 125),Z3574⟩,⟨⟨Z632,(R (R (R Z5367 u38 38) u50 50) u90 90),Z632,Z632⟩,⟨Z1640,Z7037,Z1640,Z1640⟩,(R Z2612 u118 118),Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4259 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z803 76),Z5636,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u100 Z1870 100),Z7586,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4540 u38 38) u53 53) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,Z5986,Z1108,Z1108⟩,(R u57 Z2102 57),Z3385⟩,⟨⟨Z460,(R Z5030 u50 50),Z460,Z460⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6891 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R Z2427 u63 63),Z3619⟩,⟨⟨Z679,(R Z5401 u90 90),Z679,Z679⟩,⟨(R u1 Z1666 1),Z7096,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2645,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4299 u53 53) u90 90) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5755 u50 50) u106 106) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1959,Z7622,Z1959,Z1959⟩,Z3123⟩,⟨⟨(R u71 Z326 71),(R Z4590 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z6751,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2210,Z3443⟩,⟨⟨(R u76 Z574 76),(R (R Z5241 u22 22) u50 50),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1499 u125 125),Z6920,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2480 u46 46) u64 64),Z3666⟩,⟨⟨Z702,(R (R (R Z5467 u50 50) u91 91) u106 106),Z702,Z702⟩,⟨Z1712,Z7293,Z1712,Z1712⟩,Z2666,(R Z4054 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4346 u50 50) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5794 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1993 7),(R Z7745 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u7 Z342 7),Z4668,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1187 20),Z6802,(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2295,Z3501⟩,⟨⟨(R u76 Z591 76),(R Z5296 u22 22),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1582,Z6941,Z1582,Z1582⟩,Z2505,Z3725⟩,⟨⟨(R u71 Z739 71),(R Z5492 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1788 u36 36),Z7342,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2874 u117 117) u120 120),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4220 u22 22) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z788,(R (R Z5568 u53 53) u117 117),Z788,Z788⟩,⟨(R u100 Z1858 100),Z7516,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u121 Z2956 121)⟩,⟨⟨Z289,(R Z4431 u106 106),Z289,Z289⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5841 u50 50),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,(R u100 Z2061 100),Z3351⟩,⟨⟨(R u65 Z421 65),Z4971,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6844 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u126 Z2388 126),Z3593⟩,⟨⟨Z646,(R (R (R Z5376 u50 50) u90 90) u106 106),Z646,Z646⟩,⟨Z1646,Z7056,Z1646,Z1646⟩,Z2623,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4270 u38 38) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,(R Z7591 u28 28),Z1899,Z1899⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z312 7),(R (R Z4555 u106 106) u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1119,Z6022,Z1119,Z1119⟩,Z2151,Z3412⟩,⟨⟨(R u76 Z467 76),Z5040,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6895,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u127 Z2435 127),Z3635⟩,⟨⟨Z684,(R (R Z5421 u91 91) u106 106),Z684,Z684⟩,⟨(R u1 Z1674 1),Z7124,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2649,Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4314 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,(R (R Z5762 u50 50) u106 106),Z897,Z897⟩,⟨(R Z1971 u118 118),Z7632,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z330 71),(R Z4602 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z6759,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2245,Z3449⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1541 126),Z6925,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2485,Z3691⟩,⟨⟨(R u7 Z707 7),(R (R Z5474 u91 91) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1738 u36 36) u38 38) u50 50),Z7298,(R (R (R Z1738 u36 36) u38 38) u50 50),(R (R (R Z1738 u36 36) u38 38) u50 50)⟩,(R u56 (R u20 Z2684 20) 56),(R Z4062 u91 91)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4354 u53 53) u91 91) u117 117),Z194,Z194⟩,⟨(R Z969 u91 91),(R (R Z5802 u50 50) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2007 71),(R Z7753 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u71 Z362 71),(R Z4686 u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,Z6809,Z1210,Z1210⟩,(R (R Z2320 u46 46) u61 61),Z3512⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u127 Z1594 127),Z6969,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u57 Z2522 57),Z3733⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5499 u53 53) u91 91) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1792 100),Z7400,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u56 (R u54 Z2890 54) 56),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4115,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z762,(R (R Z5536 u38 38) u50 50),Z762,Z762⟩,⟨(R u100 Z1847 100),Z7421,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4382 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z977 20),(R Z5817 u50 50),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2018 71),(R Z7766 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z367 71),(R (R Z4714 u53 53) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6815,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2334,Z3563⟩,⟨⟨Z609,(R (R (R (R Z5323 u53 53) u90 90) u91 91) u117 117),Z609,Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6997 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2548 121),Z3752⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4240 u22 22) u53 53) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z796 76),(R (R (R Z5613 u53 53) u106 106) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u100 Z1863 100),(R Z7568 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z294,Z4450,Z294,Z294⟩,⟨Z1060,(R (R (R Z5858 u50 50) u53 53) u117 117),Z1060,Z1060⟩,(R Z2080 u120 120),Z3372⟩,⟨⟨(R u65 Z430 65),(R Z5014 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z6884,Z1358,Z1358⟩,Z2402,Z3610⟩,⟨⟨Z653,(R (R (R Z5384 u50 50) u90 90) u107 107),Z653,Z653⟩,⟨Z1654,Z7069,Z1654,Z1654⟩,Z2634,Z3835⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4279 u90 90) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1921 u117 117),(R Z7596 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4564 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u118 118),Z6715,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2194,Z3422⟩,⟨⟨Z512,(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),Z512,Z512⟩,⟨Z1485,Z6900,Z1485,Z1485⟩,Z2454,Z3645⟩,⟨⟨Z692,(R Z5429 u91 91),Z692,Z692⟩,⟨(R u65 Z1695 65),Z7216,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2658,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4330 u91 91) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z919 20),(R (R (R Z5770 u53 53) u106 106) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1977,Z7723,Z1977,Z1977⟩,(R u127 Z3244 127)⟩,⟨⟨(R u7 Z335 7),Z4630,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z6788,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2266 u12 12) u36 36),Z3458⟩,⟨⟨(R u76 Z583 76),(R (R Z5280 u22 22) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1555,Z6932,Z1555,Z1555⟩,Z2495,Z3710⟩,⟨⟨(R u7 Z719 7),(R Z5481 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1754 100),(R Z7322 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R Z2714 u84 84) u120 120),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4196 u22 22) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z778,(R Z5549 u106 106),Z778,Z778⟩,⟨(R u100 Z1851 100),Z7494,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z2947 57)⟩,⟨⟨Z247,Z4402,Z247,Z247⟩,⟨(R u20 Z986 20),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2023 71),Z7842,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3326⟩,⟨⟨Z386,(R (R (R Z4933 u22 22) u53 53) u117 117),Z386,Z386⟩,⟨(R u57 Z1244 57),Z6832,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2344 u125 125),Z3569⟩,⟨⟨Z628,(R (R (R Z5336 u53 53) u90 90) u117 117),Z628,Z628⟩,⟨Z1635,Z7016,Z1635,Z1635⟩,(R Z2607 u118 118),Z3757⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4255 u90 90) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z800,(R Z5620 u107 107),Z800,Z800⟩,⟨(R u100 Z1867 100),Z7582,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z303 7),(R Z4522 u38 38),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1075 u117 117),Z5970,(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u57 Z2095 57),Z3380⟩,⟨⟨Z447,(R Z5024 u107 107),Z447,Z447⟩,⟨(R Z1365 u28 28),Z6888,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2423,Z3615⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5392 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1658,Z7078,Z1658,Z1658⟩,Z2642,Z3841⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4296 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,Z7616,Z1954,Z1954⟩,Z3119⟩,⟨⟨(R u71 Z322 71),(R Z4582 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z6737,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2204,Z3428⟩,⟨⟨Z519,(R (R Z5220 u22 22) u91 91),Z519,Z519⟩,⟨(R Z1496 u125 125),Z6908,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2472,Z3661⟩,⟨⟨Z699,(R (R (R Z5464 u91 91) u106 106) u107 107),Z699,Z699⟩,⟨(R u65 Z1703 65),(R Z7250 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2663,(R Z3915 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4338 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R Z5781 u106 106),Z935,Z935⟩,⟨(R u7 Z1987 7),(R Z7738 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z4658 u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z6799,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u100 (R u76 Z2286 76) 100),Z3472⟩,⟨⟨(R u76 Z588 76),(R (R Z5292 u22 22) u50 50),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1577 u63 63),Z6937,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2502,Z3718⟩,⟨⟨(R u7 Z725 7),(R (R Z5488 u50 50) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1779,Z7337,Z1779,Z1779⟩,(R (R Z2851 u53 53) u63 63),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4214 u22 22) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z783 u12 12),(R Z5560 u50 50),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1855 100),Z7499,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4415,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5833 u53 53) u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,(R (R Z2052 u36 36) u38 38),Z3337⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4962 u53 53) u91 91) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z6837,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2377 126),Z3579⟩,⟨⟨Z635,(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),Z635,Z635⟩,⟨Z1642,Z7038,Z1642,Z1642⟩,Z2613,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4260 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z804,(R (R (R Z5639 u50 50) u53 53) u117 117),Z804,Z804⟩,⟨Z1871,(R Z7588 u28 28),Z1871,Z1871⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z308 7),(R Z4546 u38 38),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1113,(R Z5990 u28 28),Z1113,Z1113⟩,(R u121 Z2126 121),Z3386⟩,⟨⟨(R Z461 u12 12),(R (R Z5032 u53 53) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1447,Z6892,Z1447,Z1447⟩,Z2429,Z3620⟩,⟨⟨Z680,(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),Z680,Z680⟩,⟨(R u1 Z1668 1),(R Z7097 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2646,Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4300 u53 53) u90 90) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R (R Z5756 u106 106) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1963,Z7625,Z1963,Z1963⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z327 71),(R Z4594 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z6753,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2212,Z3445⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1530 126),Z6921,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2481,Z3670⟩,⟨⟨Z703,(R (R (R (R Z5469 u53 53) u91 91) u106 106) u117 117),Z703,Z703⟩,⟨(R (R Z1734 u36 36) u38 38),Z7294,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u56 Z2671 56),(R Z4055 u22 22)⟩⟩,⟨⟨⟨Z141,(R Z4350 u91 91),Z141,Z141⟩,⟨(R Z966 u84 84),(R (R Z5796 u50 50) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),(R Z7750 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u7 Z343 7),(R Z4674 u50 50),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z6804,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,Z2310,Z3503⟩,⟨⟨(R u76 Z592 76),(R (R Z5298 u22 22) u50 50),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u127 Z1583 127),Z6942,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2506,Z3726⟩,⟨⟨(R u71 Z740 71),(R (R Z5494 u50 50) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1789 u36 36),(R Z7359 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u56 Z2884 56),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4224 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z790 76),(R Z5575 u50 50),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u100 Z1859 100),Z7518,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z290,(R Z4434 u107 107),Z290,Z290⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5843 u53 53) u117 117),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,(R u100 Z2067 100),Z3352⟩,⟨⟨(R u65 Z422 65),(R (R Z4975 u53 53) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6846 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u126 Z2390 126),Z3595⟩,⟨⟨Z647,(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),Z647,Z647⟩,⟨Z1649,(R Z7058 u28 28),Z1649,Z1649⟩,Z2625,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4271 u38 38) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R (R Z5717 u38 38) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,(R Z7592 u28 28),Z1902,Z1902⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u7 Z314 7),(R (R Z4556 u106 106) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u118 118),Z6030,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R (R Z2157 u46 46) u58 58),Z3413⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5042 u50 50),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6896,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u127 Z2437 127),Z3637⟩,⟨⟨Z685,(R (R Z5422 u91 91) u107 107),Z685,Z685⟩,⟨(R u1 Z1675 1),Z7173,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2651,Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4316 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,(R (R (R Z5764 u53 53) u106 106) u117 117),Z909,Z909⟩,⟨(R Z1973 u118 118),(R Z7649 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4608 u53 53) u107 107) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z6764,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2248,Z3451⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5271 u22 22) u50 50) u106 106),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u126 Z1542 126),Z6926,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2486,Z3692⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5475 u50 50) u91 91) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1741 100),Z7301,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2694,(R Z4063 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4355 u53 53) u91 91) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z971 20),(R (R Z5805 u50 50) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2010 71),(R Z7757 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u71 Z363 71),(R Z4687 u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z6811,Z1222,Z1222⟩,Z2323,Z3517⟩,⟨⟨(R u76 Z596 76),(R (R Z5313 u90 90) u91 91),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u127 Z1595 127),Z6976,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2535 121),Z3735⟩,⟨⟨(R u71 Z748 71),(R Z5501 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1797 100),Z7412,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u56 (R u54 Z2891 54) 56),(R (R Z4106 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4191 u22 22) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z768,(R (R (R Z5538 u38 38) u53 53) u117 117),Z768,Z768⟩,⟨(R u100 Z1848 100),(R Z7446 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4383 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z980 20),Z5818,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2019 71),(R Z7768 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3317⟩,⟨⟨(R u71 Z368 71),(R (R Z4715 u53 53) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6816,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2336,Z3564⟩,⟨⟨Z620,(R (R Z5325 u90 90) u91 91),Z620,Z620⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6998 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2590,Z3753⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4246 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z797 76),(R Z5615 u106 106),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1864 100),Z7574,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z295,(R (R Z4455 u53 53) u117 117),Z295,Z295⟩,⟨Z1070,(R (R Z5864 u53 53) u117 117),Z1070,Z1070⟩,(R u57 Z2086 57),Z3373⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5017 u53 53) u106 106) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),Z6885,(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2406,Z3611⟩,⟨⟨Z654,(R (R Z5385 u90 90) u107 107),Z654,Z654⟩,⟨Z1655,Z7070,Z1655,Z1655⟩,Z2635,Z3837⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4282 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u117 117),Z7603,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z319 71),(R (R Z4566 u50 50) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,Z6716,Z1129,Z1129⟩,Z2196,Z3424⟩,⟨⟨(R Z514 u12 12),(R (R Z5215 u22 22) u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1487,Z6901,Z1487,Z1487⟩,Z2459,Z3647⟩,⟨⟨Z693,(R (R (R Z5439 u53 53) u91 91) u117 117),Z693,Z693⟩,⟨(R u65 Z1698 65),(R Z7217 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2660,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4331 u91 91) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z924 20),(R Z5772 u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1981 7),Z7728,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u7 Z336 7),(R (R Z4635 u53 53) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z6793,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2267 u12 12) u36 36),Z3469⟩,⟨⟨(R u76 Z584 76),(R (R Z5283 u22 22) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1558,Z6933,Z1558,Z1558⟩,Z2498,Z3713⟩,⟨⟨(R u7 Z720 7),(R (R Z5482 u50 50) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z7332,Z1757,Z1757⟩,Z2825,(R Z4078 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4199 u22 22),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u12 12),(R Z5554 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1852 100),Z7495,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z268 u22 22),(R (R Z4406 u53 53) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u20 Z989 20),(R Z5826 u50 50),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2024,Z7844,Z2024,Z2024⟩,Z3328⟩,⟨⟨Z387,(R (R (R Z4948 u53 53) u90 90) u117 117),Z387,Z387⟩,⟨(R u57 Z1245 57),Z6833,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2345 u125 125),Z3570⟩,⟨⟨Z629,(R (R (R Z5348 u53 53) u90 90) u117 117),Z629,Z629⟩,⟨Z1637,Z7026,Z1637,Z1637⟩,(R Z2608 u118 118),Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4256 u90 90) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z801 76),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u100 Z1868 100),Z7583,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z304 7),(R Z4534 u38 38),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,Z5974,Z1103,Z1103⟩,(R u57 Z2099 57),Z3382⟩,⟨⟨Z450,(R (R (R Z5025 u53 53) u107 107) u117 117),Z450,Z450⟩,⟨(R Z1366 u28 28),Z6889,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R Z2425 u63 63),Z3616⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5393 u53 53) u90 90) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1659,Z7082,Z1659,Z1659⟩,Z2643,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4297 u53 53) u90 90) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R (R Z5741 u38 38) u50 50),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1955,Z7618,Z1955,Z1955⟩,Z3120⟩,⟨⟨(R u71 Z324 71),(R Z4583 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),Z6743,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2207,Z3430⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5224 u22 22) u38 38),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1497 u125 125),Z6918,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2475 u46 46) u64 64),Z3663⟩,⟨⟨Z700,(R (R Z5465 u91 91) u106 106),Z700,Z700⟩,⟨(R u65 Z1704 65),(R Z7254 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2664,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4339 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R (R (R Z5784 u53 53) u106 106) u117 117),Z943,Z943⟩,⟨(R u7 Z1990 7),(R Z7739 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u7 Z340 7),Z4666,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z6800,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u76 Z2287 76),Z3475⟩,⟨⟨(R u76 Z589 76),(R Z5293 u22 22),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1578 u63 63),Z6938,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2503,Z3719⟩,⟨⟨(R u71 Z733 71),(R Z5489 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1782,Z7338,Z1782,Z1782⟩,(R u127 Z2868 127),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4215 u22 22) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z785 76),Z5561,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1856 100),(R Z7512 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u121 Z2953 121)⟩,⟨⟨Z287,(R Z4425 u38 38),Z287,Z287⟩,⟨Z1023,(R Z5838 u50 50),Z1023,Z1023⟩,(R u100 Z2057 100),Z3339⟩,⟨⟨(R u65 Z415 65),(R Z4964 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z6839 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2382 126),Z3589⟩,⟨⟨Z637,(R (R (R Z5373 u90 90) u106 106) u107 107),Z637,Z637⟩,⟨Z1643,Z7054,Z1643,Z1643⟩,Z2619,Z3764⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4262 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z808,(R Z5641 u50 50),Z808,Z808⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z7589 u28 28),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z309 7),(R Z4547 u38 38),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,Z5994,Z1114,Z1114⟩,(R u121 Z2128 121),Z3388⟩,⟨⟨(R Z462 u12 12),Z5034,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1461,Z6893,Z1461,Z1461⟩,(R u127 Z2430 127),Z3632⟩,⟨⟨Z681,(R (R (R Z5408 u53 53) u90 90) u117 117),Z681,Z681⟩,⟨(R u1 Z1669 1),Z7100,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2647,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4306 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),Z864,Z864⟩,⟨Z1965,Z7628,Z1965,Z1965⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z328 71),(R Z4596 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R Z6754 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2242,Z3446⟩,⟨⟨(R u76 Z576 76),(R (R Z5261 u22 22) u38 38),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1535 126),(R Z6922 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2482,Z3689⟩,⟨⟨Z704,(R (R Z5471 u91 91) u106 106),Z704,Z704⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),Z7295,(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,(R u56 (R u20 Z2673 20) 56),(R Z4056 u22 22)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4352 u91 91),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5797 u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1996 7),(R Z7751 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4678 u50 50) u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1191 56),Z6807,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R (R Z2316 u46 46) u61 61),Z3505⟩,⟨⟨(R u76 Z593 76),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u127 Z1588 127),(R Z6961 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2507,Z3727⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5495 u50 50) u53 53) u91 91) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u36 36),(R Z7360 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u56 Z2885 56),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4227 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z791 76),(R (R Z5582 u53 53) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1860 100),Z7520,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u121 Z2961 121)⟩,⟨⟨Z291,Z4442,Z291,Z291⟩,⟨(R Z1049 u53 53),Z5845,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u100 Z2069 100),Z3353⟩,⟨⟨(R u65 Z424 65),(R (R Z4987 u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6847 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u126 Z2394 126),Z3596⟩,⟨⟨Z649,(R (R Z5380 u90 90) u106 106),Z649,Z649⟩,⟨Z1650,Z7059,Z1650,Z1650⟩,Z2629,Z3829⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4274 u90 90) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R (R Z5720 u38 38) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1908,(R Z7593 u28 28),Z1908,Z1908⟩,Z3071⟩,⟨⟨(R u7 Z315 7),(R Z4558 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1125 u118 118),Z6350,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R Z2159 u46 46) u58 58),Z3415⟩,⟨⟨Z493,(R (R (R Z5043 u50 50) u53 53) u117 117),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),Z6897,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u127 Z2441 127),Z3641⟩,⟨⟨Z686,(R Z5423 u91 91),Z686,Z686⟩,⟨(R u65 Z1689 65),(R Z7178 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2652,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4318 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5766 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1974 u118 118),(R Z7650 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z332 71),(R Z4614 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z6779,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2254,Z3452⟩,⟨⟨(R u76 Z580 76),(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1546 126),Z6928,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2487,Z3696⟩,⟨⟨(R u7 Z713 7),(R (R Z5476 u91 91) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,Z7303,Z1744,Z1744⟩,(R u100 Z2695 100),Z4066⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4356 u53 53) u91 91) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z973 20),(R (R (R Z5807 u53 53) u107 107) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2012 71),(R Z7760 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u71 Z364 71),(R (R Z4695 u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),Z6812,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2325,Z3519⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1600 u91 91),(R Z6992 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u121 Z2541 121),Z3737⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5504 u53 53) u91 91) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),(R Z7413 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u56 (R u54 Z2894 54) 56),(R (R Z4107 u53 53) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28041 ok28041)
