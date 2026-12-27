import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s37034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 8781587009179482718228) (lf 57349)) (node (lf 15100797085) (lf 981896874993221643) (lf 15100797085) (lf 15100797085)) (node (lf 14161633475) (lf 981886979388424246) (lf 14161633475) (lf 14161633475)) (node (lf 6913024035) (lf 134703329247300) (lf 6913024035) (lf 6913024035))) (node (node (lf 900799099506311300) (lf 3211615) (lf 8560226083593100328986) (lf 900799099506311300)) (node (lf 1400875) (lf 774702704563159064) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 9372062984415078187066) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 6125057697579801018376) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187981) (lf 83572212547608) (lf 7674755353052736733222) (lf 1187981)) (node (lf 1450033) (lf 900805692213329948) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 1117012562409111636) (lf 16040714439) (lf 16040714439)) (node (lf 8523800679) (lf 828743704692031500) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893321) (lf 1138740) (lf 936859785516154954) (lf 10268893321)) (node (lf 12685107373) (lf 94563772039212) (lf 12685107373) (lf 12685107373)) (node (lf 12765696389844703002698) (lf 1103496267847827476) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3482023) (lf 8560199054298754662412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 3277119) (lf 828759098526138390) (lf 1204359)) (node (lf 1008911880251736208) (lf 136348502523988) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 112163609419908) (lf 5772050486) (lf 112163609419908) (lf 112163609419908)) (node (lf 128108608643239) (lf 936859781019861066) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 7305703376888051138596) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 1008889885857595416) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 126456722931776) (lf 14698504387) (lf 14698504387)) (node (lf 1144045712428351662) (lf 7674593206973476683784) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14161191059) (lf 837755301926486044) (lf 7674755355251759988778) (lf 14161191059)) (node (lf 864788446912544912) (lf 105563585773596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 941365585509941392) (lf 16643981398) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1121531563521933496) (lf 8781325796003048243212) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120407060603027) (lf 119852807667723) (lf 8191246189211708604484) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 109955995058228) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999919527894007962) (lf 909811795379175450) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 8191029990041315360788) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 8191291199919214952470) (lf 2483134469)) (node (lf 15235113123) (lf 139646433148939) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 1117015860944044086) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870067985174806694) (lf 5534689829625983565832) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 3219847) (lf 7305793448880598712356) (lf 253969)) (node (lf 103915728511117) (lf 918817892505059352) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871693) (lf 1144024264971305032) (lf 130305886871693) (lf 130305886871693)) (node (lf 958547) (lf 891813890416492552) (lf 958547) (lf 958547))) (node (node (lf 83418980840616371656237074) (lf 94567328546860) (lf 8560145030894435418160) (lf 83418980840616371656237074)) (node (lf 34638307581975) (lf 123155772080156) (lf 34638307581975) (lf 34638307581975)) (node (lf 7986667591) (lf 139654620758136) (lf 7986667591) (lf 7986667591)) (node (lf 1810621) (lf 828753600296828940) (lf 1810621) (lf 1810621))) (node (node (lf 10537361549) (lf 102260219002891) (lf 10537361549) (lf 10537361549)) (node (lf 1581121) (lf 1144019866924613684) (lf 1581121) (lf 1581121)) (node (lf 69825364451407) (lf 101166210785318) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 7453232284685629177876) (lf 3162395) (lf 3162395)))) (node (node (node (lf 73735) (lf 3178833) (lf 7674638252865355120666) (lf 73735)) (node (lf 1035923583015338118) (lf 1144037459110920203) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028805) (lf 109963645616186) (lf 7047028805) (lf 7047028805)) (node (lf 16040960227) (lf 6051207670890045292552) (lf 16040960227) (lf 16040960227))) (node (node (lf 1695883) (lf 702645106632753163) (lf 891813892429758502) (lf 1695883)) (node (lf 4228243499) (lf 119856968712216) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 1008918473160179788) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 7453376393276635529224) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279848181766) (lf 11543085067) (lf 909831590682116158) (lf 84023517546408279848181766)) (node (lf 11585104751532957843482) (lf 94563771793452) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510256153) (lf 1103512759717183496) (lf 6510256153) (lf 6510256153)) (node (lf 1153061708849987774) (lf 855785093665898508) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6375596059) (lf 1008911876090232843) (lf 6375596059) (lf 6375596059)) (node (lf 17248559289) (lf 123151745466420) (lf 17248559289) (lf 17248559289)) (node (lf 9371954918371161129118) (lf 909820591472197674) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309863) (lf 999900282278887444) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3359031) (lf 6272631657866327261206) (lf 286731)) (node (lf 10537345169) (lf 1144026463994478603) (lf 10537345169) (lf 10537345169)) (node (lf 97926090784102505085681668) (lf 918839882200645686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 127555697860712) (lf 1859779) (lf 1859779))) (node (node (lf 106507) (lf 3342687) (lf 6494001601647080685604) (lf 106507)) (node (lf 10994520702000933650442) (lf 8486276976612030644248) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1044945627757707400) (lf 9371864829330008408128) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 7010501413119470108680) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 10201653272) (lf 828759099868315690) (lf 11879456905)) (node (lf 401453) (lf 1116978477548339228) (lf 401453) (lf 401453)) (node (lf 6510223437) (lf 1144037459110920276) (lf 6510223437) (lf 6510223437)) (node (lf 7986667575) (lf 7453151215494289850380) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393365) (lf 102263909990454) (lf 999913478834339920) (lf 12416393365)) (node (lf 12684992669) (lf 1144008871808499756) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825607806998102042) (lf 1103472078725873686) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 8560289126291302236172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3408193) (lf 855785094336987158) (lf 1335435)) (node (lf 2617548835) (lf 119855827861590) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 136347495596086) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288199) (lf 1103509466014089296) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112710479126669) (lf 3539313) (lf 8560081973902582349860) (lf 112710479126669)) (node (lf 11068532859376786292772) (lf 8486340027006813945880) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921869) (lf 9372062987713613070400) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449944145) (lf 7453250292487068925960) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013756563) (lf 85771235786780) (lf 8191291210914331230250) (lf 12013756563)) (node (lf 3691421747) (lf 109961632350236) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 8486511200076538052698) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 6493947545257412608012) (lf 1007675) (lf 1007675))) (node (node (lf 120409073901723) (lf 123154631229494) (lf 8191291226307494019142) (lf 120409073901723)) (node (lf 106115691405471) (lf 442420) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305037) (lf 792723702625468452) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 7674539170375017906196) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 7453223280784909303834) (lf 4630814725)) (node (lf 3557138469) (lf 14630469643) (lf 3557138469) (lf 3557138469)) (node (lf 4899528773) (lf 17046683702) (lf 4899528773) (lf 4899528773)) (node (lf 860263) (lf 6272559592575707807752) (lf 860263) (lf 860263))) (node (node (lf 253963) (lf 3441021) (lf 7674755351953225105444) (lf 253963)) (node (lf 6936768500368374268044) (lf 1008889885857841176) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 123158724870216) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 1044936277747367944) (lf 974931) (lf 974931))) (node (node (lf 702645114753925252) (lf 837764098019508268) (lf 7453376415266868084784) (lf 702645114753925252)) (node (lf 11437512780695877238806) (lf 136349911810076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510272597) (lf 1103466580228128776) (lf 6510272597) (lf 6510272597)) (node (lf 14093884496544902529118) (lf 8560036924712169029644) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 103914386186389) (lf 981886979388424203) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421881) (lf 13422362676) (lf 106115691421881) (lf 106115691421881)) (node (lf 105785658228184424395685918) (lf 1103490771497566246) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293467) (lf 7453250299084138692628) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122439) (lf 3391829) (lf 909828290133966874) (lf 1122439)) (node (lf 3288653861) (lf 16643981323) (lf 3288653861) (lf 3288653861)) (node (lf 5436416009) (lf 102260353433658) (lf 5436416009) (lf 5436416009)) (node (lf 16040878283) (lf 828744803935240200) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433759) (lf 774702708119928856) (lf 1044936279760633894) (lf 1433759)) (node (lf 7449600047) (lf 9150593950447406153752) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 123158993305676) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7674755336560062316552) (lf 1859763) (lf 1859763))) (node (node (lf 83573018345606) (lf 102258474123275) (lf 1071961177267748926) (lf 83573018345606)) (node (lf 105016045559963) (lf 837764094328520748) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120967241) (lf 134702523580428) (lf 8120967241) (lf 8120967241)) (node (lf 17249067201) (lf 936849886958714892) (lf 17249067201) (lf 17249067201))) (node (node (lf 1302683) (lf 1116998269764829248) (lf 1302683) (lf 1302683)) (node (lf 4765294659) (lf 139646433148980) (lf 4765294659) (lf 4765294659)) (node (lf 6510338129) (lf 134702523875376) (lf 6510338129) (lf 6510338129)) (node (lf 3195179) (lf 7674701299961603538964) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 6494001593950499291158) (lf 548899)) (node (lf 15100780689) (lf 119852807913483) (lf 15100780689) (lf 15100780689)) (node (lf 11953868503918762827780) (lf 1008911876090232886) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 61029942616135) (lf 1103509465208782916) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155211) (lf 3359079) (lf 7453232293481722200100) (lf 1155211)) (node (lf 11611234467) (lf 10200973336) (lf 11611234467) (lf 11611234467)) (node (lf 99739700883462732043010058) (lf 981890277923536960) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538181550126) (lf 7674584199774221926408) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14027202705) (lf 1143997877296545816) (lf 936849888971980842) (lf 14027202705)) (node (lf 532529) (lf 85767678771228) (lf 532529) (lf 532529)) (node (lf 123709085573325) (lf 1144040757645852756) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 8781316788803793485836) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 112155286749195) (lf 1071978769453793374) (lf 1269787)) (node (lf 35738356244511) (lf 119858310889516) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066955) (lf 1103489670912180246) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 6051207677487115059220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3522881) (lf 999900282413105174) (lf 1597603)) (node (lf 11208532131) (lf 123151745466379) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 704566) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 5460866824533992112136) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552835717) (lf 3252619) (lf 936849888569327652) (lf 112711552835717)) (node (lf 97318390292621) (lf 105563317338136) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386380) (lf 1008916274136907848) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315726385) (lf 7305703361494888349704) (lf 7315726385) (lf 7315726385))) (node (node (lf 46732801122323) (lf 981870486713761803) (lf 909828291610361904) (lf 46732801122323)) (node (lf 12550824099) (lf 10469670940) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 139652607492186) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 7453178237092054122508) (lf 2105581) (lf 2105581))) (node (node (lf 8043618172539877081226) (lf 126452897726518) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866543) (lf 981886979388424244) (lf 140200551866543) (lf 140200551866543)) (node (lf 1826911) (lf 1103492970386636836) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 7305649324896429572116) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 6494019610548032061466) (lf 13221568645)) (node (lf 11074289796) (lf 1144034161448697946) (lf 11074289796) (lf 11074289796)) (node (lf 57729796874311) (lf 864793388674187322) (lf 57729796874311) (lf 57729796874311)) (node (lf 991337) (lf 7231790284410349322248) (lf 991337) (lf 991337))) (node (node (lf 81605370723245044590002182) (lf 3359103) (lf 7010555472807673069606) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 1143997876692221976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 136352864600136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007667) (lf 7674701293364533772296) (lf 1007667) (lf 1007667))) (node (node (lf 85771907383428) (lf 94567328809004) (lf 7674755358550294872112) (lf 85771907383428)) (node (lf 136352328261784) (lf 864785690750517292) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510272585) (lf 134702523547656) (lf 6510272585) (lf 6510272585)) (node (lf 141304358887615) (lf 7453250294686092181516) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12684861589) (lf 12483387450) (lf 12684861589) (lf 12684861589)) (node (lf 141300197744825) (lf 1144026463994478644) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025195679) (lf 1103496269055787046) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 7453277320681902964756) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3277145) (lf 7453340374375221149722) (lf 1122313)) (node (lf 7046832167) (lf 702645108377616408) (lf 7046832167) (lf 7046832167)) (node (lf 128106595147973) (lf 1144016568389910586) (lf 128106595147973) (lf 128106595147973)) (node (lf 130857723248842) (lf 7453160220494521352200) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1187857) (lf 837753097467133963) (lf 8191210143922015158310) (lf 1187857)) (node (lf 16040468655) (lf 139648178307096) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 139651667968076) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 8191291192222633558024) (lf 958549) (lf 958549))) (node (node (lf 13745439023113) (lf 5637570571) (lf 999906881764573252) (lf 13745439023113)) (node (lf 105015911211163) (lf 8265006130714777223212) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449786155080) (lf 1071933685383413772) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 1157564758855778496) (lf 7674701295563557027852) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10671579287) (lf 109960223178824) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 1117015860944044084) (lf 6644359235) (lf 6644359235)) (node (lf 141302345490641) (lf 1103489672657010736) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326251) (lf 7453376399873705295892) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 8191102048734865047574) (lf 1204357)) (node (lf 15101075601) (lf 123154631229524) (lf 15101075601) (lf 15101075601)) (node (lf 918844288368394372) (lf 13422362678) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029808136231) (lf 999907976779907142) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 3285391) (lf 7453250307880231714852) (lf 1155085)) (node (lf 6862972516324592599178) (lf 864774695634255896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410282221763) (lf 119859653066816) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718415) (lf 7010510420318724866056) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812127763) (lf 85771235524636) (lf 7453340383171314171946) (lf 1812127763)) (node (lf 106114751766673) (lf 7379535384781250838556) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 1035951066443415638) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956185273) (lf 828744804203675660) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590957989897410068490) (lf 9328820278) (lf 7674755366246876266558) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 136350985551916) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253867210) (lf 1103509462121775126) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260685) (lf 828744804740546580) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 7453340372176197894166) (lf 1409359877)) (node (lf 11476983971) (lf 126452897726550) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 14630469686) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394278) (lf 6493884492663606050824) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 7231979450987862016036) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 8265042148516679974936) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 981894675970048072) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657385143260282928) (lf 8560081958509419560968) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 46732801187861) (lf 1035913685262712860) (lf 1071957878195994672) (lf 46732801187861)) (node (lf 1387172460461703188) (lf 10469687324) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12544308434414017740820) (lf 139653010145376) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007261) (lf 8781343810401557757964) (lf 2007261) (lf 2007261))) (node (node (lf 156132597514252) (lf 864793387331960843) (lf 156132597514252) (lf 156132597514252)) (node (lf 1144019871287689374) (lf 105558888153140) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 53332690001951) (lf 1103512761596231716) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277079) (lf 6494001592850987663380) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3440973) (lf 7674611231267590848538) (lf 11074183301)) (node (lf 6912663591) (lf 1035951068658057312) (lf 6912663591) (lf 6912663591)) (node (lf 57729259986953) (lf 8486367067296275890234) (lf 57729259986953) (lf 57729259986953)) (node (lf 16644907238) (lf 8191020976244990836744) (lf 16644907238) (lf 16644907238))) (node (node (lf 1433745) (lf 3473791) (lf 8191147093527231856678) (lf 1433745)) (node (lf 3288719399) (lf 1035911484024733720) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898083468) (lf 1008918473160163404) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023669) (lf 7674728314962298044424) (lf 2023669) (lf 2023669))) (node (node (lf 47832447000599) (lf 981879282806915083) (lf 8560226095687728234544) (lf 47832447000599)) (node (lf 1531963) (lf 11543150636) (lf 1531963) (lf 1531963)) (node (lf 5839069209) (lf 1103492968507588616) (lf 5839069209) (lf 5839069209)) (node (lf 140204310257855) (lf 828759097855049740) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8117414155484147122316) (lf 105562176667712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559225) (lf 126450682986548) (lf 12953559225) (lf 12953559225)) (node (lf 140202699612319) (lf 1103478677137915946) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162407) (lf 855785094202769428) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110511187370117) (lf 3473755) (lf 7674755346455666966554) (lf 110511187370117)) (node (lf 7046733833) (lf 9150287705672744402968) (lf 7046733833) (lf 7046733833)) (node (lf 128106595147913) (lf 126456320278586) (lf 128106595147913) (lf 128106595147913)) (node (lf 130857051963562) (lf 6125012661583527231496) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3288473609) (lf 918817896196046872) (lf 7674728331454972461094) (lf 3288473609)) (node (lf 12819226791) (lf 7084324429206577840156) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 136347495612500) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 6051198665889813790732) (lf 8523817079) (lf 8523817079))) (node (node (lf 1261021641035644936) (lf 9328836660) (lf 936857586492899398) (lf 1261021641035644936)) (node (lf 855787295844155546) (lf 9371810775139363586092) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12691900407449651839000) (lf 1103478675661520916) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3260675) (lf 8560181039900245147660) (lf 3260675) (lf 3260675))) (node (node (lf 14966579351) (lf 1144024265575612488) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 864793387331960886) (lf 15235326147) (lf 15235326147)) (node (lf 17248821457) (lf 1103503966308384816) (lf 17248821457) (lf 17248821457)) (node (lf 3506477) (lf 8191264177221939052564) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 828747003898052630) (lf 155653)) (node (lf 12953313433) (lf 1008918473160097803) (lf 12953313433) (lf 12953313433)) (node (lf 15235375299) (lf 1008908577555300406) (lf 15235375299) (lf 15235375299)) (node (lf 1892579) (lf 134703463465030) (lf 1892579) (lf 1892579))) (node (node (lf 900803497552822404) (lf 3244383) (lf 8781587012478017601562) (lf 900803497552822404)) (node (lf 90067113590792198824411146) (lf 8043555118842196099096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044949476249747652) (lf 109964048269376) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941709) (lf 6272631650169745866760) (lf 1941709) (lf 1941709))) (node (node (lf 11879456909) (lf 981868290979348504) (lf 8191264187117543702566) (lf 11879456909)) (node (lf 3288719405) (lf 85767678754844) (lf 3288719405) (lf 3288719405)) (node (lf 16040845519) (lf 1144034160575987796) (lf 16040845519) (lf 16040845519)) (node (lf 8523800663) (lf 7010429357724455305228) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 126452897726516) (lf 999910180299456586) (lf 12416393367)) (node (lf 12685107357) (lf 981879282807242796) (lf 12685107357) (lf 12685107357)) (node (lf 12765696389844703002650) (lf 1103503964429336596) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3514795) (lf 8781559983183671934988) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3309887) (lf 7010555464011580047382) (lf 1335431)) (node (lf 1008911880251703440) (lf 136348770959444) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1630279) (lf 119852807913526) (lf 1630279) (lf 1630279)) (node (lf 135805726957799) (lf 999910175803162698) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000834017453136196747268) (lf 3441009) (lf 7453277329477995986980) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 10200989720) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 136352327729216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449976937) (lf 8191102041038283653128) (lf 7449976937) (lf 7449976937))) (node (node (lf 10403111059) (lf 864776894657298443) (lf 8191264189316566958122) (lf 10403111059)) (node (lf 105564995960976) (lf 7527172387765978988572) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322190992) (lf 17046683734) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410180968632) (lf 6051225687487578062860) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 120409073885339) (lf 119856096297014) (lf 8560181070686570725444) (lf 120409073885339)) (node (lf 96114251527134608856825886) (lf 112155286749236) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305051) (lf 1103509462390210586) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 6125012668180596998164) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 6272631660065350516762) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 139647305891926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 1144037459110920246) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 5682263782215928414216) (lf 1908841) (lf 1908841))) (node (node (lf 385041) (lf 3375485) (lf 7674737337554715590692) (lf 385041)) (node (lf 130304007577741) (lf 112160387203096) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 8265123239698251857992) (lf 121510062301381) (lf 121510062301381)) (node (lf 958515) (lf 909828288926007304) (lf 958515) (lf 958515))) (node (node (lf 83418980840614172431630340) (lf 94561624227851) (lf 7305793455477668479024) (lf 83418980840614172431630340)) (node (lf 65425170161687) (lf 8486511165991677591580) (lf 65425170161687) (lf 65425170161687)) (node (lf 5839052823) (lf 1103458883646619656) (lf 5839052823) (lf 5839052823)) (node (lf 1153055660864929980) (lf 7305658327697637818380) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 12684861595) (lf 102263910203450) (lf 12684861595) (lf 12684861595)) (node (lf 175926223028272) (lf 109956800512052) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364418591) (lf 134702523793446) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195163) (lf 7674593213570546450452) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3211601) (lf 8191147086930162090010) (lf 188423)) (node (lf 126455045701766) (lf 1144037459983581280) (lf 126455045701766) (lf 126455045701766)) (node (lf 4899512329) (lf 9150485882748046737466) (lf 4899512329) (lf 4899512329)) (node (lf 16040960203) (lf 6124994647185017716744) (lf 16040960203) (lf 16040960203))) (node (node (lf 1302663) (lf 702645114081869848) (lf 909828290939273254) (lf 1302663)) (node (lf 7449468971) (lf 9371927857734559154200) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 13690912844) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 7674737322161552801800) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279781031942) (lf 1116987273641295883) (lf 936853188446388286) (lf 84023517546408279781031942)) (node (lf 11585104749883086422042) (lf 981879282806997036) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120868937) (lf 1103463281961631756) (lf 8120868937) (lf 8120868937)) (node (lf 1153061708313116862) (lf 882806691430170636) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 4228112407) (lf 12886007872) (lf 4228112407) (lf 4228112407)) (node (lf 17248559281) (lf 704564) (lf 17248559281) (lf 17248559281)) (node (lf 1144037465621381278) (lf 1103503965905731626) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408169) (lf 1044936278552674324) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 6493992586751244533782) (lf 548875)) (node (lf 12953297049) (lf 9060401236) (lf 12953297049) (lf 12953297049)) (node (lf 11953832472922519257092) (lf 105558753935414) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859747) (lf 134706147819630) (lf 1859747) (lf 1859747))) (node (node (lf 221195) (lf 3408225) (lf 828753601907441700) (lf 221195)) (node (lf 102816082665643) (lf 83566508015640) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044949476249747592) (lf 12885590080) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8523735143) (lf 7231862342004387381256) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940553) (lf 1035911486239457304) (lf 7453277332776530870314) (lf 14026940553)) (node (lf 35737416605713) (lf 837755296490635292) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510223433) (lf 15435874388) (lf 6510223433) (lf 6510223433)) (node (lf 17114800375) (lf 7674512144379207122956) (lf 17114800375) (lf 17114800375))) (node (node (lf 101715094446217) (lf 105562176487478) (lf 1044949475108126800) (lf 101715094446217)) (node (lf 864795044787617948) (lf 981879282807259180) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 122610379350219) (lf 1103473178237517846) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 8781650055176219508748) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3440961) (lf 891813891356016662) (lf 1597579)) (node (lf 2885984291) (lf 119852807929867) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 139646433132598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288167) (lf 1103512764549021776) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552868493) (lf 3359091) (lf 855785095276511268) (lf 112711552868493)) (node (lf 11068532859376786292748) (lf 9371783742546483036184) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 42336231399437) (lf 918844280784126024) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944113) (lf 828759097586614280) (lf 7449944113) (lf 7449944113))) (node (node (lf 14161240211) (lf 85770967367708) (lf 855785096081817648) (lf 14161240211)) (node (lf 3959857203) (lf 112160655638556) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 9371954915616207143002) (lf 6107619411) (lf 6107619411)) (node (lf 1007725) (lf 828747003226963980) (lf 1007725) (lf 1007725))) (node (node (lf 6862900449933387776138) (lf 1105974) (lf 8560226107782356140102) (lf 6862900449933387776138)) (node (lf 140200686117051) (lf 139646432886836) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101304989) (lf 134702523777060) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 6125057704176870785044) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 6272640667264605274138) (lf 9463472261)) (node (lf 94569074278532) (lf 14630871130) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259987013) (lf 1144040757645852726) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032807) (lf 6493920521460625080328) (lf 8121032807) (lf 8121032807))) (node (node (lf 385035) (lf 3473789) (lf 828755801064947750) (lf 385035)) (node (lf 8707709976289488486564) (lf 10201235480) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 9150593976835685220424) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 1071957875511640072) (lf 974899) (lf 974899))) (node (node (lf 702645114753925252) (lf 864785690750451723) (lf 7674737344151785357360) (lf 702645114753925252)) (node (lf 136902151184537) (lf 139648446742556) (lf 136902151184537) (lf 136902151184537)) (node (lf 5839167561) (lf 1103472077786349576) (lf 5839167561) (lf 5839167561)) (node (lf 14093884496544902529086) (lf 8781397853597086302220) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 103914386186381) (lf 1008908580172857402) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575613) (lf 1117002666804314164) (lf 12953575613) (lf 12953575613)) (node (lf 105785658223678075989245982) (lf 909818392046288934) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326235) (lf 7674611227969055965204) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1237127) (lf 3490133) (lf 936849887898239002) (lf 1237127)) (node (lf 2617548809) (lf 16644137080) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874249) (lf 12482936890) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040878251) (lf 7010438362724686807048) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695903) (lf 83572212269080) (lf 1071957877524906022) (lf 1695903)) (node (lf 11879702699) (lf 9371954879332323426328) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 9150593979034708475980) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 8191264170624869285896) (lf 1728691) (lf 1728691))) (node (node (lf 86871620378758) (lf 102263909990452) (lf 891820490707484740) (lf 86871620378758)) (node (lf 103916399648923) (lf 837764094462738476) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510157849) (lf 909804098797781004) (lf 6510157849) (lf 6510157849)) (node (lf 17249018081) (lf 1044936278015803404) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302679) (lf 1144019867529101376) (lf 1302679) (lf 1302679)) (node (lf 5033730115) (lf 14630469684) (lf 5033730115) (lf 5033730115)) (node (lf 193520556818512) (lf 101166881923120) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244331) (lf 7305793440084505690132) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 828753600967917590) (lf 77978150488493595035746308)) (node (lf 15101075613) (lf 119856096297044) (lf 15101075613) (lf 15101075613)) (node (lf 112713432342723) (lf 12885426230) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616103) (lf 1103512763743715396) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1269899) (lf 3424615) (lf 7674593222366639472676) (lf 1269899)) (node (lf 12550774955) (lf 1035911484024455192) (lf 12550774955) (lf 12550774955)) (node (lf 12175202411205714526218) (lf 12885606464) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114718439) (lf 8560027915313891016712) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 1143997877564981272) (lf 999900283755282474) (lf 1204243)) (node (lf 401425) (lf 1008892084880850972) (lf 401425) (lf 401425)) (node (lf 123709085573321) (lf 14630469718) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583272) (lf 6051207673089068548108) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 50031738724379) (lf 112159514787894) (lf 1071984267011932264) (lf 50031738724379)) (node (lf 69823350956091) (lf 123156845821996) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 1103490770423824406) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 6124994653782087483412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 1044936278686892054) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 123154631229526) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 126450683002934) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 6051162634893771505672) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552966797) (lf 3375481) (lf 999900283352629284) (lf 112711552966797)) (node (lf 95119232770189) (lf 9371810764144247308312) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 13422461000) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047094321) (lf 7453277314084833198088) (lf 7047094321) (lf 7047094321))) (node (node (lf 29139004497941) (lf 1008892084880637963) (lf 936849889374634032) (lf 29139004497941)) (node (lf 12550824083) (lf 1035913683047972892) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 9371981937213971415130) (lf 14698569875) (lf 14698569875)) (node (lf 2105565) (lf 7674539165976971395084) (lf 2105565) (lf 2105565))) (node (node (lf 1286173) (lf 136348770959414) (lf 1286173) (lf 1286173)) (node (lf 140200551866527) (lf 12482723892) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690034775) (lf 1103496268921569316) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 7453223277486374420500) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 828755800259641370) (lf 10000375941)) (node (lf 94569074278532) (lf 15033491552) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 864793388808405050) (lf 44535120453641) (lf 44535120453641)) (node (lf 860233) (lf 7305577260705321746440) (lf 860233) (lf 860233))) (node (node (lf 1187979) (lf 3383707) (lf 7305703377987562766374) (lf 1187979)) (node (lf 8707709976289488437388) (lf 981868287690981400) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 139651399532616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 8191210127429340741640) (lf 811059) (lf 811059))) (node (node (lf 85772108734596) (lf 94567060389932) (lf 8191264192615101841456) (lf 85772108734596)) (node (lf 16644513944) (lf 900814488306352172) (lf 16644513944) (lf 16644513944)) (node (lf 8120967255) (lf 1103486371437723656) (lf 8120967255) (lf 8120967255)) (node (lf 141304358756543) (lf 8191120057635816423436) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14832345237) (lf 1144016568389681163) (lf 14832345237) (lf 14832345237)) (node (lf 12953575601) (lf 5772050484) (lf 12953575601) (lf 12953575601)) (node (lf 140202833862863) (lf 936839990213214246) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473693) (lf 7674638249566820237332) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1677860873) (lf 3359067) (lf 7674701303260138422298) (lf 1677860873)) (node (lf 7046750217) (lf 702645110525100056) (lf 7046750217) (lf 7046750217)) (node (lf 110514274869385) (lf 119859250413626) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857723248810) (lf 7674521149379438624776) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1140957193) (lf 837753102903230488) (lf 8560145025396877279270) (lf 1140957193)) (node (lf 11745452199) (lf 9371981900930087698456) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 123151745466452) (lf 14027448519) (lf 14027448519)) (node (lf 958517) (lf 8560226073697495678984) (lf 958517) (lf 958517))) (node (node (lf 1677910037) (lf 9328820276) (lf 1044942878038360132) (lf 1677910037)) (node (lf 102816351084699) (lf 105564659515436) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691792315561036808216) (lf 1103464382010146836) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3162371) (lf 8191210129628363997196) (lf 3162371) (lf 3162371))) (node (node (lf 12819095707) (lf 981894675969933323) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 15435874356) (lf 13356277955) (lf 13356277955)) (node (lf 15101321425) (lf 1103490772168654896) (lf 15101321425) (lf 15101321425)) (node (lf 3375405) (lf 7674737328758622568468) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 6494019608349008805910) (lf 1335429)) (node (lf 864778000343957648) (lf 1106004) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 918844288368394372) (lf 112155958018102) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 1103503967784779846) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217805837) (lf 3309935) (lf 828759099465662500) (lf 42334217805837)) (node (lf 1417261) (lf 83568521297944) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 9150566950839874437184) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 7231871349203642138632) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 85765531074571) (lf 8191210146121038413866) (lf 10134659219)) (node (lf 864788446912544912) (lf 102265050841116) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085524113) (lf 1117015860944044118) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153058410315284712) (lf 7010438364923710062604) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 102815008792731) (lf 9060401206) (lf 8560199081786545356862) (lf 102815008792731)) (node (lf 34638576148511) (lf 139649520484396) (lf 34638576148511) (lf 34638576148511)) (node (lf 999920078253867162) (lf 765696606900404250) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293453) (lf 7010438369321756573716) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 8191210135125922136086) (lf 2483101701)) (node (lf 12013854883) (lf 136348502523990) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 1117012562409111606) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8781695141208057757862) (lf 828739306377019400) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046286980976582794) (lf 3473785) (lf 7453340379872779288612) (lf 7527046286980976582794)) (node (lf 103915728511141) (lf 109961363914776) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871749) (lf 1008916274136924232) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657385142991847472) (lf 8781442887394336833544) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 46732801122309) (lf 1144000075715018763) (lf 7305766433879904206896) (lf 46732801122309)) (node (lf 1387172460461588500) (lf 1035913683047989276) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 5839151175) (lf 9371981940512506298464) (lf 5839151175) (lf 5839151175)) (node (lf 2007229) (lf 7010501415318493364236) (lf 2007229) (lf 2007229))) (node (node (lf 1279038238836817932) (lf 900822184887795723) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9371810785588751483038) (lf 981890277923356724) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701855) (lf 792724801734443046) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293463) (lf 828753600833699860) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 8191120065332397817882) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1117015861950873696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416069) (lf 9150449853951027707962) (lf 5436416069) (lf 5436416069)) (node (lf 15638249672) (lf 8559955857719852957704) (lf 15638249672) (lf 15638249672))) (node (node (lf 1695889) (lf 3506559) (lf 8560081975002093977638) (lf 1695889)) (node (lf 4228259887) (lf 1116976278525362200) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 13690896460) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 8191237149027105013768) (lf 2007267) (lf 2007267))) (node (node (lf 84022336846697872777953286) (lf 981879286095626284) (lf 8560289146082511536176) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 1144008871808237612) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120885273) (lf 1103496267042521096) (lf 8120885273) (lf 8120885273)) (node (lf 140203773386943) (lf 7453277316283856453644) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302559) (lf 105558888153099) (lf 1302559) (lf 1302559)) (node (lf 12953559217) (lf 136347495596084) (lf 12953559217) (lf 12953559217)) (node (lf 1144037465621479630) (lf 1103489672254357546) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211559) (lf 891813891221798932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110511187435657) (lf 3490139) (lf 8191264180520473935898) (lf 110511187435657)) (node (lf 7046832137) (lf 774702702281457688) (lf 7046832137) (lf 7046832137)) (node (lf 128107132035269) (lf 136351925076026) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 6272586614173472079880) (lf 1941613) (lf 1941613))) (node (node (lf 5435957257) (lf 83571944095768) (lf 7453376409769309945894) (lf 5435957257)) (node (lf 16040452263) (lf 774704903452196892) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 139646433149012) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 6124985642184786214924) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893333) (lf 119852807651339) (lf 999907981276201030) (lf 10268893333)) (node (lf 846779546229620890) (lf 109962706092076) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1794139) (lf 134702523645972) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 8781541968785162420236) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 112155823800331) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 918836583665713206) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564942032) (lf 999895882554654768) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522861) (lf 8781559987581718446100) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548869) (lf 3506485) (lf 7453178242589612261398) (lf 548869)) (node (lf 15100797081) (lf 13690830859) (lf 15100797081) (lf 15100797081)) (node (lf 1613893) (lf 12482723894) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 134704134553680) (lf 15504007363) (lf 15504007363))) (node (node (lf 900803498022609030) (lf 3277151) (lf 8781650062872800903194) (lf 900803498022609030)) (node (lf 10994466657705893576714) (lf 8264916047727113371672) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 936859236700815496) (lf 8265060184905422045248) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941677) (lf 6493992579054663139336) (lf 1941677) (lf 1941677))) (node (node (lf 14026940557) (lf 1008889888475185176) (lf 8560199068592405823526) (lf 14026940557)) (node (lf 4362477615) (lf 10469408796) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 15033172052) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 7231790286609372577804) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094462601) (lf 139646432870411) (lf 1044946176573243466) (lf 101715094462601)) (node (lf 12953559213) (lf 11543412780) (lf 12953559213) (lf 12953559213)) (node (lf 12765696389844702937114) (lf 1103509461987557396) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3547567) (lf 8191291194421656813580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3350935) (lf 7453277321781414592534) (lf 1597575)) (node (lf 1008911880117485712) (lf 139647037456468) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 43435608825923) (lf 123151745450038) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407277777095) (lf 1103509465611436106) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95117487743109) (lf 3457393) (lf 7674638258362913259556) (lf 95117487743109)) (node (lf 59926403915789) (lf 1143997876691976216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 139650862661696) (lf 1679437) (lf 1679437)) (node (lf 7449976913) (lf 8560036922513145774088) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013723795) (lf 918820090991050763) (lf 8560199070791429079082) (lf 12013723795)) (node (lf 105564995944592) (lf 900805693018800156) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322158224) (lf 1144040757645852758) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040507) (lf 6125012663782550487052) (lf 1040507) (lf 1040507))) (node (node (lf 102815008776339) (lf 123154362794038) (lf 8560226106682844512324) (lf 102815008776339)) (node (lf 96114251522628260181950494) (lf 5637586996) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853197) (lf 1103473179177041956) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 6493947549655459119124) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 6493992588950267789338) (lf 2483200005)) (node (lf 1351717) (lf 1008926169741606923) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 15435874358) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 6051198663690790535176) (lf 8121032807) (lf 8121032807))) (node (node (lf 647185) (lf 3391869) (lf 8191246171619522560036) (lf 647185)) (node (lf 103915460010125) (lf 9150503878454858579992) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 119860189937736) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007735) (lf 936849886690279432) (lf 1007735) (lf 1007735))) (node (node (lf 86321931657363) (lf 94567328563244) (lf 7453367408067613327408) (lf 86321931657363)) (node (lf 11437512784544503578662) (lf 9150593952646429409308) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641470487) (lf 1103463281693196296) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089087) (lf 7453232280287582666764) (lf 2089087) (lf 2089087))) (node (node (lf 14832345243) (lf 102263641784378) (lf 14832345243) (lf 14832345243)) (node (lf 21475369022) (lf 109956934729780) (lf 21475369022) (lf 21475369022)) (node (lf 105785658228184424664186958) (lf 101166210834470) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3244315) (lf 8191102047635353419796) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3244369) (lf 882806692369694746) (lf 319495)) (node (lf 126455515504774) (lf 15436144742) (lf 126455515504774) (lf 126455515504774)) (node (lf 57729259970569) (lf 112162668904506) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960171) (lf 6272568599774962565128) (lf 16040960171) (lf 16040960171))) (node (node (lf 1433735) (lf 774702707851493400) (lf 936849888703545382) (lf 1433735)) (node (lf 4228243495) (lf 123155503644696) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 1144026463994560588) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 8191246156226359771144) (lf 2023603) (lf 2023603))) (node (node (lf 711652314142883974) (lf 1144008871808172043) (lf 999903583229689918) (lf 711652314142883974)) (node (lf 94905178124557991190806554) (lf 1008900880973873196) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5704851481) (lf 1103473177566429196) (lf 5704851481) (lf 5704851481)) (node (lf 17249067257) (lf 891813890684928012) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375596055) (lf 12885426187) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 126450683002932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1144036915530023070) (lf 1103512761998884906) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3457321) (lf 1071957876316946452) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 7231862349700968775702) (lf 286739)) (node (lf 15100780697) (lf 5772050443) (lf 15100780697) (lf 15100780697)) (node (lf 11953868501719538221060) (lf 105558888153142) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 1103490773510832196) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 3490145) (lf 7231871364596804927524) (lf 352267)) (node (lf 11745468587) (lf 83568521281560) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249731208) (lf 1116998268757901376) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449927727) (lf 7305649318299359805448) (lf 7449927727) (lf 7449927727))) (node (node (lf 1450129) (lf 1116976279532273688) (lf 891813892698193962) (lf 1450129)) (node (lf 4362477613) (lf 864776894657511452) (lf 4362477613) (lf 4362477613)) (node (lf 101553310987325458780586000) (lf 16643981396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 8191020978444014092300) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393353) (lf 105557411676171) (lf 1071971072872398928) (lf 12416393353)) (node (lf 1564735) (lf 11543429164) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 1103478675795738646) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 8781695091172493295628) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3473729) (lf 909828289865531414) (lf 1335443)) (node (lf 2886000675) (lf 119856096297046) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 119852807929910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 1103509466953613406) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293049477) (lf 3391859) (lf 891813892295540772) (lf 95118293049477)) (node (lf 11068532859376786243596) (lf 7527136356769936703512) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388872717) (lf 112163608428616) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449747505) (lf 7010555456314998652936) (lf 7449747505) (lf 7449747505))) (node (node (lf 7748434236364146507923) (lf 85767678558219) (lf 882806693846089776) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 85767679016988) (lf 3557187619) (lf 3557187619)) (node (lf 6107586627) (lf 126458467762266) (lf 6107586627) (lf 6107586627)) (node (lf 208915397509228) (lf 7010456379322219577356) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 8043492070650799079562) (lf 442379) (lf 8560289163674697580624) (lf 8043492070650799079562)) (node (lf 140200686117039) (lf 864793387331960884) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832738461) (lf 1103489671851704356) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 6493992585651732906004) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 828753601236353050) (lf 10000343173)) (node (lf 11544076450) (lf 1144034161180262490) (lf 11544076450) (lf 11544076450)) (node (lf 40136939708425) (lf 1144050653250650166) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274569) (lf 828743704423596040) (lf 7047274569) (lf 7047274569))) (node (node (lf 647199) (lf 3506557) (lf 7453250308979743342630) (lf 647199)) (node (lf 8707655931444491223180) (lf 1035911484024717336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 9371954905720602493000) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007715) (lf 7305766411889671651336) (lf 1007715) (lf 1007715))) (node (node (lf 85772108734610) (lf 918828887084204043) (lf 8191246178216592326704) (lf 85772108734610)) (node (lf 12886417560) (lf 94561624293420) (lf 12886417560) (lf 12886417560)) (node (lf 8120885333) (lf 1103473177297993736) (lf 8120885333) (lf 8120885333)) (node (lf 14093884496544902398014) (lf 7010528436916257636364) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 121506572230797) (lf 1008908580441292858) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691389105) (lf 112155958018100) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 1103492970520854566) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375389) (lf 828759098391920660) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1368199) (lf 3539285) (lf 999900282681540634) (lf 1368199)) (node (lf 7046750245) (lf 17046683659) (lf 7046750245) (lf 7046750245)) (node (lf 7047028745) (lf 1144016568389894202) (lf 7047028745) (lf 7047028745)) (node (lf 16040681643) (lf 7231799291609604079624) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695919) (lf 83571943850008) (lf 7453340380972290916390) (lf 1695919)) (node (lf 11879702695) (lf 126454038577176) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 126457528238156) (lf 7449731143) (lf 7449731143)) (node (lf 1108019663920054450) (lf 8560199052099731406856) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 86871553228934) (lf 105557411659787) (lf 909834889216999492) (lf 86871553228934)) (node (lf 105015911276715) (lf 102266124582956) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967193) (lf 1071933684980760588) (lf 8120967193) (lf 8120967193)) (node (lf 17249018049) (lf 7305766414088694906892) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564831) (lf 1144019866924613643) (lf 1564831) (lf 1564831)) (node (lf 5033746499) (lf 1117012562409111604) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 855780694075883568) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260715) (lf 7453367392674450538516) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 7453232285785140805654) (lf 1106053)) (node (lf 15100747921) (lf 123154362794068) (lf 15100747921) (lf 15100747921)) (node (lf 112713432342661) (lf 1035933474257109046) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273252903) (lf 936857581996605510) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1400971) (lf 3457383) (lf 8560036937906308562980) (lf 1400971)) (node (lf 12550791339) (lf 1116976278525083672) (lf 12550791339) (lf 12550791339)) (node (lf 12175256455500754599946) (lf 1144019866924793920) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 6494001586253917896712) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 774704900767711243) (lf 1044936280029069354) (lf 1543675923)) (node (lf 4362477585) (lf 10469425180) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556937) (lf 1035947767908483158) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956300009) (lf 6272568601973985820684) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 85231410240267290920763402) (lf 9060384822) (lf 7674737351848366751806) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 9371954890327439704108) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 1103492969447112726) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 6272568606372032331796) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3178821) (lf 1071957876451164182) (lf 1089541)) (node (lf 12013838499) (lf 1106006) (lf 12013838499) (lf 12013838499)) (node (lf 113812943986883) (lf 139646433148982) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143297191) (lf 6124949611188743929864) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 1044936279626416164) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 900803493995544600) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301387) (lf 1117002666804412488) (lf 121510062301387) (lf 121510062301387)) (node (lf 1657385143260479568) (lf 7674638242969750470664) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46731190542357) (lf 10469212171) (lf 999900284157935664) (lf 46731190542357)) (node (lf 102266595197074) (lf 1116978477548601372) (lf 102266595197074) (lf 102266595197074)) (node (lf 119860928987282) (lf 126458870415456) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105533) (lf 8191048000041778364428) (lf 2105533) (lf 2105533))) (node (node (lf 15944730714125) (lf 139647037456438) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 1144016568389681204) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825498701915) (lf 1103503965503078436) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 7674584206371291693076) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3375437) (lf 7305676349792728727578) (lf 11074117765)) (node (lf 11544076420) (lf 15033171979) (lf 11544076420) (lf 11544076420)) (node (lf 7047028807) (lf 8265006138411358617658) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 7453151213295266594824) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187975) (lf 3408255) (lf 7453277330577507614758) (lf 1187975)) (node (lf 1433647) (lf 1008889885857857560) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 9150620998433449492552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 679987) (lf 8560145008904202862600) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 94563771711499) (lf 8560199074089963962416) (lf 1237015)) (node (lf 136352328261784) (lf 94563637559340) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510272537) (lf 1103489669972656136) (lf 6510272537) (lf 6510272537)) (node (lf 140204310388959) (lf 8560054939110678544396) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12684861581) (lf 918839882200645643) (lf 12684861581) (lf 12684861581)) (node (lf 17248559295) (lf 123151745450036) (lf 17248559295) (lf 17248559295)) (node (lf 140202833862815) (lf 1103509463195516966) (lf 140202833862815) (lf 140202833862815)) (node (lf 3490077) (lf 8191147083631627206676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4899151881) (lf 3391835) (lf 7674728324857902694426) (lf 4899151881)) (node (lf 3288637449) (lf 85772107743256) (lf 3288637449) (lf 3288637449)) (node (lf 128107132035271) (lf 123157785346106) (lf 128107132035271) (lf 128107132035271)) (node (lf 130857723052202) (lf 8191029983444245594120) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 3288473613) (lf 864774695634010123) (lf 7305793449980110340134) (lf 3288473613)) (node (lf 12819226795) (lf 774704901304713244) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 704596) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 5534689831825006821388) (lf 2040053) (lf 2040053))) (node (node (lf 1677910025) (lf 9060401204) (lf 1071964475802632260) (lf 1677910025)) (node (lf 855787295844221098) (lf 8486367059599694495788) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12691900401952093700120) (lf 1103472078591655956) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3195139) (lf 7453376395475658784780) (lf 3195139) (lf 3195139))) (node (node (lf 14966579355) (lf 1008916276754251848) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 16643981364) (lf 13624713411) (lf 13624713411)) (node (lf 17248821471) (lf 1103492971191943216) (lf 17248821471) (lf 17248821471)) (node (lf 3391789) (lf 8191246162823429537812) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3162431) (lf 7453250300183650320406) (lf 1597573)) (node (lf 1008893188419813520) (lf 688139) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 109964384813188) (lf 13690830902) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407277777123) (lf 1103509465343000646) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 80999653353768227677749252) (lf 3342703) (lf 7010555471708161441828) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 83568655515672) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698520779) (lf 123158187999296) (lf 14698520779) (lf 14698520779)) (node (lf 140203773452495) (lf 7305658325498614562824) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 85771235541020) (lf 7453367404769078444074) (lf 10403094675)) (node (lf 105564995961004) (lf 864776895999770652) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322191048) (lf 1144037459110920278) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9445854497302812360888) (lf 7453160222693544607756) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120407194837147) (lf 5771804683) (lf 8560226103384309628990) (lf 120407194837147)) (node (lf 69823216705591) (lf 102258474139700) (lf 69823216705591) (lf 69823216705591)) (node (lf 999920078253801626) (lf 765696607303057434) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326221) (lf 7453160227091591118868) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 7674755344256643710998) (lf 4630585349)) (node (lf 15235080355) (lf 136348770959446) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1144034160575987766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 7305541231908302716936) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 139275) (lf 3539321) (lf 7674701308757696561188) (lf 139275)) (node (lf 97318390243469) (lf 9150485864056349065240) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 13422477384) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657384043480219696) (lf 855785093397463048) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 83417800140907063963435012) (lf 1144000076588236828) (lf 7453340386469849055280) (lf 83417800140907063963435012)) (node (lf 34638307680279) (lf 1116978477548617756) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376054855) (lf 136354877866086) (lf 6376054855) (lf 6376054855)) (node (lf 1941725) (lf 7453223273088327909388) (lf 1941725) (lf 1941725))) (node (node (lf 156132597465100) (lf 918836583665713163) (lf 156132597465100) (lf 156132597465100)) (node (lf 1144019871287591070) (lf 12885426228) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 52232909938767) (lf 1103478676869480486) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326231) (lf 7010510426915794632724) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 8781415875692177211418) (lf 13221798021)) (node (lf 127005338427555) (lf 1117015862219309152) (lf 127005338427555) (lf 127005338427555)) (node (lf 57729796874309) (lf 900822185693216826) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093896) (lf 8781316786604770230280) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302667) (lf 3539327) (lf 855785095410728998) (lf 1302667)) (node (lf 7449485359) (lf 1143997876692238360) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 1035940071327039564) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 8560172030501967134728) (lf 2007251) (lf 2007251))) (node (node (lf 84023517438318590189256710) (lf 1008900880973791243) (lf 882809992917844030) (lf 84023517438318590189256710)) (node (lf 11585104751532957909034) (lf 864785690750533676) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510256201) (lf 1103503963624030216) (lf 6510256201) (lf 6510256201)) (node (lf 1153061708850118878) (lf 7674638245168773726220) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2080595991) (lf 981890277923356683) (lf 2080595991) (lf 2080595991)) (node (lf 12953526449) (lf 139646433132596) (lf 12953526449) (lf 12953526449)) (node (lf 1008928926708908190) (lf 1103490771766001706) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 909828289731313684) (lf 3227943) (lf 3227943)))) (node (node (node (lf 684626317392527492) (lf 3539291) (lf 8560199061995336056858) (lf 684626317392527492)) (node (lf 1333122667527847972) (lf 7084324427007554584600) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 114912455598217) (lf 139650460008506) (lf 114912455598217) (lf 114912455598217)) (node (lf 893005) (lf 6493947543058389352456) (lf 893005) (lf 893005))) (node (node (lf 5436219409) (lf 83572212531224) (lf 7674737338654227218470) (lf 5436219409)) (node (lf 16040583343) (lf 94568469331996) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 14630469716) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 6272559594774731063308) (lf 8121147479) (lf 8121147479))) (node (node (lf 84122774184073) (lf 119856096297012) (lf 1044943977549987910) (lf 84122774184073)) (node (lf 855786745484361882) (lf 8265060173910305767468) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909840411) (lf 1103490770289606676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 7674755338759085572108) (lf 3350935) (lf 3350935))) (node (node (lf 10671595673) (lf 112159514853452) (lf 10671595673) (lf 10671595673)) (node (lf 14161600707) (lf 102260219002934) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 1103509463866605616) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 8191291198819703324692) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155659) (lf 3522869) (lf 6125057705276382412822) (lf 155659)) (node (lf 15101075615) (lf 13691347020) (lf 15101075615) (lf 15101075615)) (node (lf 46734412161093) (lf 1035930175722176566) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 134705745166440) (lf 15504007331) (lf 15504007331))) (node (node (lf 1138699) (lf 3318163) (lf 6272640672762163413028) (lf 1138699)) (node (lf 10994520702001000833034) (lf 94568200896536) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8560226109437932765320) (lf 112163071557696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906480301) (lf 828752500516749320) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187977) (lf 1008889888743620632) (lf 8191291208715307974694) (lf 1187977)) (node (lf 4362477613) (lf 1035913683047710748) (lf 4362477613) (lf 4362477613)) (node (lf 5436465229) (lf 1117015860944044116) (lf 5436465229) (lf 5436465229)) (node (lf 7986798647) (lf 7305577262904345001996) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876937) (lf 102258474139659) (lf 1071967774337515594) (lf 10268876937)) (node (lf 12953559197) (lf 1035922479140995116) (lf 12953559197) (lf 12953559197)) (node (lf 12765696388194831515674) (lf 1103512760522489876) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3383707) (lf 8781587004781436207116) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3375425) (lf 8191147084731138834454) (lf 1204363)) (node (lf 1335331) (lf 139646433132555) (lf 1335331) (lf 1335331)) (node (lf 56630151012419) (lf 688182) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407277777063) (lf 999913474338046032) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293082253) (lf 3482023) (lf 8191147092427720228900) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 7084387477402337886232) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921925) (lf 9371981922920320254016) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976881) (lf 6494019600652427411464) (lf 7449976881) (lf 7449976881))) (node (node (lf 14161207443) (lf 85767544340491) (lf 8781559999676346351658) (lf 14161207443)) (node (lf 1466419) (lf 900805693153017884) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 123159932829786) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007707) (lf 6272586616372495335436) (lf 1007707) (lf 1007707))) (node (node (lf 120407194820755) (lf 123151745204235) (lf 8781560015069509140550) (lf 120407194820755)) (node (lf 106115691405487) (lf 5771804724) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853149) (lf 1103478676735262756) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 7453178241490100633620) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 828752501724708890) (lf 4630683653)) (node (lf 3557072931) (lf 1008926172627337306) (lf 3557072931) (lf 3557072931)) (node (lf 44535120453701) (lf 16643981366) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274569) (lf 6124985639985762959368) (lf 7047274569) (lf 7047274569))) (node (node (lf 90119) (lf 3416479) (lf 8560181053094384680996) (lf 90119)) (node (lf 130303739076749) (lf 83568655761432) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 9371927884122838220872) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 999900281473581064) (lf 974947) (lf 974947))) (node (node (lf 86321931657349) (lf 837764092583575563) (lf 7674728336952530599984) (lf 86321931657349)) (node (lf 11437512784544503578646) (lf 126454307012636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641372183) (lf 1103464381204840456) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 8191102043237306908684) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86322065875085) (lf 102260353220619) (lf 86322065875085) (lf 86322065875085)) (node (lf 21475369008) (lf 1008916274136809524) (lf 21475369008) (lf 21475369008)) (node (lf 105784551419033653416149022) (lf 1103489671985922086) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 8560036929110215540756) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3342673) (lf 891813891624452122) (lf 581639)) (node (lf 1035923583015338118) (lf 15435874315) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047094345) (lf 9371864826031473524794) (lf 7047094345) (lf 7047094345)) (node (lf 15906463915) (lf 6493929528659879837704) (lf 15906463915) (lf 15906463915))) (node (node (lf 1695879) (lf 774702701744422923) (lf 999900283486847014) (lf 1695879)) (node (lf 7449468967) (lf 8486511163792654336024) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 119860458373196) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 8560181037701221892104) (lf 1859795) (lf 1859795))) (node (node (lf 711652314142883974) (lf 3624304651) (lf 1044939579503476798) (lf 711652314142883974)) (node (lf 105016045559979) (lf 11543167020) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120868889) (lf 1103478675124649996) (lf 8120868889) (lf 8120868889)) (node (lf 17249067233) (lf 909828289194442764) (lf 17249067233) (lf 17249067233))) (node (node (lf 6375858207) (lf 1035933476472012864) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 136347495612468) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 101166881873968) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7453340371076686266388) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 7453223278585886048278) (lf 548883)) (node (lf 12953297041) (lf 9328836692) (lf 12953297041) (lf 12953297041)) (node (lf 11953868503918561476612) (lf 981890277923356726) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57731273482279) (lf 1103496271069052996) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 614411) (lf 3514795) (lf 7305658340891777351716) (lf 614411)) (node (lf 102815948431523) (lf 83568655499288) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 1144019866924777536) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 7453223270889304653832) (lf 8523735119) (lf 8523735119))) (node (node (lf 1712273) (lf 1116976279800709144) (lf 909828291207708714) (lf 1712273)) (node (lf 4362477585) (lf 85767544553500) (lf 4362477585) (lf 4362477585)) (node (lf 114912858317001) (lf 17046683732) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114783975) (lf 8559955859918876213260) (lf 17114783975) (lf 17114783975))) (node (node (lf 828746454143238280) (lf 109960223064118) (lf 1044957171689521246) (lf 828746454143238280)) (node (lf 35738356244535) (lf 1035922479141011500) (lf 35738356244535) (lf 35738356244535)) (node (lf 121510733373595) (lf 134702523662358) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260681) (lf 5682272796012252938260) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3506497) (lf 936849887629803542) (lf 1597587)) (node (lf 3422904355) (lf 123154362794070) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821732469624815622) (lf 123151745466422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143526599) (lf 1103512766159634536) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479093893) (lf 3424627) (lf 909828290805055524) (lf 112710479093893)) (node (lf 97318390292645) (lf 8265006119719660945432) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 109956934828104) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315726417) (lf 7231916385199915925512) (lf 7315726417) (lf 7315726417))) (node (node (lf 1220629) (lf 85771235803164) (lf 891813893100847152) (lf 1220629)) (node (lf 3959873587) (lf 1008892084881096732) (lf 3959873587) (lf 3959873587)) (node (lf 6107586579) (lf 136354072559706) (lf 6107586579) (lf 6107586579)) (node (lf 2105589) (lf 7305604284502109274124) (lf 2105589) (lf 2105589))) (node (node (lf 8043618172539944263818) (lf 1138742) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200686117023) (lf 102260353220660) (lf 140200686117023) (lf 140200686117023)) (node (lf 1008927827197264028) (lf 1103490771363348516) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3227925) (lf 7010501419716539875348) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 7453232287984164061210) (lf 11074084997)) (node (lf 94569074278532) (lf 1144034160575987723) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416071) (lf 7527136375461634375738) (lf 5436416071) (lf 5436416071)) (node (lf 8121032777) (lf 7010429355525432049672) (lf 8121032777) (lf 8121032777))) (node (node (lf 647215) (lf 3539325) (lf 828759099599880230) (lf 647215)) (node (lf 8707709976289488486540) (lf 1116976278525345816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 126457259802696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007699) (lf 7453340364479616499720) (lf 1007699) (lf 1007699))) (node (node (lf 83572884127876) (lf 94563637493771) (lf 8781541988576371720240) (lf 83572884127876)) (node (lf 16644571321) (lf 837764092583641132) (lf 16644571321) (lf 16644571321)) (node (lf 5839167513) (lf 1103478674856214536) (lf 5839167513) (lf 5839167513)) (node (lf 141304358887647) (lf 7305676342096147333132) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10537312397) (lf 12482723851) (lf 10537312397) (lf 10537312397)) (node (lf 12953575609) (lf 13690830900) (lf 12953575609) (lf 12953575609)) (node (lf 140202833862875) (lf 909818392448942118) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391773) (lf 7010555462912068419604) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1630343) (lf 3178841) (lf 1044936278955327514) (lf 1630343)) (node (lf 3288653833) (lf 6346382606463792283672) (lf 3288653833) (lf 3288653833)) (node (lf 114912455614661) (lf 12482953274) (lf 114912455614661) (lf 114912455614661)) (node (lf 15235375275) (lf 7305586267904576503816) (lf 15235375275) (lf 15235375275))) (node (node (lf 7600842271574581133446) (lf 83572212285464) (lf 7674701309857208188966) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 136349643374616) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 136353133035596) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 8781559980984648679432) (lf 991349) (lf 991349))) (node (node (lf 1253401) (lf 112155286732811) (lf 936856486981271620) (lf 1253401)) (node (lf 105015911276699) (lf 864785692227010604) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120770585) (lf 1103512759985618956) (lf 8120770585) (lf 8120770585)) (node (lf 17248821441) (lf 7453340366678639755276) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826975) (lf 109960223162440) (lf 1826975) (lf 1826975)) (node (lf 5570617411) (lf 15033172020) (lf 5570617411) (lf 5570617411)) (node (lf 15101321437) (lf 1103486374122078256) (lf 15101321437) (lf 15101321437)) (node (lf 3309867) (lf 7674728321559367811092) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 7674593214670058078230) (lf 1138821)) (node (lf 15101075609) (lf 123151745449995) (lf 15101075609) (lf 15101075609)) (node (lf 112163609419970) (lf 1116998268757737526) (lf 112163609419970) (lf 112163609419970)) (node (lf 65428391780423) (lf 1103496271203270726) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1663115) (lf 3162479) (lf 7010528450110397169700) (lf 1663115)) (node (lf 12550758563) (lf 837753097467379736) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 8265123235300205346880) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 828753600028393480) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 85765396856843) (lf 1071957877793341482) (lf 1812111379)) (node (lf 106114751783085) (lf 1144000075715231772) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724066449) (lf 15033172054) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905775456441) (lf 6493929530858903093260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85232590831888008332066826) (lf 5637586955) (lf 8191246185913173721150) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 126455380754476) (lf 69823350956063) (lf 69823350956063)) (node (lf 120410684874907) (lf 1103503964563554326) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 6493929535256949604372) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3195205) (lf 7305766419586253045782) (lf 872488965)) (node (lf 15235063971) (lf 1138774) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520195) (lf 1008926169741606966) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394310) (lf 6272523563778688778248) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7526974222789667537028) (lf 3424633) (lf 1071957877390688292) (lf 7526974222789667537028)) (node (lf 103915460059277) (lf 900803494129762328) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323595) (lf 1144024264971288648) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657385143260479536) (lf 8191147077034557440008) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 46732801155093) (lf 10470121500) (lf 1044936280431722544) (lf 46732801155093)) (node (lf 1387172460461703204) (lf 1008892084881113116) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5704818709) (lf 136354475212896) (lf 5704818709) (lf 5704818709)) (node (lf 2007277) (lf 8559982881516640485388) (lf 2007277) (lf 2007277))) (node (node (lf 156132597514260) (lf 139646432886795) (lf 156132597514260) (lf 156132597514260)) (node (lf 1144019871287689390) (lf 918839882200645684) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 69825498701911) (lf 1103509463061299236) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 8191093040436098662420) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 7453250302382673575962) (lf 13221601413)) (node (lf 1368103) (lf 15033524320) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 105565599039546) (lf 4899528713) (lf 4899528713)) (node (lf 136355080093896) (lf 7674512142180183867400) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302673) (lf 3441023) (lf 7674638259462424887334) (lf 1302673)) (node (lf 3288719403) (lf 10201251864) (lf 3288719403) (lf 3288719403)) (node (lf 8707854107422429315212) (lf 981896874993287244) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111830139851395718072385586) (lf 7305793433487435923464) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 47830836387863) (lf 94567328825388) (lf 8781560002974881234992) (lf 47830836387863)) (node (lf 136352328261784) (lf 94563771777068) (lf 136352328261784) (lf 136352328261784)) (node (lf 8120885321) (lf 1103490769484300296) (lf 8120885321) (lf 8120885321)) (node (lf 140204310388927) (lf 8781415867995595816972) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14832345229) (lf 105558753935371) (lf 14832345229) (lf 14832345229)) (node (lf 106115557171377) (lf 688180) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202699612367) (lf 1103512761730449446) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522845) (lf 8560081965106489327636) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760533807327459983364) (lf 3440987) (lf 7453376403172240179226) (lf 79791760533807327459983364)) (node (lf 7046832165) (lf 8486204919017992585240) (lf 7046832165) (lf 7046832165)) (node (lf 114912455614601) (lf 9371954898024021098554) (lf 114912455614601) (lf 114912455614601)) (node (lf 129757540335786) (lf 8559964864919107715080) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5435957261) (lf 900803497418096664) (lf 7453367402570055188518) (lf 5435957261)) (node (lf 16040452267) (lf 774704901438930972) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 126450683002964) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 5682263784414951669772) (lf 2023543) (lf 2023543))) (node (node (lf 1677893641) (lf 5771788299) (lf 909835988728627270) (lf 1677893641)) (node (lf 855787295844221082) (lf 9150449846254446313516) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12691900407449786056728) (lf 1103473178103300116) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3227907) (lf 8191246158425383026700) (lf 3227907) (lf 3227907))) (node (node (lf 12819095703) (lf 13422878792) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 17046683700) (lf 14161584323) (lf 14161584323)) (node (lf 15101305041) (lf 1103496269726875696) (lf 15101305041) (lf 15101305041)) (node (lf 3457325) (lf 7674755343157132083220) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3211583) (lf 8191120063133374562326) (lf 1138823)) (node (lf 1008911880251736216) (lf 126452897726548) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 112163408068740) (lf 1144026463994478646) (lf 112163408068740) (lf 112163408068740)) (node (lf 128108608643271) (lf 1103512763877933126) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000833945388945089052676) (lf 3375473) (lf 7231916400593078714404) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 981868287690719256) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698537163) (lf 9371954901322555981888) (lf 14698537163) (lf 14698537163)) (node (lf 140203773452463) (lf 7453232278088559411208) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 837755296490422283) (lf 7453376411968333201450) (lf 12013707411)) (node (lf 97318457409680) (lf 8043645193033766928412) (lf 97318457409680) (lf 97318457409680)) (node (lf 8265082710607389065360) (lf 15435874390) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058410315284664) (lf 8191029985643268849676) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 102814874558611) (lf 9328836662) (lf 7674737355146901635140) (lf 102814874558611)) (node (lf 69823216672799) (lf 105557411676212) (lf 69823216672799) (lf 69823216672799)) (node (lf 990912328639266970) (lf 1103492969715548186) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 7674521155976508391444) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 8191264178321450680342) (lf 1409392645)) (node (lf 12013887651) (lf 139647037456470) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 15033172022) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266164902) (lf 7453115184498247565320) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 139271) (lf 3187075) (lf 8560145024297365651492) (lf 139271)) (node (lf 130304007577765) (lf 9371846792941266337816) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849485) (lf 1117002666804428872) (lf 121509793849485) (lf 121509793849485)) (node (lf 958563) (lf 882806691161735176) (lf 958563) (lf 958563))) (node (node (lf 83418980732527781374738436) (lf 94561490010123) (lf 7674701315354766327856) (lf 83418980732527781374738436)) (node (lf 30239992635415) (lf 119857237147676) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376054807) (lf 139653412798566) (lf 6376054807) (lf 6376054807)) (node (lf 1941693) (lf 6272640659568023879692) (lf 1941693) (lf 1941693))) (node (node (lf 10537361557) (lf 102263641767994) (lf 10537361557) (lf 10537361557)) (node (lf 1144019321196232862) (lf 1035933474257109044) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364451415) (lf 792724802137096230) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490073) (lf 7231871355800711905300) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3539277) (lf 7453277323980437848090) (lf 1105927)) (node (lf 95668720124038) (lf 1144037459715145824) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535120437257) (lf 8265042167208377647162) (lf 44535120437257) (lf 44535120437257)) (node (lf 16644907208) (lf 5682272789415183171592) (lf 16644907208) (lf 16644907208))) (node (node (lf 1433739) (lf 9060401163) (lf 882806693175001126) (lf 1433739)) (node (lf 3154468903) (lf 8265123213309972791320) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 1117004865827668044) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 8781532959386884407304) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546404981246148614) (lf 1008900883859898412) (lf 891817192172601406) (lf 84023517546404981246148614)) (node (lf 11585104751532957909018) (lf 94563637575724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120967253) (lf 1103509461182251016) (lf 8120967253) (lf 8120967253)) (node (lf 1153061708850118846) (lf 8191147079233580695564) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 4228112411) (lf 1008911878707740736) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 119852807929908) (lf 141300197695665) (lf 141300197695665)) (node (lf 1144037465621479582) (lf 1103492970789290026) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260711) (lf 936849887495585812) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7379382255801213173892) (lf 3162463) (lf 8191291202118238208026) (lf 7379382255801213173892)) (node (lf 1333122667527831560) (lf 774702704428941336) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 128106595131529) (lf 9371981919621785370682) (lf 128106595131529) (lf 128106595131529)) (node (lf 892973) (lf 7453178234893030866952) (lf 892973) (lf 892973))) (node (node (lf 9731940489) (lf 83571944112152) (lf 8191246172719034187814) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 85765531271196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972615) (lf 1035947767908483156) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 6493920523659648335884) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094462613) (lf 425995) (lf 1071965575314260038) (lf 101715094462613)) (node (lf 12953559227) (lf 112161729380396) (lf 12953559227) (lf 12953559227)) (node (lf 50033349713947) (lf 1103492969312894996) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 8191264172823892541452) (lf 3449251) (lf 3449251))) (node (node (lf 12953313437) (lf 112155958018059) (lf 12953313437) (lf 12953313437)) (node (lf 15235342531) (lf 102260353220662) (lf 15235342531) (lf 15235342531)) (node (lf 6913024067) (lf 1103512762401538096) (lf 6913024067) (lf 6913024067)) (node (lf 3391797) (lf 8560226080294565445652) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p37034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22b646388ad0dad4d2e1ad83a0a693018401e846500ed4d1e3d28821913220829a2c0e906454d0e14d831aa6830f7415e8324a67f04640ee808d06b60d040ca931d267b4aac3e2529787d2137c00980d1252e1dd299dc8870fdd4ce60768524a66f01ac0fc8166a663077c0459330907322c441c533584660b3a968c11b25a105a60358168a66707ac0b34849904a2122998c3a1032a4cbe41188870f914ade95b80d0a65b05bc1a9532b80aa0acc994c23304954c9e3d080d0a64b040c18d532383120d5a990c06101e6027403b931fa58a1e5a98ec11902b50a0e1ad8282a63714ac2d98582a63316cc69c52ed80da4bb298bc2ef07754c260749308a62b023414152eb8dde4baa989c307078d4c4608683dd25f94c3e1c983c2a61b2354409c8c710254c2e44c87eca613035c1915307821a0c8a982c867104a1e7221dc06f09e60fcc21d530380b2053a980c7ef110e1e6a97fc103057a0c6a97ec2ed06454bee0488103057a4aea97cc8b710554bde176825ea5eb1c4c979c72d116a231c46252f190061f9645387e4a5df01ac08d8168a5db0bb494652eb8df21c4a974c8d510eb231c43a52e788ea1482972c6ff0e260d1413883c2a5c74aac3f5526f86220f0a408d26f102122de45c88b68f4f1e9c0684869918e21a2970c6f306560ce296fc3c324e749cc408474d8e0616dc3a652dd86560cda949c32f073a0d7a93dc1012525234646988d124f51eb63d688c10f154b6e083818100f94b6627b80eea5af140c2f052d583e60efa969c0ff25694b4603581f702c94b3e0c683cf020e086a93fc18d24fd4b3614292cb81a24a5c3f447e7917e1f9a964c22d0c32096a963c8b10fb94b16458878ca587018c06892a902c54b064698810a57f1bcc19b92790e2548b6026922c8f2b23043ca51c58dae1cb48e288aaa57b1e1c3a652bb80aa02d23edc7db257323043f452b78f3e22fc3c952b58122012c05a477d909203443be87a88f471e8c06852b381a210b43d192b19162210a3f0c7e1110e211a957c3ed0a8e10ca8fdc04f23f54ab604b84f101dd4a9e95380d0a55722c43db52a98f6e22c43d152a78f4a48a40ad52938122073c94947b3917e1eca952c16f00f94a8e17c92a180da097a94fc8990f8d4a760ee815a8fb322fc3ec529b80d201f23e1c8c10f854a6627d85e4907f22fc41f529791821e820d7c093035d1f7e08d81648f731ee444c87dea52b23043d6477b8ef61f8212ac04b00f90936126801b04a906c6049812303614a4e02980b4a523035c06c83bea51f01b417c928d8462097a041c06901054a2e46c88a58d6e1e063c088a4a5130bbc8f3528780de0fcc21f5285803a00c412551db80a2476a941c74b0f0f23443c388c391861cb2940c109063d49fe083807ca377024c0d8480f8df246ea1dcc4ff0bf50ede1dc80e9076d1e163c2880ea4cb4994408527d847608f4376527b8df2200293cc8b50fff231c3ff527781da178a934c72d0bd649a44625275a43a00ca939c787104d093e02a824ea4e31c143a6526f8f0e209c1e2526d904e20264698808a4d70c448e65269918e222a400c7250e991dfe40083c50efe20aa933c8d124cb234c3fe52638672487e396921f100149860ac8346a4bf0ca412c8344a4bb22bc36b525b90e6234c3e647bf8e161d7a3c1c7830f7d496643d888f1031495e4698872a4ab21cc46988b2a4a71f44928c8b91001493e1c38742a49b0bd414c452f8a5214bc2048013106a22fc3b945278d06169424e84ce8a3b147406d8526a4971d9438e52498e0a0e541a25247846a08cc1bd524589fe482a921c069021201f28f0c3fb23c11c8e3b58722a48348c477984551dc548fe0a4802d04a148f61c0837aa477035c06d85dca4734864390481d917e207291bc769246b0e143a1523381b603ac10e523188ce113c773522f80de10ea916c069020e061c03f4001800a000c00084df089e150c215815d24572114914c8990f71489e21e92258c3e18a4376522383f205b2910c0e101ce00ca90fc8b91191487611a82370dd9486e03784f90875486638585daa42f06240a4521580de1c6c3868442a427041c0f581810435484628180eea41f16a426a520d89ea482a7d0cfa10a863fd2905c1ef0bb948263b68722a40f1c343905205805e0542901c10703d6060410e5201820e01a40c6807c90ff22fc43f51ff82f6046c0a551fd8b521362112c0d501c6088210fc22501ae087a8fdc069090202028fcc6f50e4547de37a870b0e3d47d62f991f389ea14928f8c32323df03a411051ed80d2042404051eb80d211fc04051e987b6043419051e7821a0f7419151e58a1a20fc45f8860a3c70bc435051e1812e13e425151df8bf217dc3a151dd8be217b43a151d383de086c10e876f0bde1d0a2efc09707ea474a2edc5df01d6176a8e7c4f3239d476e034810b08fa02028ecc1ef0be613d42f051d780d213cc23b843ca3ab01a4085847d00fd474e25984f10945474627984770875473e23b8524a39b1cb41e188c5118e20a28e5c5ad07121d0a8e4c5ad0e85471e3968873238b234c46151c384720a628e0c72d0fee229c46551bf8b521d0a8dec5130a3603ba8ddc7130e9622cc8dcc8d311a146de09581aca36b1ca4197838f06b9099e11c82f304cd46ce39385b30a5616028d8c30d0cfe0aa28d7c25904f9) (ReplayFast.packedGroup 6 0x1e8627084eb224211dc88f478d8d0e0b2a2dec06b03d606049be4443853e0a7479e424f811a077c1ad93b5032901f6127807d21da44f41348429a176013c185d20122c101f603e905f21aa442c812808b03be0d6c08c806505ca08b41a08289084e1fac3f487ef1162230444387b7103e1f2419e816326960e940ca816f078216fc0d99153020e07bc10d407d861616f403e82692132013c439407d80fa40b49c68269201d01f603e826901a31e34027904880fb041c1a081e3045a023403282db00d20d6c08c8289084e1fac3f487ef1162230444387b70fba1e8440f87c9067a058c12d934b074a06540b782690c1a0f0418785bf036601f410d80d1003a013c07581ef0852110c86245bd85b601a4866904f202a3d1404681df06b6046414f82870fde221c3e48195036a3f04083804d030e01f2185c30b0b7a22ba6e5c687099d22be0258873a402443a2dec5bd0f8d210e02580ff00d24a923e3c04b0f1b01a493f90688b7b08b404682db06b60a243f588b10f6e012c07f8069254a0cf49c7902c867b077c032834126390c2e02580ff00d243348279015011a0d6c0ef8063067a031407e910106161fac2de88b102de210c03f91d5088a11dc87b90fb0a860fa4215430ba02a04641ad808d009603fc16d828725760c2c0d9933124024e9a2dec11900c61fac3f788b1110e1edc3e4815d033214fc2bd9103068717cc906433d809603fc03492a5202a046403181df219a0d6c0468dcb1b9e012c07f809105b61e340d992b5016e4aec34387eb0fd21fbc45888c1110e1edc3d087c9263a0574068819906860cf429585bd0b0221dc45c88af0dae17f433b478da02a046403181df06b6023416d81950f8a1f1c45888990f6e1fb498e8289274e08ac9c69090849f093c9dd442781164ee2127c427265e43548668e9f209e4054046835b03be04641278199032a06cc2bd80f900c2023416d8dcf0132040495d87eb0fd222c4460878d0f6e1e849d880d12206136c0ba815d0a56482c2c085f310e6440446984690f9a01dc01c81bca7631fa446087a10fd622c43db93b2a57702340488289050e08ac14d92bb2121093e1ad808d05b61f1c44c87ed05120a1c113822b0536093c84853ada68e4b0c0b185c10f76208c1d253478b7e16f49a383a4a65f4eb499753af811606cc0e78195022e3e72997d3b105ca019404581df265e0d6c11682890fd61fa43f788b11182221c3db87a1103e1f249a583a527520f049d793bd204a4c740b7834ca77b15ec3a281df01160b94032826f061e4ef29d7c1df011606649d7811920494cbe9df910a8a0f073c0298152884f4eec997857b084e4e9c9d690d5219a3a7c82790151e8a0b6c046835b00c203e40ef8119006e0a7c14387eb0fd21fbc45888c1110e1e343db87a1103e1e6c0689359013a06cc0da8fc103124ecc88185070782087c2f9910102ea11a403b450785b60e8c3a2850723b244029d9c0f900c20b6c06885bd02ea0572213d3b327764cbc04581df084e43548668e9f202a3d1416d835b00c20a7c14387eb11621edc0ba931c884f077c045806505ca4f0c759910b204a3d6c1ad822d023203cc01b82890fd61fa445888c10eee1f743d0801304b603441f384270c1a136c8a493c580de110a9e1c2e500ca077c045857b277e0d6c11682890fd223043d0881f26960e94137830f0e8a4ef673880d1277a136c77593c183de17929dfc26f1d514ef617285c10b7e4d6a9ddd0ed227a09bc767532fa65e4ece82793b19cfe09bc82f532fa766022c0ef93b103be022c172932f221640941ad822d02324ee60cc93b5a6160a22997c2e5276a0f04137932ea76f07bc2f1532f83be022c7548e7106b64d2c08c932f03314ed69d7826f1d5238fc1ad829f17f22d741c08378a75f0b940ef808b04de0c1c7548e7106b604649d753b3a766413c1a09004a767022c0ef93ad2763435486690151e8a0b6c1ad8119053e4ebe0cc828726174c2c3e353ad868240941378e70a757043c2904823910e208a9d4d131187b09bc7614c01a74e4ea42ce8c0f187a0e4c600837906fa1cfc3748676a7531cf43a0867706f21b9c2d08c01181e0e4c61e53a7a1c64e961a0902c90a720944295243809e490a9bdc04d26f51f0645f87c0a747022407a82a30082027212fc06d005a097a9d0c2d1273f040c191539d805e107a9cdc09303ea4e12946c06d25194cce0369332a73307ac07753978062107a9cac23104a14e4e06b80db0bc94b2e9658288a3ab01448ea539180d2013c040538f809648023d2c7a501a14e360279200a7170f741a6533f80ca4cfa9c4c47901014e1e08884f301dd4e16088938389ea03ba9c0c02d004605b295bd2b701414dfe0c0806b26fb059c00c92daa6f705f403e537985e20c8a9bbc08d25854dd641f87888efb0184047877d26a522a6454883310620f1a9b9c7c310814dc60d9821aa6df01b423a862d08814db62528520a6d70fb424a536990822136460884ca6cf025417580eea6cb1d1c2e552a981a24aa40ae536382064d8603682ed01dd4d7e22f850ca6b7077c045935aa6bb036c076831ea6b704641a092c284cb01b41325359806e02829abc0db06454d5696287eaa6a7137403083ed08a610b29a8c2bd049d1ea63d480d0a69f035c074831ea69b4b14432479f8f3e03429a3d34701a1)) (q (ReplayFast.packedGroup 6 0x3bb477493d7036608349c493e3a7c24c2a9c4c10103da35649e3805527ae06cc72a811705ae023407682fd1dde4e241848284a71307743f692b9253e4c9c0cb84ef0af6482c7754eed84d209bc74782711dda35643568eef05fa4f1c02a83cf03da4e243a883b503ae1d0c92382c704a54df61e7810103da4c6c10d82231ab23a3c0ea81d726fa1d0c3b58354a7c30d641da53df836602729eec60d27894c2e0ca930b05114f6e027929aa7b30fa421653d7816e49fc11053d589e64f129e9c0ed07694f4626480b8a79f1a1416542cd9c7e4d2c1668e54a79b140407742cd807e0272164c2cd0e7e0b229e5c24b046e19da9e4c3f308e210729e3c05502020b140ea80b4a7871a0c3a153bd8eb60bf41de53bb83ee05aa9dcc02d02a14ed62349100a1f7111422990fb27630fcc20e53ad8d0a0b3a980c0410456441604e93010509405616b807d220a3d1414f80f5275a3a7c01b90e3276205bc0c18189202a3f040ee8119036a027490a87970f5e4aac9d9c13f0a9605729d8c3cf06994eb69ac8fc1036a00fc04e87930fce0a141159091271a438a1fcc3f907ee1bb29c3c1e10f3d4416080807d1b9a4d7c74f827504f642448719105079e4e240ea81d7270e4df602a937ca7130f3c02a810103da02d405b8221058e0b142d493878e861c641a7537d858e1a0c05c475185fa1d441de537b8eca47da439c18910e54dae1a2936590121ff29afd38f21c51e1e3c38748a6b70a6c1265359820e4d1e0c3804d25354cce0da92b6a643217446452c98236059a0bfc11b02fe053a95ec52524fe1482439c053039e21ca40fc2892572207a95bc117049d4abe0f393aca527079c9a35205803a4812938c089256d14be39292bc8a5b14b4297522780de489a3bec4e50ef9093e170824e85070234141525d81f64d7a920c08f26d548fe2779364a4730b949ad523180ce4b22911c4e7255d48560449320901f1c9440751f18dea4852469c6f52471233e3219240919b016491f48cb821a47c2463c06f271109560848254918b01bc9c348c181124d6245fc729252522e602c824a91631c9493848a788d248c244ec06b244501de03080768b131c9c2c445858e4e16122c0c7270b01065604581948143022405040a38112028a142c08d0509065e04581968333022c0cc442f80ce10ba216c06708590276044809c8927023c249442b80ce10aa219c067086510c6033843084b7019412d416380c6058a0aec06302b9057e031815e82c3018c0b0415b80c6056a248c08f0921027e044809e86731bcc19c433b8de60cea29cc6f10a710cde3798336851302341444495811e1252389c6ef0e251d26392874886bb1ca41ae45878e4e161a2c1c7270b050d96394836486c71ca41b143618e520d821afc72906bd1d2e392874a913701ac9bd489983064cca44bc8b924b9224e45c8892901b22e4406488f918e231242bc8c710ad1fd646387f48f9f231c3e7477791621dda3d7c8b10f5d1e7e45f879e8ee722fc3b9484b917e225a419c8bf109520c64198830903720cc40d48079066201a3fdc8330ff51f5e41987d6911b223c446487b911e21ea435c88f10d52176447885c8fab223c3ea4895914e225242dc8a710b51b5e46986d69123234c4484825904a2272444c8251111219e4128866907b209441e4887910e226a442c899110921c644c88708eeb23043ba4837918220da396c8cf0e592326466872c918b231439648ab91961cb23bcc8c90e591b5e45586d680271de400947778eee004a3bac77500251dce3b98012a6df0d6c0ef82e107414a7608c806325394c6e07f804b25354bde279936ea5bb01b497b52db8de64b72968c72726351d36392874ca59f01a496d52bb83da4b3a926c0952499492e37a924a8e471bd439152078dea481a904c6f52411486e02e91eaa3a301bc8e851cf8216473a8fac10f23e9128e04b84a28173024405c426380da098a130c06d04c10a6604a8298a38702548e1471b8dea1c6a21ec06f087905b6035816c80ff01a403f408580d2021205bc091016d02d604880b48177024405d416780d6059a040c06901011c7637a871c8e431bd4390471f8dea1c7a8dbc093236d06b604981ac8357024c0d5443f80de10fa220c06f088147ee0bf92d0a18b0fec90d47ef809e47b23eec10b23f5099e0368266850f1d9c3a1407d80fa0a1c6e7818322c11ede035804b25b50a1e03e87b7218a0a1c82f90d522163d6c04581df05ca0d6c11682890fde221c3e487dd02ca44c261ec17f25dd059603581eb03060592143d2bb050e4a9482742878fbe07ac16d806b03be0d6c143937d187a05929bec2db045a044c127826f269739540da8e3e850f02347a28fc1053e045c0da8287261606523efc1eb00d605ec3ef50c580fa431482f90d522160b941169131266301ac0f5818302ca006408991bea65f4efc866531d8c1200ca95dcdcf0306443a95ac8030fef229c3fb52a584de39fa862c7b700fa43146e78c3d830630f293fc4c923bd21ce0808091016e02d410d8873241b1a1c1c282caa37f0404048824f036602dc05a821d04361a1c3b785a9070a1d0c881c6db0ced431603e8dcf0306438a6e7c1eb02d701ac0b548738202024405b80b5043a086c34382c50ede46fa3f4c06b03d606040b247dd8116044c08d8195036a3f423dbc5bd00f9) (q (ReplayFast.packedGroup 6 0x4a2604c82df045a06cc0da830b1d9e4d2c1ad82890fd61fb49558821067a4d4473881eb02f6086a185d2891fce0134185528985be08b41ad82890fd61fb49558821067a300490983dd26a23f72600d3591f3917e660090ed05be08b403e85f91d9e38fc1ad824f267e0a2408b8e710fda39540f5817b1042073c9a8821a8bf33004876822d0bf23dbc127933f022e3c7444d8f088bf33004876804b240217e49cc92888bf3012c9008c0121da17e49ccc1cf26bf458411692cf849e045c7ee4c01980206cc87682df045a023403292891d9e38fc1ad81df01220a243f592b925564c9c19e84db1ce24a4e0359398a51343b416f822d011a019403e806925123dbc1ad81df05121fac95c92ab264e0cf426d8f1d03d6060490980ef11e60f6c1bc528985be08b4046806525a6012c14d82850fd64ae49559289242648048b0833d20594a26025809100d24c6c967820301de136c9938eef83be077481c4c01836617e487647f1a5560cf22fcc07d05e203a416f822d011a0194a0482210fe217cc2fc8ecf1dde3bac1ad81df09de4b2a2fcc07d05e203a411085f90be61d8c10d82df011a0194909818d25123dbc7c18f7f1e3a0d6c9d38c0109de4a4c91c52898096020428a80b68fe303a4110807d05e2023494494070fe23b3c9af8eee8fe3179c17892d300960a6c1618081016e0a1422284a50b521fc4267886708e6143427184df234d4a2603e8f7d25120b0c33a5409862e0f747b392d31d85501e0468f6f1f064d7e1ad81df09c64b2a944cee925a63df2876c07d21da43ee1e990f785de4c1a876d35f1d3e433487682e125123d140799407204a424401b904f28021e2403b8793013e027414d94091f8243dc8808445094a077c030808b00fa043487d80ed09b60c6c3d2882126a143ee0868520a1ef016422f90fb21ed5026a0087ab022e4ccc09f8227080e092c02e90f6a80f413c9448f4500fa06cc0da8fc1021a438c1ee8189043603a48f353b58be608829a8c3c107ba4dbc3ef93a6a5134ed403e8103219a413c94481cf1f824d44876940585de0f4c1915351822e4d4412753b583664a269af8e9f00fa438c866904f1b9a0f749fe910101f64ed494490eca76b4bec848822b05c20d6c14487eb258a4ed29fec10311960c942fc85f705820b0c3a153b5a5f6424401d807727fa4ed2a01c1fb076950061ad82e10f821f9c9ff800d05114d46113822b26a242429ffc35b03be06529fec445020637341ee8323064a03b49fcc2c125794d7e827807d26be4fe29fdc3cd27ed4fe687193591f823d1408490cd07ba4e34848822b266643b49fbc2ef06450ea61d480eea70b0bbc0fd9384a29307ec8a453f58d424fce3018676a7d70fa421542cd8d0a0b4203ec07d059a44c29d9c60d08794c060b3802f245d0b3603e82cd221d21ce2818872a4230044215515589fe4f128a4c2fd2421451627f8440a02b180c31e42cd80fa0b348344fd189fe48ba439c75b275101f603e8873202a3f4486a510b8f82065a812c2a126013f46885905f1eb6451475990251fa2062411682df04d6428c46681b326b64aea812c1ed204a05bc0b893eaa04b0b7c11681b5022e00dc079808b00ca09cc8aa93b3030640940ee9148a76707b49d993eb82d640929d9c1b5022e022c0ee803701e645269d987970f46027c26d84a52292454408793eb0a4145262349148a7674b143d792ab276601da95dc03701e644128a2d10b05be3d6c9c692bb031a428c16481b305424c0407b915123aa4d648a28fd10a6e2e129f8c32b06b94fbe256809ea77f036406b83b4a54b3dd430a8f80a02b405416c887300fa4efc82b8f31053e03d4952938d257641240d99300a77f405403e82cd277e0f3c997c18d069940568279015219921ce03e938f265e43544398eb2a7db00c412853d789e648ba9e9c3370ffe4f1e41483c2a2af11c4917514980ee1e243cf877309b6137c27183e72292455c8a9c625278921ce82f808b22160b7c11680651bea07b408083cf058e21cc8128fd103ba04640b8803922a609ac13990a322aa01549e393d703664c2c1ac93eb27a64af29f5c47508f645248a2854307d24f7e0ae8013a452004a95ec1012579454e08082df00ca02448a880fb27be01dc3c4879f22a6137c0379148a7bf11a48a8532fa71e4f7c997487383da21ca163c1ed030605aa162c2c7058a1d0a1e8c3d10e854fa61f9922ea7bf4f7c9c7826f059a39fa9e5c68327954f9e41b84a50815447e23e8477223a447c02385370a8604fc0ae87b30f554f7e80a904ea2a713849ef81fb22a54f962a38162a7bf136c27180ef05fa455a9d4c2fd0d414a5e29b813ea437062c94d4eed82ba4cf40cb431383f61772166d01500fa0c4c138826f04d208b4166935927520f3c3cdc1890699110e1f993c4859b0b5c1668f671fba0a7c07a81b5007e4412166c2d708860a1499d879b059a03f407a8eed1c7e3cf43ee8f80859b0b34900938d257600d49ef8f3c88870a7c221938d1c7d3bb6774938d21910c4e189810104e209a4116806505ae02349d490af230a012c9ac92cf01021f7490d8fdd205a11e48c0916d022e07748bb80fd008e4a5a189c10103da0f3c1898eed2713073c9bec18904353bb61e7810103da09bc134822d00ca0b5c9be818d030635647478e551ce201549e3811703ba) (ReplayFast.packedGroup 6 0xf74457d345043510a61168ee920f23fdc8c0810d271e50147be933323310ffe1ff83fd0dd90cf6871807d018605bc9c542a989c2034604682e106b64b2a061c07d21da034407880c305523aa407d80f322423d446ef826b21324bec02a9077256d0aa606180d101e243b41548f5101ee4484185d10f271a063484c808504da120489242a9915e030e06890ed00fa0aa407980c327323cc2061c0d1055203cc07d80c301e243b403e830b1efa42bc19e8f6f1ece07b41e991fb03123c7410d81b308510cf6116835b05121fac955833d1e3a30f47b350af9e12045c8578f6f07a64af61778d7ea15f08b41ad824f051206cc3f592ab067a4ffca0a940c8617034415480fb21da01f4185826b24f6073c15e90af1b6243241ee93fc8617034403e830b25794c2e17783cd1afd4af615490ed045a034406080c301e201f413592bd22c23f74857835b022e4bec0d9930aa57b4cc408b92bd045a0d6c14487eb25560cf412781b325f650548075331a6963eca95bc1d7256e0f6e1f183db0e854b8e1169330a56f07548ef8323064a03b40598522a51313cc21e42a981a243b41548e7f01e21f1c79880f720f241a483ed38d031a0214824848104da41f2154c0d100fa0c2c154519b83da4e2283bc2c327a141c611185ab112f07641c4831a884b225c43b8580861703c4a0242a9855201f487680d1018603c418584250fe34d647614425818603c490d83dd0312356471f87f101ee50540f58ee903a2088c83891de861704bc04c81cf0616109476142a9a1da01f406880f101860aa483b935ea23f4584116940ca0ef43b4116807d01a203c406182a921f641dc900818d03d600640b350fb9d9e4adc72a5077818603c43f8938f271a0634042907701ee43ec85d919904da12048cd50fb845a4cfc9ff50779ede4cfc78e42a983664a2421282a91ece1edc76142a9845a0aa43f84425845a50543f8938f1ede109478e47f1845a3b3c738842586b60cf4971828885533d9c969829b050a1fac8b087f120590346876807d01a20aa4212910f05de0f34135909925fe35fc7a89121006e43ec7e4805920ee502c88e824d04a20a6c0189215088a107287dc26b21320f3417792ff1ea235fc8909057036a502c88e805d05de04340f6831b076a0aec9238250a0ef0f340d9810d03da4df2212c0d1221e034488c90ed055201f4135842521324d2c7a890571f9206d483b833d203a043483dd09926960f740c181eb2832086a83bc0370f6a1e549ad809c8553034403e8ea9280e0aa2560c1b526b23f22154c07d01a23aa48769119221e415c0ef81090602486c9c78fc91ea2045c01f81b5158241ec3ca92950f8641dc04e809f027a065434092db256a0aa283dc1df05ca01a404580650f6a4c9c19e84db203a061494d8085002e1e8407781f922452b0682b938f1ea2486c7e481b5022e077c172808b00ca03a4178912707ba2b0484c87ef2486061480e833d223e48a489084e30f492b061368ac1224941de01f8795252a0274124813c95833d4490d8fc9021248040c6821b0446014404285ab223a120489084d1095a14dc56050718d0a0c92068c07d21f603426bfc11106450f9e238843c87230bbc9cf40d181a243b416f822d00fa35fc838939907ce076c0f381e320f6401483b87890fce0a241c8839b20d20f740c18a98a0ef0434798803700ee41a41ee818320ee4ece2f9822287cf03446bf807d21da4e641f3507788d241e245cc059277222e21f3d07120d23cc401b82df045a04341ee842507ce01dc3c487e7283a0a12212c3dd0f350f9e83483dd021a3cc401b82df045a3e9c1f39005284650521f3c44505be08b40468065068204540ad87b50f7648a43ba877b0f4a0f9c212825b09b64ecc83b539984d64e62a0dc3d70e8535fe03e810d1afd502e01b845f095a4d0603b8eefa63e027a6bfc0d121da0b7c116807d04d635fc0ef8eef217645841ee9415268206cca0f8f6e9aff0344876826b05be08b403e8d7f283645847b783dd2842502aa11c1b3283d50860da941fa576507614d832482ff01640bf541ba1da0b7c116835b05121fac955833d0fda208403e80d104d635fca0d93510fbe1e6c816541ba7fe07ac79e940d07ba060ca0a9419844616aca0bc1d905760c92a06d40d1ecd50560f594169e7b3cf49998fb2a7ff3c749998f9c9aff35fc95ed34b217535fe16f822d011a01941ad82890fd61fb495c92c525564a7c993833d282a01ac26d809103d603bc1789419036607549ff8003022e01dc22281cf09b635fc7fd84e3257a3fdaa0cc1eb25f642bca0bc3dd0306086aa0ac35b201e504e9d792faa8231a0c33b540fa4da0f0aa06d3331fb9502e3cd8fe681a301f487d80d0a8131a643ae54078212501290dc10924354e9e7388ec323f64e9c72a8359022e4c2a9f1c01925354e9e0fb82ef079a0ed290dc04d243510a60f683d305de0b7c11681dd02324f8a068c07d021a43b403e842920e2034473f5399a0924d2e15e824c81a30b7c9a581b30f8e3cc40689025200a41240c09242a6971f1c79880d1200a484c2fcc3dd20d103461a081e301a24d647d340d185be08b408a815b0f6a4ae414282a101a110a6876807d0bf208b494484291d9e4ccc99f8e550fbe39c2600c2f1063510a616f9025085208b4999933f1802060492193591f65)))) (q (q (ReplayFast.packedGroup 6 0x216c43c4ee986560d8a767c08f011214242584ec3811602240dc4365865e0e741b24ea98a52161a73fc2f506e24b52738c091020203ba72ac5a50b3d38fe02b80b69b3f01641284d95821e4ed261ec79510812b060f7810f2705225e0318547244648ac0b148218f661e4a40fc6030ce11fc601e844d085a4dd403b47ed88ae118c8a147c79f0618647ba47a1809602da319c1f1024606aa214c68709ad0e96904872304410cf6084830b80a247aa154c1e30682056a12ac11d03d206fc0d5424f85be08b4882421f81ee010c25680a0818706ac0d7812b0b3101f603e80c3043e4334887824f1d52095461e817520390956086824f1d523f240b8901d04d641ea127c16f00d20aa4890824f01ee09547a842a982120c2a127c16f20ae4484887810900d2022c032938f24023d44a028017006a014456080852232447417281df095a027c3c9879f09b61e842719123224e07bc154421f8186087c039833d049e1fc219ec24f20d2093c10f80f1067a030c0b7807d0c6607ac21483d30436088c2d587c7074a07623e3c2ef233110a67618843223d109e0f68222874b4c6c761424f843e0cf4213824f0fbe0e92213c0f11cfe4e3c79880f720fa41e21d2c07d07ba087c078833d045a030c0b7824f03d6505411181b30b560b1c87d938f03b20e24192424f8852087c06080f1067a08b4061816f00fa0f7421393591ce24af408c822d1d9e0e9412781ef26e1109e2138f9d103e50149999038884f05bc08c87c7049e501421347c783663df2213c1731fcd0e9616f822d1d9e3bac1ad83410512109c3f587ed255620840b185bf074910a610f833d018601f4214816f0fe2030407882df045a486c1ee8d591ce23ba408c80f71c7e49ec0e7919b05820a6c1618ecf050a474c1a087eb1dd64aac29f8162885318cc21480f70f8e05cc40fce71271e3c723e3ce55271e3c22319cfdd02e640b2317c60b263917e627a85e2874300bc08f8121278a0e4631786330dd90aa617880ee843f087c19e82df018605bc03e82a907223e9c2fc83a103d605d480243a1a0d2367c086821b044606cc0e781d303a243b4798902520910e460b781711b9e4012154c07d01860cf410f82a907220e840ba87df20590e860869345021a0b7c0b7821b044606cc0e781d303a205d43ef83a087230b7c11683d307210e8678e8d95204a43b4807439187ba207c8b042a9821a05bc15487c7207a07ac1d082ef07a6086c11185f7072247a21d0c7c7207a07ac79e82a9021a0b7c116806502de45841ad81df01a20a2426d87ed253e0e847fd90af28190e8611683a128191f1e154816f0f8e07b40b5817702ea3e723e3c3dd021a08b4032816f1ff61f1c10d82231fe217dc04888968f8f076c0f581ef02ee0b7c1168065011a3f9c7ce87c71ff13fc67fd810d02de088c46285f302ee3f9c7fc8ff103be13ac0684ffb821a05bc07482f1044617cc0bb8fe71ff63fe40ef84ef01a10aa6086816f05520bbc1e981ed0436088c2d58391112d40f679e902c85530aa41169161281a08b416f82a922c20d6c14487ed253e077c79e810d02de0e8481f80e903d6504c81e503f82de0aa48b083a1045a043410d81b3259d0e8611682df06b60a243f6882103be0f041d093a51fba07ac0b38117003246fa79ec1711fb90aa6086816f07ba0aa417781ed0436088c2d58897021a05bc1ee82a903da088c177821b077a1d9c2d582c703aa05d46ca903e85530f7408682df045a0aa479e8fe728423dba79ec3dd021a05bc0ba93ff03d6505411181b30b56505c79e42a987ba04340b782a9003201548388fe702e205a481c507185be08b40b7835b03be40f414480e90fda086c94f909925c64eba154c3dd021a0b7c116806505524bfc81e9070a07f1d0c1618320a07b0b7c116806502de0d6c0ef80d10512136c3f6929f213242bc0f581ef207a138481f50af8122086c077806b275d42660b8826b1f650aa60b780e905e20aa4838c1771fcd0aa60ef80d1237e045c7fb84e31ff5087e19e82df045a030c0b7807d021a0aa410f93591cfe3564857912505be08b4032808d03b607b40f581ef1d9e39c477587c786b604641a092af084d087e08682df045a05bc10f8e7f1caa1f1c0d990fb07a607b411185f31dd605cc0f093a68f8f3b0c08694152175087e16f816f2486087c8249071036640943e38f30a0e305bc7be9068843f05bc921810d05be08b410f81b320e24d7c17783d303da088c2fb909923d307648ccc38923d142660348091009646f403f5071821a4e3ca029098843f04347be90710436087c0f6911f009602dc28a807ea0e30f4c98d911e855301f4086833d05be08b403280c302de41c49ac8e7f1ab23ba415490af224b086c11181b3039e074c0e88e3f204a3a3c76190ed821a4c8c3b58743057e0c92857c3d31d9e207e1ad881f26a141c603e833d018642bc761807d01860cf4857906900fa030c0b7833d215e04348769125223e0bbc1e981ed20e1449642180c2a1db05bc0868843223e0f4c0f6821aa15f0b7c0b790af1cfe490c9c78f7d20923cc40d99024a15f0f74214810d05be08b4032816f215e3954154821b036643ec16390bb82e639c2154c1db03da07bc76782a91dd542be0869243271e50147be81b321333cf47b7902521753cf61278f3d022e40947844f7d821a) (ReplayFast.packedGroup 6 0x159c483490f8b5a1352481c55f0aa6283a47ec6a10cf123ce344874a91d351644a289510abe257c10b88e88f07168c47e417982f2243c3c1890311e523a64a088e9065e009c00b8095012625440a7813706721ff4404892112ad240e481897292f3135c26a8515083925ce4a8854d12ad240e4d794550cf6240a4a4c091012a512416448f38f0623cc4a4496b86520ce23c1c179121e1e0c4c486ff12d609241948973066d06ee0dd872c8f07516414d801700520f74900878312fa037c01492a1012a024c825905104de39ea4adc21706a51e0e1e783dd01be00a4950829b0122005c12589af0f060d6c4ad89789303487c96d47838536005c014824b012a256c3c1497d92fa092c791497d8122024c150829d1e5125e679d829f2139246648c86ff04924b6c4b9c807117a23aa4adc249130124a645b88ea92071bfc47c48fd812e024c2e7859c91f31ca4477c6ef25e623ae328871282f3516406f802906964a84475821311de26041a58387079e084c1ee817891e7005c014825128b51e0e84b90090682421a0bcc091004e005c04a80290126053c0ec873d0b5a169c167824b02f2284c481895b026e09247c88fab06823eba0bcc17911e6270c2b089cc82f30ca40698017253623f440288f90f06241c50c895f026e09240bc81751f2123f6970833711fa04dc12488e891fb09244a848f98e4e1bcc40388fd11f204dc4fe892912a123e6403872711f223a4494c6810e5923f6402886b012e024449488fd11f223a429482490a723ecc2558ef892531ff44048095012624842b08a0e91df23bc4d4856113312486197897891d70d2c471892111de26642a7899e91c7238c49488eb027223f2494c135026625ca471c8e3123204dc49449219242009c1a580170292516404a809311fa270c4b9832f06721ff44048a0f12f31c240ac897d068d248606f8029254251644bc8921065e246419c88050f060d2c4718027002e0524069929b012a024c1e7817902ea3e3a4bcc0270696005c0a480df00524a84069929b28b225e4479896b06520ce4402878307ba0f3c0bc81751f2609bc7cb417982f2393c1a08e4692f3009c1a580170292037c01492a128b228f44bc8a5c9f1f25f47cd4979865e0254049897906721ff47e7897d02b20d0451681931f4525f67ca835b1f1d25e6049897d12f2064c0ac8f8e9f9f0cbc40492c106be064c5168fbd8e12498252ec32f012623ac481833903261ff47c78fa325820d041af4a3d804e0d2c00b814901be00a495080d32536516406e8097012629742ce8a3d0b9e0efc8228913073a3ef4727826f07ba3f3a822c54f14860e74821cf9b02ea393a52ec5a3147b28f4483854f146528f62a485611201288e52e8a230a9228f2487ca3d1446153c4878549042e2972436c80710d93c8e048809501263c8c821829f208951761058352a8b7024404a83dd0591516606e802702d9187630e86eca8af22ac3c086b4a8ab0e14a29c091002e0254014945184a20b42452c8a51155513e528839d13455136167944b81be034c1915449802e00a412846b991561e0435c54478e52223aa22c67d119150ee403943aa8870cac93154418b6a160a98fc03700ee4c7c460543f81be034c18f543d8f0222aaa1dc8bd0e2550e61769430a86f015c05c5435847e09043765433811a0b5c3d3543184620982a17c5e3285b035c291542ba6d21252a14c1110a450f9e1f983e6a84f13a41f686190865509630c8430a8470464954542184f643a2a0fc17502c150760f9837103555066380874aa82f0434a0ac1ed01dd12ee2d484bb0e85504e1ee831ca81b0434a03c1ef01dd50162808440a7ff0bac18f53fd89e614829e8c23305314ee60f682ef07a60ed29dac10727b5234646888b2a75f4cfc077809306f54e9e25484a71e094e9618691cca7331adc3c088baa71705d477a5389a5d2160a9bec6790d06128a9b8c34d0e3d4d7e08781011e154d6e01b93518952027a9a5c57d09214d1631a8260832b077408c8194a52f011c94b533f812a0bd4077533d8d0619ca999c5370ae54cc6231853700ee1eb409f53238992148a98ec5ef03ae088297fc12923754aa603192a8a5c707740ca933d02b94b5602e8250a59f017401952cb84560a8498a52bd8ece1d72957c319070a1a1c05582cea53f0b5c115829d050949ee27686110859486e07680db04c2006c04051fb83e247ae091816ca3d307cc1b882f5076946fe1b8924ca3370e341408374864b040c05c431d864a036418e5199a4a220aa8b0c65117e9449e34590ea82a71db43a1414d82a600640a6512585263c9a891c2f5077920461c9881106c1447e28186a0a23b0414291510f8eda0d2c38f41bb8fae06ea882c6850e85108637988aa882f105c00e8420a1f722ac3c086bca1db041405c50cd87ea106285dc329100e0cda857c86b119116262df8588a1330e4c1b0507d811202347f8507b8cfa3b3a838c76f0bf541a61948395068d205640a925125c140fe149923c9f9316947e4503d8b4e068c2cd50398b6a1612816c6d506c5409617a83baa03b20dc431500f8a1219f425850058112023418482aa9ff70e043a14ff9842208040774ff1861a0aaa7f3c13903753f7628285fa9f9312742cc4fa7a5821f327cec2930ce53df643d85869e7b230c19592c106c53bae149837490f3)) (q (ReplayFast.packedGroup 6 0x277c7ca50078a86401a3f8c3e90fe13e5619f871101ca0354036806b00d20054011825106463e541a6816f21ae43647318e950a864f2a86cd0d709be279c036806b01f6436480385430aea21c453a50d980da01ac13a803b202201dc2a1878f10e215d286bc06f00da01a474e908fa11e09d486949e780de01b4034844f08d23a7219fc33f21b2279c50d509380da01a4750909304ea435a4fad23513ea152c51752358a9215744f849e794b248d43b2871b134a277e07280d50646279c18889df0a9227624f3c06f00da01ac86990110a8628d24d2c0150046094407280d500de01ac19189a504d609bc850900b214a150c9ce49a581aa03941918069002a008c12892f31d0a3a444d2898b04b20c444f3498b8622262a979c06904d23ad44d28a6593560964532523581ce038c2f151f79c8a05cc730514d84de05dc7d650ff9cce05cc72550d9a46a429e1a58ed2a03301b403580692032398c0bb8f92a03301b4034817502e6391a50fc06d00d601a450f4ed3946a24242aa8a52943f3a040ba900691ef23dc50f8a2f0ad627c250fc5550ab227d247bc90511ee154447f4995943e09644ca4a5981ce038c8fb49a581ce035432a8524867f0cfc0358ed32082269452c4fb3906e102252cce7500d601b480c80e504de35fc81349a580da01ac7699019067e39d491a876d06962694386871b0caa4bca4d2c8ed0aaa269412c8a5891db3ecc4764ed3867e39d491a81751da60d2c482854911f53b4e037833f0a8646a473a806d00de43fc072826f1afe453273ac06f00d601a473a85431dc90cfe91a80e501c6429c86c833f21e20ef4769899aa1e3266c1e78ed2867f48d485390d900de01b419f834b11fe266c03a825913e228e4386865520290cfe03590a7147e039407189d9067e0ef44cd839520750cfe4ec9235214e43644cd897504de09ac1a0833f27a543660358a3f01ca038c03680691d4640640ba88ff069627641de899b072a43c2853c06b246a01b4034870b0eca1d8485391071d464064985817521b223fc1a593cb86222762853d2350eca1c2c3b093cb27aa039406a826f04d60c8c00a802304a2429a9eac06b06960f3447f826f02ea409a9e5c70b0eca1c6c0348ef1273b3c8c32a9260a46b487c91a52f380d601bc07380d50a4a41048d484570a8627c291ac06b00de01b48c4917b2062439c2a192350e1a498651c8259133548d6037917b00d640c42a180e50e3e1db44ec8d7f062244d290fc0e701c6487c3b285e2a43f039c071871f23ef1c2c2f151c984b61ee40b15097804200540a7508784460e1c10e4ed380d601a473a83411da5414e8bd8619232141463458748a08f0e5445890458786407e41888dc9faf09a475c4fcf8ffe0ce27d9c25912153ec607280d506453ebe2d387429f373f5c72582731f713e5603680691d2e433c13a908a9f1f09bc135909a9e7709bc8974f2b802a008c1284f2381ce03542924e7b8e765142598d29b00364a8253ac78f108a114c215800500ed298e1c0837694bb0fa4224842a94af13742538491081220e4427443d8a0210f2528c6030cf1291e25e8a4387ea128a51ec117036a065a516c2dd01ea1e8a2c9c5932375284e93e92a0940f0e0c8e449fd8afa06624e8c1dd0232058a4e6c06303ca1e9a4e1c101038202d24d9c4030dd926be2ca91e093530b7c12d49a3824e05b24cfc0ff010126664cc899f14ea04dc598499f826604e4565499995222c1409a8bd693273ec42a18f90931301b4130802901dd06e692d81b893030dfc3a1497d8e1e1d724bcc76f246925ce24493d50919257e026808292af07b499f4951893a135a4a2c5b50b0125061c4868701660b3a49ec019273924be1ca83c49243025c04a93f2923b0f9418086b692331bcc4c049039d2e437c22690e09203096487442cd80fa0e14048809528920b3203ec07d13a123f681090cf068244aa0dec5b10bd501f60bc81bd0ede01f438f88e981c2037c04b80950dc21c3438588fc80fb01f453548e3871a1d7a0dec07d14d606f44718a33141e1584105890091c706f449788e3037a05e448180e101ba024c51685dd1239238e0bc891911c623a248cc1bd02f223a43858a2d146616d452141bd82f21db448c81bd0b6224dc8fb8920926f025c04985a70b39244e16f879e837b24640bc876d037a47dc0bc945901c2037c06e83bf0bc6082c04a809320da45941ce835b1226056480f4919837a05e407080df01ba024c48185dd12321c2c1df892120da45941ce944f032624f2490c921148e16dc52849218b6616fc531491d832641b248cc17911d1241e01492a092071db40bc88e30e3d23a63b6871e91c7038406e809701261b8c38585e30b4106f60de89a9133215244cf41bd80fa26cc0bc88e3042624740c981bd1289238e3b68179012e024c4d185a30b3e1b8c38f407d80fa26642a6899e8aff16a449041bd812e024400b80950126414c795809b0542264c9e5904680fb240c52b88e9120605e4483857f1232248403e867b140e1bbc394872d0fae026c10b88e3037901f604b8095012619dc373859f00f9248604b80910056005c34189788aff23a44818179120e295c2d485a30e7a24dc03ec32f0e521bfc37780df012e024404a8029012619dc2fe860304c201f4503868101364714795857f1495241e10582131432) (q (ReplayFast.packedGroup 6 0x25e410d4a2f945e285650a8553141528be2af854d145d241619491c48be324142a488fe8007000c2f8845700d601a42228449284639b271ec2691cc126963c98833092524ae0e080b691ef16540d640038be2115c2f8806d00d2113c2a1892b1c7a3a840018a2f0ad217c42278ee1088a23dc51d834b1349000e2f8844f00d224ac00181730a863b8407288ff042e276418891e71d6924ae00181730be2150c47f9459041a24ac2a189750272282a770c0031dc205cc2f8806b00d2115c7344ee19dc2111407380d50a4a3c8c2f88003025e01ac03485f3031e3b1c29e88fe9e47115c2f84e7589661482728c1e50a8e05722f8ce51000601ac03785f1205605c4034812f088a39d40c78f230be63eac8bd45f19ca23f6c79585f09fb70f747d84e0d83aa1d0a232c4651c193eb62d284d48be317c403784bb21ad3eae29f88fe9ca3000c7288a0b00de01a429b945b1dad3946034806f088a3944771845b28463b5a773c03f036a04fa772c7af0f893946728806900de01ac73785f30a7e3b92728c06900de01ac737853f0aa2155c19f8a5a9c770a8c05049f58b8e22243de49e79082254e426849291cb3bec46fc26f1dfd130e13782751f55106e1358fac883309bc7c943df84de3f4a1ebc3df2835074e1378fc282af201c19d40258f7a22242e44003888a009400a800302ae074c261806f00d20f5c760846322d50f5e22b84491d7d074e0018445004a00540e985a90b561064010801502a201bc03483d71ca6118c7f543d788ae112472841d382ae000c22280e701aa147c2d688f703a60d2c11241d3888a27d44728a0a82af000c770841b02ae038c06a81d3031208720abc021002a16ac90b400382ae0f5c0018ee10836237c4f38e3d0b62111429e8953031223da4f3c06f00d2233c2d8806b1dc639bc77385e90a7e28bc4a9c5fb0e32062451d856f11fd237e037845713ce11a4137914a8007000c22b8003088a01bc03688df08c6508c87a48df87ae000c222806f11be508c3f648df84de000a18ac71324f20ce2001c3d702ae111407380d500de01b403580691fb6425c7558ec11d2e39a46a884eb0a7a112416c81e51d7e254ca2c8521098e38ec2528021002a477c0e8814911be017c0b7821713b20c3418a927100064aa284bd45902ae3f6c1eb9096a34311542308ed6a12f51c422280e701aa01bc03580690a4246846ab8eb11cde14fc84b51a181aa1114073852128e201a429e8449284651a47579097a7861dbc9e54fdb87ae055c222806f00d601a47258e531c9a35147208547089239444a993cb01ce03542928fd78ede0f643a143d7888a039c07280d500de01a41eb841b1fae394c6a284491ca235fc4a98fdb0a493f5e1eb84571fad3f6e4bc831e9faf106c072806f1fb60f746bf441b80de106c22b84691fe5106e037806928aa394a1ebc41b1fae3b841eb8fb09faf1cec39f80e507b635fa20dc44501ce0354037806908363b8484b8ec11aa2112475f8fd70a49425e770844501ce0354037852508ae380c231916b1faf254c8ef4ee180de51b473ac45708d245e271ec06f00d2115c467844f1de52996231846d2345106e0c4909682af055c22b8a6502ae01bc011841b13ce11a46cf826b2185106e7eb8a6502ae17cc20d495381ce0354a3048e58aae152c51045f1860209bc86b44bb84d6428220dc41b088a039c06a806f22f6386c2318469234246a4a32947128c5106e22b806f083645ec23485f122f1106e3b5876f069d055e7eb8a65088a01bc03480231cea51b4a3989e71dc6116c76b8d9f1d1a055c3b78fb128cd055e034806f0046367c746946f00d639bc6ab8ee301ca017c0128015031251c43a191e708363ac425284bb099a1a1c07e82d91dc238f426e8041054649c4472815712a551ce0348445089e1124a118ed891a3234497554718312008400a81d1029151be01280150b521062a36c06f00d23b042278ec49ceb29947eb85f31ce951ae77384491db951a603780691aae11246aa546784d23ac2878c70b0e353bc674685431cc13b6ea1d896a9ceb111407380e501aa01bc03480231d8e3b9473a844f08923bc476d8d9f28ca43c439887350ede35fc4ec85211d6e131c18682d312a5519601280150987130c20c50f180d201bc77284491db6113c7788e7500da3a8c6ae844501ce038c06a818921e2086c0e894638e8651862628520a8bf09ac8584fd79fae0cfc52d856314295146365833893cf01bc03689e721f93fd6234846d23552996a28806f1fea3fcc532945b888a508a7fac06f28a23fd42f99459888a3c8aa28c45728a151562278e56a8a301a472c806b1c823f5c22785431cae17cc51753d3908a4ac491487a3000e05727ebc5e727a53a967eb8ea4a7a70cfc9e9463f8ffe0cea31dc63f0dc218eaa27c26b1f69508e012801508394fce37c8748a7ab127433853d38ad2154451d539d8d0e02cc26c52f387da1242925c1dd2845487e385924aa1b300f403b840b106e1e2a532c06f14ca114c22f8fea94cb01bc0348e53088e39424efcc3d013d0cfe037806d00d60cfc3b68ed30696487c873871f22f640c438692f2867f0cfc282806f00d2277c86c848b0caa2992979c54324c148d619493d2a1b3277c19f80e501aa01bc0348015004609444fb844f08d23a3413483231d613e5618883c693bf) (ReplayFast.packedGroup 6 0x16dc3a454bfa97e3412a7ec831262553ee2a68563197553e62cb86eca9ef03a410d54f58e161d72a79c54d186153c61948336922b169c1c18914936710044d9415782ae1cb2a77c54d29db157c68b54eb82220c6aa74c6dd0e8542ee85d872c931f000c4c754e780aa02daa56c55316592f8627885fa90d715345f04805872a52b2367c805100e21ac39686cf0a714ff609c93fd0a7153962a48d1ea9c7120c028848aa8fb51f43b04d0398460e5468154e183d207b41bc4b378a9a2cdaa6fc37503e606b2a6ec0b1059d536e2788524a9b31c3432054d78cb2120aa6ac0eb07791b263648800a4ab49542c354d38b6e344aa68c38502a5533e46e88f2a99b1d94a3f49f9800627e2a65c2f5299307cc1dd54c7805a46eaa62c51701dd530e09b8338a9831bd43b58742a97f154c67a54bd8a923482a5dc705072a1d2aa5cc1fd01dd52de3b4875ca8871ca43799442a96b471c75454b38e1e1902a58c64520a25246a4888d6a95f043c29254ad8efe25aaa40c3ab290152263929488a8a3223c3bc88b524a2514438950afa15e14e2828c70120a152ae3868636a953494419d54718ac251c2467c5530ad232ba453c8cf114d529e2df8d18a94b04e44b594a3a3320f1aa50c01d04a1527e36c8742a93b0c6416954818ed252020a9c6f502a5526e07482229dd33ba493292daa9330e4c63d54978c8218e432a922ea92b14542fd54938caa18e27f2c05d09b13f8620a84d89fb33f647f287471fc1524645b92eaa85f1c141ca942ea91f1bbc3788bdaa8331a2ca0c548d83d203baa45d25112d5522644788b525d552162a48a3aa9070bac1914bc58aba15245e254818cda1d8aa3fc70b0ec151ee08e8150a8e715742af8549197d51c62ae8549156d50be12c86d2a84b154c563541783d20882a05c23304a14ff636a83389e7b1ca479e41bb8de204e40dd53ef8abe15245f353bd8aba157c5e5539d80ba107a068c1df01a139ee39b8e7a94eb03ec53a4a5787d6295a516c089145924063258900a64713d4a17489783ca225a1d0c50107411df607d877ca03b1a1480e4ee7822e3b9a71dc0411c752cc61768b3094cb115c53249fd83c227f24a8c5a512a14c860829322a63b13b4a1252e381ee4fba91fc11127f948c60f7931ca4470bbca0b521782324b8a2c4c52b0b11485607b940a85070b8414151c383ce48fa8a5c2e3246144860339222a1e300dc90a480f8dde203a469c72311a5258e2d38962a14708ec131507d89ba485a83bc1f5229523de0fa88f69fd716b49ce4fdd85e2479a767c2fb26893ace1ca88b09d1f07ec9de4d9583de36526f0c10520ed231e08488c6918303cc460459383ea164a6d0c6211fd536763b290f0933f012c4cf47bf8eca1efa6b5c2f32385258e0d1859c922b068c2cd86eb06f52386045808d1dd1217e28187f385ee03ba2c2c5851d1e09bc851458584d209ac75944b18b0a1c9c524897f0962161447087290e4a1a14a3984a5011e02242ca87f31ad6216608080ba8fe751cc33d81a312c621647678a548b0b25fc379867b264225fc258858528e619ec7678a55042619ec4bf9473096216147678a55042e1a14252814d043202ec4cc947a8b0b1bcc33d89e50b0a1cb43fd87f28b0b19eca3989e50b0a1a1442f87250e4e51c4536485f9d9e217c3eb87fb1d8641f448a458593ca19ec2c287f3a0fa51e22c2c5b128e61bcc33d808b011e1fcc3fc87fb0fee495c42e872d29061614767872514aa238452489638b9e068c4e948e18116023c0468da10cce3672455c725115512c64bf88e10961216642d9480896351cc39e87310cf6023c044912110b23f7425848598d0a1bcc398867b011e023442c885f10b622dc3fd89e51156521483e89630eba198c3328de0a2431a14a3984a50e6219ec044808d14aa1424767885910be216c45b87fb290a4484a3f875ca90f1c943938a4ea24319940478089011a198c34c9121223a3d42a3fc96305560c344f248e192fe51cc33d88e114aa3b3c42d947ea90b1bcc455872514d9520e379872911555206379867b11561ca44e7547f8de61cfc398867b11561c9439489cf14da0eac3b187610cca51f6372837491c351cc39e87310bf6043c1098217143a12944bf814d0d0a02eca3d813702722382a3dc08f0112023477e86671e1151e6342896092c71bdc387870b14ce258ca3bc6450e2551d645b8712a8e351c452a54738d062812a38c5cf149151be1768264a8db00b400c8250a8d308c4131537da6fa19caa32c78900ed518e1f4842ea8c3041405d49a9845a26a2a2dc7670ec1516602c81509feb191c3278d3c99ab19443248cd4919f3fd4467545582120c8a453cff5114e3bcaa11cbc9196604e45944ff588ae3fd2a0dc6530ca233422c9c12b0b251e8607f87a0a4f3181c019521787d6129c24851eb877e0ef41bf837a887b189421e51c58256165c8dd508f83e647aa25dd08f04de12ea8d4c62704c9452e27d85950bc1435e3418609093619c284bcafd04922c12815c5490aa6323280ec29305951b4e345874b11ae203444983450da6186a7f5c6e10db61b9c93e82ed04c13f6e02b80b49f57116c256804301ee137c1f48fab14ba2104958883710ca10242b0850c9f57116c256804301ee153c2aa8409203a1432791c54f0aaa156c6834ee180a211fc03f4e6d843a))))) (q (q (q (ReplayFast.packedGroup 6 0xd72b07c20b02a15836a5d88d72491582e74b86191d81568e197838f06893bae1c08eeaaa333e7414995189f3b1a147ce4a5b945e28842a48a5aa92b16a4a4a4a7589be29d2acbc5a72b2d40761c0901c9c7703d471d49518d06254291fc475247d48c60809230a8ff1d94a3f53d38b4e568a482c6f312094b9637792e4a54f018c95352b7820a4ada8a6c06327a5134e135914c89a3134c39e84d0ac13011422a83e90a6e1032b03c45f007a01daa51d4a325c1581618c831701dd51fe385875d05fa51fab01c04d00fd58063d488250d2157fe387869f0ebd57f609c92e0abf7043c96c5253a4a64b8228cc75f05ee14641bc8129035957e610c95f4abef0bc4a0655f5875e0eb407755f38b6a22c2a4ec0a7293957c60288082abdf19cc6b58640abdb024404b84d6abd71b8c372812c99970e0c06e80df077a332aaf4c0ff01712a5e1c98a96abcf07ec1dd55e583da4092af1c0d9293532a60f491ba989b313465455e1a1ba09ac75e55df8066067caa455dd83da448a66cc56d19b1576e19595d2a9330924a4c55d98e8e42aaa63d4c70531575e8ae91710e8e45d2ae3c0972b8d57560fd8376aba70e4c1af55d18bf216725d5c38f1755568e0d095a2ab9f0bac1788672a5c7010c97155cd83e2572e0918166ab9307cc8dd55c787ea00caae2c11502b9100620084a2ab871dfc19b548f8de6523a925c2f904c141a638290689903151c9254c4d99020e3c62655c187260f12a4ccbc723324b6a526d49914993e3e01c80769dd3092477449cb93963a1c7c7908aab7f092413e55b7824e1bb262dc0d901ae0eea60bc45108d63b024e5c9cb2b6d147e27a851e978b450476a826f21e5297e17d8260949b316c1ce8c16947f0e4c400930d06c1272e13a82691d2d271652f8a4d0b6628fa4dfc9bf139615244e24a25944a152451f4bc3978a2f4c2a88bc2ab7b3b2489b826f21d156ee059890e9e7b1bcc79e555d87260e545ff4aab871e2aaa56fc71702da063a569cad315be16fc56a5471a8e25572571cae32b7316cc56e55b7a19e3e3c7554c51866a0fe2605cc51073a302a46bc80d11ad56d62d594c0ab67047c09086ecab63036c0758222a9730824a5c559fab3e433c1398eaaab5f169c2cc55ad872a2e8aad5c311208d56a611680d0ab4f0e4ca0c55a58cfa1cb2ad1c5330b35568633e90faaa3b1c4c975951cab3f09c413d8e96975b2e7c1ce8bacab3b19f4477559ba5e246ba452c311114952465dc8395174d0ea6a4893f2874f0e9c1d44cbf8d0a16ac4bc4cb7996e32fc2b2854b15b932de67d8ad10ab232da65fccc10a9e2afa65ac4ff09152af665a8abd0aca153c65f456f8ac615bc5635599896e1d0a65accf9159e156465a4abd957a152c56d54e38916538c94d55978346167aacac0d901ae0ef2ac9c5fb0ba63fe2ac8c2ef0779563e1ca83c2aac35584461558d909a218aa9dc70d0ed64e2632a871aa4f31c0c2df852b27121d2228cc3b12a760dd2288c5190a2203ba8cdd19b078518163029278ab17157c61155898dfa1bfc61655878fea20a2ac2c30904fd51062da944125d222c2436c5670a9a2b5229cc86d0a71560eab087fc8f4b1e9444285c6ab031c0c29585bf27122002695cc37072a34aaa61c3292985499e759926729e12b4e2da85b715a522a645486bcaad755ac1e1557f861a4e94a81c88f071a2284a8187beaafb0bdc3df557b84b2186aabcc4fb0bb9531628794c4a79b01bc9e655778c863672abac1372a9d55ce0838084aae34944a9353718e164dc2ab7c3ff27891aee18486baaadb0bec509555daaba32bc2aa8ab4aabf557c65d854f157155ae3c0882caad31c3c3af5567821e088c0758522a77b19fc322868b277953f6a7e872caacb0c2435b5563a52a210235cc30d0d71558692b8582aabf152c2b28ad4aabb15442b58ac6aab70d2c90450518b6e4142aa5d54b0b3d448e1bd912306ed556601680310a6951ce3799472913f186c448c891113d555e18386b6aaab0c241888b70aaa70c1c823555181b6178aaa7c32924c553ee2d88760a8e70ca43bc92512a5d51062949440a77b0c24a9846d38e0a1b4a5e5c3290dfe0d125e3c307078515a62b48bcb2a9e2fc22b4cbc7277a15a45e14bc7978e158c5ea4ccb8126007caa448cf999651cc46795509a0f55141ba4ccb9a0e53ec6654d0799e6341c2ab8cb09997332c2a58d1aaaa333e42a88cb4aa9f15445f3554d89f613f4a7a554b89f6178aaa4c37706f20254aa25547812602541bc554586620ccc0195543812602440ec55418dfe1bf460652638de6498aa9fc1d90202088aa9ec1050a494dc63b29370aa770bdc3af55398e621d7aa9bc66b0dd954d63b483ab0ec10c9e1938336aa6741143a55531a7324baaa97c249066d54b631e86392a5714049175529a9760e548225527849253c2a92c88f10520f1aa81c6890d6d53d63b294f4a9030dfca4087692a05548e2958580a9a716d4a695521872a1d32a8fd0e504de3b12a8ec6fb0dfa3492a8dc46708c211548cf55198dd20dd285dc6f32175545e1ca91cca46b0e5491a55158e8216ac0d6837aaa270734168550d900e54328e3c6f1238d544602e841caa1f16fc68b550d8d960cdaa85c54d1a39542608080b4aa0f1b6436d8636aa0b16fc5f14b3182122cc2a81c3ab28f9540600d92dca9ff) (ReplayFast.packedGroup 6 0x4f129fac27304f63ee2528c64314a21c3407080df012e02546ce871b0e624fd2b69c6851241472e34391caada349642c34a51812e025452856cd8dca1ba431b53a5848a0b22844c67f274938e69fa86749c6f09cc13d8279211138ce3ff94f091d338dc4748e33053a38e2474c29f05423a1203ec0df01ba01f200fc01f14d501f603e83b4803f190c6ce80e101be037400f80d3120e23a432180e101be025c04a90152d995b3e2f185a30b3d5b3633a87310e351f2e3e5885309294dce04a809322430dfc1bc4e83a2424dcc4fe4e379c6e3a0c1518ea6a1871c3c30190c2ad970c8c1644335806200bc19a5647805e14c472a96470b315b261c082b105de0dec0f980eead8f0a4c1c0901d05a2040c05b4da184ce368433956c59be24f246f956a79abe5a9c71456c389fa4ea2545ca8b153604e453856ab892e19c2b53c4531c3953b63228bf294e733d437a8d2114e653b2b4fc595241550ee07d80f91bed057e08a815e94e729cc106969f19e94fb637f943b29e13b8602e93ed0839386e1248b9297cf1bd432f4b09907e21ba539cad71c362c242b3856d02ee3b846828a73020e021498d86f504262f9c1ab8e071ad2120423c93759c0a3eac7014ee195ae386c58485670ada05dc37a8d5106ae29cc1098cf2961305dc37a8b091dc25aac6864ee18dea2f9c29b8d0c96132c24b534be78dea084c1ab8e071c0235441088ee0965b4dd480f4b098dea159c09b8135161129ce5398be70ace2cb40998bd2ad83179c29156bf907e20d28f2c4df23ca407ab5ec4bd083d5aee2638e3ead7311bc23a8e1093bf03dc80f84a913bd5ade6af84711aa95ad60f195c4ad67043416956b181f6581a5f3c6f517cd5a7eb4f8be2ad5f19f46714be797ce1bd467c813916795ab602893b0ad571bd42b0813717e15aa637a83511c015a9e37a8bdb159e04cc59a56a5966a04dc58456a382aa063ab50c6451a155a7e09c8b389c371bd43288d20951f159c56b4a73951e29cc09c8ac6938b011c4e24ae38a8614fc70d4ad395a62b8c575569d8d0a56fe3018672aaf71c1cabd5167a1d240cc1a09166a5e34bc4adf569b8c061a4c33956998e524732b4bc3ab07c95a561e1868911c55a4eb478640ad230a3c91e50c38d2618da748ce9108ae430ab47c2f914255a363938778ad17041c10e55f78a0657dab44c69329e9258e24e8962abab140c27d881ea1b707d4aea50958e1e1a4c31c4ea5a12a3a947495095a12a09bc13590a8a12b425413a90daad0f018403180671cdd453e26f84e3229d008e01880290046006c1c18d06ad0b08c46cf5683a9ea4e143df53f38b6a4fcab40c5a30b5606b2b3fc73d0e820b3aaf4c04b2bd159f61ce832f06b953e6a7c837aacf71bfc47555fb8d0a0a4c1bc83750dd204a447b8676951b1bc43798a8c994f025417b95fa98b3329c62c839d182959e638382592b4559de2798440aceb46d41c792deace759cc85a913704d243a2b39d67304ee09b48675673a13609c484556718ed257d43b0566f821e17ea80ad0150d4159b600e8080accf1944b33566b84922fd2b34cba904922d9ab33c6491a79241e48380eeaccb00b40a45663806e0272b30c11902b9597e90e8d9eacbb04640cb565ba86a0a62b2cc1f306e2030ab2bc57b03595956a1a924caca71884376565185ca1e7ab27c46f087559361f684e50859592e01b8076ac9319fc5bd435f865e0d7ab23c1f5035559160fc816aac8702340458f2698a300c40178c50ac8320f43ce563f809e0942b1ec3890d0a56d2b1dc10703d6088ab1cc23905e64a82b1bc10925f954fe0f5953eac6b041c111563389f20fec9e25045a8320c44822563185e24d5c8f1562b89de1a42009c3492c56018c009562f8b46173c2cd562d85f609927e7c1371f9d2f862e68be10b3150c617d943084a701749cb8252ac570d141a481e302b958a627d84a29103171c0cb87c31101589e3418152923b0e34450891c91b331d41ce8c3e912b225446c562589421662a44c6ef2911447625c911cac471dac38d561b8cf619c2b09c683140d38360eb8e0ca9f71a1c18e53e5838e06b293ed27d04c50f9e31683e6a7974f140188262a707079429f95c4a68313ac52e533189be150c52e503d821601a40fd9382a03f13941f6842a95bf118c255934094b30a6412086709453048c47b4a2580724cc24f4c3d507961d0a4ecc1e527c927161f484490a6e10224dfc10509e212e405b801d0945266eb0d882892eb0e34a7d45f18c063e7219fca2f14a626fc2f885b70a920cfc51045f194a626fc11280e501c6035403489751476282c2b085f1221e27144ec832313360ef4b11882b0652570c9e5880d249209ac75649c5a21e2764b1183c4937f2894529422595be1c2c19f89c50dc6296411285a70b36064481e8a532c2628a438889e9144a26fc45f881310525702112ca2904492b7e5178ade93d7407cae049e994a627a419f870b13d616dc4ec562393b20e544cd5621a2d218648af561f87060ddab0ec48f0ce128a65178a28ac37204caad5619893a3952b0bc19325a1585609c896aac1f52042cc555b86560d7a514ca2915bf296c51d4a2994a62b7c19f49c594a627142db85b514512b7e385961514162b7c2b088fe95bf038c0348021002a556cb078adeac2b16dc5125613933616dc4da56119026)) (q (ReplayFast.packedGroup 6 0x33c0ef825f1df60194aea87a910a61e9c443802f2d9e3c34b7586190c263c1c7879633087e5cf478484711e1615f483e8f04add71d1c067962aad9f575401791551e0e3c0412f8efb0c3201940918ef70116033c0ef87a3258a4ac4b22816f030a5bacb938e30abab13b42749714a7af3c4412f8efb00ca048c0178021004e5c1cb6786e10e1e05acaea84db09de138c2768f0d1e163c1c2f191bd27ad57563068f111dee077c1c6808b019e00bc00c8021005a1e9c44386910e8e3c34b9a84fb2baa19e439f86852a920a62b9ac021004e5c1c07782150bc55b3e09381251ac6180c37640cf85aa00b495080ce93fb27f478447cb82c648ac80f42e78eb65b3c29985e4819f3bec1728f0305b23bfc01380cf0042488a067cefb05ca3c0c16a97072e6a0efc1738f1109fa3c242808f0707da140c78682df1dfa0b9478180cf02260d641b88ef70afa1f2c4fe573585ce1a6478855378eae54dab6ec4e30a0a3c246c4973507d65b72b9ec47527ad5cee27184ed09d23c2c7838f09012e2312b9ccf0303c63bd40ef8ef702465c1c0c18166ae6f1894b195735ae5214147848d8909ba143296cc2f125b14c4613482711df21f747874f179e2e3bec3f0928fade23bfa78bc03d07d213b4224860d085a21243c892b100ce4c4477f80f904ea01dc77c938b251e3c0cb1c96e905c23bf23f0c60d08461a244238e3102225c1c6b18efb0c760b9c1358f011df24c2c8f3941307ba0afc15782bb1e0603b477e91df045a088c292818308f63bd478283410a86096c3f08f16ae670b8c1424fdd9fba3c02b98ceff1e1e1aac788514da29a10aab97c77b13515cb6b038f04ae57007403f572981f65c7ab93c077000a10b2b92c44727d55c1eb83971eae4709bc77d571b8a7e3c32b83d71b1df603a413797071dfd5c8607c971f908e38c2aadd55b25355c763de884908615c6e4238e3101ae03a495082311df209d477f83231c623c0413a83dd1dfd5c669508efa8b9314f49a085c9110b221442256fd8a8e10c2b7dc2af063d4726037801f01de0bbc8e456f98a863bd20fbc1f702d959b69768ef8a867043494950f789ba0fac2494b31a3923c42423cf0121ee211c787818d271a3be413b8b311dfd475e23b966d23ad47263558efea1ef3bec4238f0f21ee3c448e48eff2df6490c1368ef8a393211cb7950f79df643dcb7c8efea1ef0bc408397050645211e8e48f07108e3c4487b9432a39311e48e454339e023f7477f51c9820e5bf2006c60d00123c2c1798efd05da3bfc17d8f1100c60b54a1988870d2203b407487450e8e3c342f985e280130bb477f82fb2e05001e0f180630682001c3d192c3258e003412d4007800e00248e4571785aa0bb41778efb1e0608b41a0825b0f722742adbc1252b6d5c5678496331e0d5b3e0fd875b0cda5b3c2f2571182163c2c0848eff08f25c42b89c069021203ba170c08d05c21e8a967c3f9259d5c463598f0eae1f0f34780570d82da3bd2b7fd22f01b6020281ec4eb207a3c3287bd0f71df65be6780938d04d23be287bc8471e220bec313826100365be2423c5bd1dea211c77f96fb2e19211eb7d833d1e0a13b4b7f8a5d108e1dec9218ef921ee0bb4b8350f79df60b9c30c822904b63c041a083dd21ee3c0ab86c107010a1204b80570b89020212b84c0ed2e0f4c1cb82c3dd1e015c0e3568f10ae031ab478556ff8a8616f477a56fd810a5bee0c68f00adf348047805501aa020202b7bc4732dad5bd63ee96f38d563c3ab78c27104d209bc7878ef91c621ab43ee8f0aa07b139426f8f091e16025c81e56efadd23c02b76c2751df15bae0c284571c615ba60c181db02d5556e0c28f009e2f18641f484ed08653c4e40a955a86cf0d9c1c4924c8c3b188c30e4c7f88e210f262ccbc7233254ba625cc5918fe0e3c6254e65989232941c78c7c9c933154609839d18ad31561ca839318092ace62c83950726301a555ca9715562aca54bca97154931365268c4c966730441ce8c5495f70e045994af59c9205cc7324a7b94f60a8414e8f1694f73c4c14f900a94df29bc53d8afb026e2bd253dc133026a2d52537ca7f14de04e453d53a7a74e3fba6c4cd891fee12ac7854d89895a129c7844d759b1236bcb718d749d9f1404767863500624f12b73c1cf2dbd5b967178e1d0c323752b71c54314e54c7e079931eadc31bd41ab8d68adbf014c0a856bd80ae5af2b6ec95310c55af61fa96bca72f006c9cb4d9794e61bd46cb8d050a9a34da6cbc6f50a92154c6864d7d8a8614f46cb4ae39b2635f45718a72adb714049e25603ac06184c30a8e1eac07375c3088dc8ab7b153465e559f8dea0d5c6a853f58dea0d3c7034fc780ae4ec27cdd2a9229a3a96007842a9d0f396c85a90e904d63b2272dce5b04e609b47434e5ba11609e474b4b33a47a07cc1ba4b078802128c19a86ec94ef29dc5998137160d2a66acf95bc952f2a5c54c4c0387260e546014e379f3638dc72d826f1f8d3a0609481aa9c6f4fd41388e46992b3a94b6d8e371d023a94b6d8e371d09323e085960298db30ac636838f191d31c66388c35071e3252b6dcea504ee09e41368e949d0309c474056d982125b5e02880809467006c018841c94330e4cb4c4a0f941e15342af8a32941f283c2a98a18adab04e49314a518b560a1a00fc65114d6007c070802b14a2) (q (ReplayFast.packedGroup 6 0x96c0048f0702b63bec30c80731dea0bac77e85432e2d096e0048f0702b63bec30c80731dea044c01080272e0e096c07897292e4218840778f0b1dfe0d0427a84f11e063c047868f09079a4f84741425b82b63bec94780731dea056c77d82291e020d0478180091e0e13b40ee80cf0116018c3d388870c325c1c1e68853077908a60048f0709da01cc77a81dd019e022c03187a910921e9c3bd815b1df6186408992a704b65bc400882291dfe10b477c844500ea1fbc718462180123c1c0398ef502260084013970701e25ca40778f0b09ea13c478688971e11056e0ad82a9805a098a0adc02d25463c0c0ad8f0f0c4e1884154439180123c1c0398ef50116077408980cf0a864b0a154c0091e0e3c4427680731dea07740458063019e044c017802d0c3a3bfcb9092a12c724c9c0768efd0f860d6c0cc857b26f9056e03980090322190c0ad82fb04bd056eaf596cd0c6e1b9c0964009801238c40ad80731dea0084013862b1df60d0478182a903ca3c3427f9240855301cc77a815b0c563bec78083411e06002471883910552183403180cf005e006401080272e0e358c3f088231dfe23141e68f0b077a0ed4b9487450e1e55141398f0f0c3e18943768f1102563bdc045960090470024a1347e185de237a315c2a9005a18d431692dd2e6100260ad80731dea00b43f08f0306823bec31592a108ee002478547e18c560aa401080272e0e10e423c97111e1e03bc17e82ef166118ae01780192dfd0f9e06d922e87235c7c26d82a902b601cc77a8027005a5c1c1c880d907ce3c3c13d82731dfe4d8477d43e78c5a189477d8f11068209bc2718f031dfe5c3c7854391ae0e4a8477d827304de3c3c77f86252e763c421bec0731dea0084013970706f90aa601782a927890df69c281111e064d841a08efa855301cc77a80cf0226136c27f84f909e63c347848f0b03ca023cb9482a906fa4aa2154c0731dea13fcb8d415b80e63bd4067811302b6136c27f84f909e63c347848f0b03ca023cb94853f2585056e017922f00e6056c914878f108e38c41c88efb05523bfcb90862b1e164e2cb90960704f63c141f38f0e8c5711d4237938b1e1e4d2478242a9805a5c1c15482ed0c550e464238e3102b648a43c7826f07223bfc06282a8872301cc1398f0f08ea11c49c5972d1e15056e0398ef5005e5c1c6b187e11e06056c06681dd1dee04a409593c510460e44785935f1e2211d48e48f0e90470aa477f802f1ac64f141c8970282b701cc77a811302b51f860398ef50226078c0adc15b06fb211c9c58e30855301cc77a8063019e044c01787e105e20bb417782eb1e223bec7818efd03c602341be87a32e523c2c91784751e1e184c4d4877b08ee1eec718938b05511ee63dc89a88fc3008401397070f930434077462bae764d14788461d85da097a1bed2c727ba26a2093c7c910464cec116834105060c1c9b740738032187406c80731e220bc477f82fb1df609bcaad8e3080e7221430e81231dee022c0938125019e358c3158eff05da3bec9eb80730b7a38c41398f0f06fa4894783437d9df6019427693272e521f847854073a7ae18743158eff05da3bec03281231dee0bbc78182eb1dfa0d6c092837d110a022c06795d5264e56a478386190b7a3c04718807303062aa2ad4c61d01da00bc9e253d782463bdc30e862b1dfe0bbc78182eb1dfa0d6c1768efb045a033c95c82888c575bc477d93d71c6200b409281271ac609ec78782630c56594a9ebc61d01b20064aad48e584d23be435696f51e15221630e80ed02463bdc010802703be3c0c423922305f22394718461d804e0084ad488851e06097c77d8127024a00bc6b196eb1e1e1874783922708f238c4920c26f2481187601380212b522214781825f1df6187478896f12483488c77f48538e8a1a4230ec02704be3becad496eb1e1e22147818127024a358c30e88531dfa1a8409281272a6d214e0178123024a049cad4802700425c1c0778d6304be3becb758f0f0c3a4f5c07888851e06019477b808b019e0a04b8a86ed2e4e1d6c78681e10f52214c92086691e115c9eb8391eaae2b1d5c8f555a9ab522214781825f1df65ca48e18f0b1e225bc477f970fa6163c02ad4d6ef09b6036c4428f0304be3bec03281231dee022c06787a910a656a478896f11dfe5c3c19155a989b6140428184fd1e0e3c349208f08910b097c77d806502463bdc04580cf03be22148e195a909b6140428184fd0f523c1c7868f0910a649062be9240ab53221412f8efb024e04940138d632b52187478796ebae0e09c41398eff2e2638c2ad4c8852386048c77b825f1df6049c092802f27ae56a4b8a8f08ab5300bc44296eb2db63c1c8e181231dee022c06781df04be3bec0328125024e4f5c3d4885307da0194b838d63092a15ecb9386ed0cd656a2b93c7550bc95bae44291c302463bdc04580cf03be097c77d8065005e049409393d70f52214c78697271e1215f424a83ed2dd55c9e77b971580ca19b4ad4d5a91df94f5e9eb8f0d09d65baeb6d8f06a7af358cb6d8f0727ae139478456cf9dfe509e1378e30a7af1a8433487550dd9470e01080272e0e03c4b9480ef09ee3c2a442c1231dee097c77d8021004e5c1c78893d701e25ca40778f0b09e613d42788f071e1a3c242be853d284e22148e153d79e224f5c0918ef70116) (ReplayFast.packedGroup 6 0x1ea4412822d05520bbc3488289073a3c0a219cf011dfe4fecb9c43d786fa3bf411682df108e38c4780815b1e165ca477f800700c203b426d84ff0a023c3478882a92dd2079477a42a9811a1e9c99d82a886fb211c718826b06f9056e77f97070c3a3c3c00384f307ae3bec0ad84750a4a033c91f94fb063a211c718826b1df20aec78094c1069d0f5e176862d1311056e30e8f0f000e13cc23a8d630866056c788970700de4d9c77e82e3019e48fc252862b045a0c7c17783d71e0612dc2628f091e0a13a41f58493109e2144963933b110e26a4144839d0d21001eb82800688671484067852505cb1a1c4bc4007800e1eea170c47b1ce9001e783861d000e056c78884ed1e1e5c2431588471c625c1c6b1826b2e1e0c7477c8f011e060afc15d91df0a4a088c23d81831e0a3bd42a183e90682078c219922b283d001eb848f070c565c1c78580071e120b8477e809526ce4d8477d87b900d63bd44238e310ef61df417286368ef7078c31b42e19e0e18ac4238e311e16001c78482e10f923bec16f877b0efa5bbc77a47c9ae125c1c03682ed120d0b860038f091e0e3c2c17087bba5fa3bea170c62b108e38c49a98841257208b416f877d26f23c0478897392e660bbc9a140079e0e3c2c26f88471c625ca4b848061000e5c1c04b93611df65c143dc8efd06464de478082ef1e223c0cb9c82e1258e452c1a0970c8f735c1c7d893668ef7137c4238e312e52018478083cd1e065ce41a082e1258e26a23aad63925da0b421ebcd6307ae3c0231bc3d31e0518ae30e8f0f2e0a4de4788862b1df61864783860d0cb6111430e8f0f2e0a4de4788847508e23c1430696331e16138cb9488471c625c1c7848d892dba0fac2f38493109e088c962816f2c0d18ae306946e8c430bc49e6461d908e38c413982792cda3bea2e5c05125350e4608591d686fb3bfc77c82eb2df50aa618f829b2e65097e118963e84b711e4316921b088108a626f844727b1056e0ad810b1c623f7477f8f0f2e4603648d4415b9fba3bfc78784f72e0e056c77d826f262238c20adc2fb0c4e2622093c3f318fd033e29085a90a4901ce34282d2801b044496c4009a51a5bb2003cd6300123c1c0938ef7025204ac00384ed09d6139426f8f111e1a3c2478585950cd21bb43aa91d8800f001c788800d1df6056c7868021004e211cafb96ce800f001c0ad8f0d05523bfc12f80731dea003477d825b019e0024783861904510aa600696f11df5001e12f800d1df6002478380731dea033c1be82a91e2218640038f0305de4a3a1bec0ed04be003477d815b1e1a002478380731dea044c06097292e423c2c77f837d05e20bac0b18f111dfa1eec30c972e8553097c0068efb00e63bd4067811305fa0bdc7818efd03c60d049bb425f80123c1c03996f8801b097c15482ed1dfe5c840398ef505f23c0c0f1800c85cf13ecb4f425b8042009cb8380f12e5203bc27a8f0a82b700b40ad8efb25463c0c0ad8efb0c3a3bfcb9080731dea07940168263001a4a820adc1991dfe0024783815b1e22186412d80091e0e01cc77a811305d60bbc77e8f0306821ee44ec425b80e63bd412d97290c423c2c1a0970f1e05096e0048f0702b63c4430c81991dfe01cc77a8547019e08a60038f031e020f34983415b83323bfc0398ef503ca00247838547024e3bdc06781132e0e0bc48e1815b25524b0c0b783411e060f4c08683b5033e086a0ccc26f2e3d056e046808f0fc23bf2093c0091e0e01cc77a8063019e022c0ee815b1df6172c77f82e72e4218340938f0d0a8e13ac64087a902de2124b7e8433088a0fa4782826f2be238c2093c25b1e06009c2e58eff024e0084b8382291e2206440048f07005e00643ad819909ca18ac784419984523c4412d8f030eb6009c2e58eff024e0084b839721072203bc0398ef503ba022c03180cf02264c9c3e183bf06b206642bd939284b7172c12d8efe8b9708a47888021004e5c1c17891c30f920e461148f1100e63bd40ee808b00123c1c03180cf09b613f428184f70f523c247868f0b10920e42173c2291e2201cc77a81dd011600247838063019e3bfcb9086370f52212417384fd0a0613dc7848f0d1e160e461f68547089e10aa173ceff2e4201cc77a81dd019e022c0318637264e4ae40ad8efb07223c041a08f03024e0b9c77e815b1df608b4067970705120d641e783b485cf002478380731dea5c1c0c882291e223bfc093839102b63bec1a08f031e020b9c78685472e420774067808b00c618dc3d48889264e1f0c089877b0e8a172c2be87e18cda3c223bdd707077e19b41ac89fc85cf009c010802f00321d6c74783bf07925514173837a8c6f01cc77a815b1df60e441a08f031dfe049c1148f1103220024783802f00320084013970709d613947868f090eb618ae33683bf2a8a47aa1c8ceff024e056c77d80091e0e096c7818391207a509a1c8ceff04b63c0cb9082291e2201cc77a81dd0116002478380cf02264b0c2a388731e19096e093972102b63bec0398ef500123c1c12d85432471096e0048f070042009cb8384db09be03bc785810b284d049eb9082291e22056c77d80731dea07740048f0702265c1c07682fd05ee3c0c77e834106b6049c1c8819909d615ec786869b0bc908a60ad8efb00e63bd412d862b1dfe5c8447282291c620d043f08f028c57)))) (q (q (ReplayFast.packedGroup 6 0x38424f859d0b3e45243738678a9171d7cafb8760a8ef0edc8b15471863a44ca9b4c1110a493d3e04680891e9d4b369669369203d40de29e853f206d3f6e26a8fdb099d51466778681173150b61c48b48a84f13f452154258cfa230aa10c49d05c1266e0c8899aa83f3c241e24bb18e4e1ca45d85415871e503cb3c540783ea06ba92cd259207149964b5926524a54fee37f8314a7cb142435e53e18dde51429eec693103d4f6637d9476a7af0e4c97c499b93360f129eac5b12b554b9627e84a2865f0e3c19783390ffa201c3ff8809117a20a497253cd81220b229e4c2fd07750ee63a0873509e60ee297cc3c525f24baa9d9c67d19e14e668228bd8a72719f46325377802a00840349376a717562418a536f830607ac9b741b7832604e40db53858d2e207a9c1c1932b064b825cec711069d2c2e5ce8b0b02722ff29bcc05d27914dde0a8818ea6df59bc10d4a9582165c2a53cca792d4a04d40998bda94f32b3c53c813915292ed61ca839317392eae5d58bb4a6c71ca49b0c38f24d54d7e1c98725118614bc96086cb2ba5494e1c7835ea2d3458c89586ad22d133662b38cd8836f494c0db534ba9161f429a4c66f0dd939965f08fdc9c9339247325345824a07da9a1c69326f91d361ce874ca6830e7445853118cfe555a78bc6031e2d40260879008a5fb1c0ca7f52f78932591a97ac3812bf54bce0f793b297c3168c5f052dd870e527296cc26f28414b3627292f2a1ef129c87b4fb182223ec2172c5a905c94b1e26f9724a5870424a804c018222300295ac09126c542563019094a54f03ccb25528f830258ea88ec4f1223949d60b99382a48314f49a04abd80562af291fc76b29292cc60e78b30981b06fc60641f18112590a0d8c1f1036148e608296ba8a330ec428c4ccb8706577a35cc67f0d711b3e37886ce998f1c34a4b4cc38b46545255ec017199515be2b78abc997332e466385b7198527d64fa95c48877431421d84d48fe719c433b85010fe5486e1268251046659fa772c1011c7d28f651e8ee51dcd24ae080892aa3e7016493a4c8f83ba59820c5c18b191d467e14f96629ceb13c473a4ee383e64cfa76bced708ae113c2248ed89daf3b5c231845b1dc53b5e8cf84691dad47ae240847f1fd5476617c8264940f1a1c50351d7862254928e4c68706e65374aa251c3891a110c24551a9a3e613d406b85e293fb19f44fe51518b520a1a8a5c1932ac144069cc8712a1931a9c1e1503d8d0e3fea80dc67f0ef1402627b86369feb19549034fddacde14842fd41b7827206da7d8c4f70a493e660c680848bb33e6407785d92ce13e662eb8699296d3c8e04d91c105593c5e349881f0cf21a146b54f118de232ca679ccfb0ace2b72658c6770ce22ade17b86a08adf2adc2ab856e956f2adc2ad8567195d2ade55a854d156d2b26a38955f19622b242ac8cf29d0702349664a7b9d0629ec78a4f0f821a088a44ac33507fd186e3459419112a186a786d63904ca0be41ba4f0b862244da784d26d06893c1e37f8f058dde4bd2747c3ab1d1e54d2781c5092b413c061268da89dfb3bf45c24eff8ed20dfcb4b4efd8a922e3277dc8a31127224cabd48f380861024b20809e8d8f17f436388f30ce53be63d386e72c313bde1c9874c9deb4544864826922013bb6313962c9d1f1da41f295f70ebd3a0e04c8a7b20120a8c80d4e4d87fe48ba718c01b2cc9358e17c940295270364a7b4a7794ee358c09a81391525358e566813317b126063b789809a5321043c5842b018a01da68dd1e1090a345627884a299f3045c5124cd589ce4d2a640c0eb285931fe34294d0984b04740d64c0d823a07a40d64b3182022ba602980b695b755746064aab9fea3352554c68327a90b9636c82e4954f182c3d34a9786e2164a041c04f0105297e342829307020b424fec5090d69276633e948886bb20a4b4e881305020d724c4c059009e063a483d56b0d6d225e017801d029115b679188970ace15b467948e5812e13eca0348df8e621cfc1f248979e46225c68d48c58a2a47f244bcf230ac233e2443c67d19cd221668a85b71a5121b60f4968a90a321445748acf0a922b6a429c8531f3205dc734485382ea05cc726485190a221b456448518abe5092423ca5f0ce520963438520854f0a9c95a833690470d1c29f88b08fc3046477647c9985e153461247bb83f6178a3dcc685052619da3d3c49d28211df608280b48ef71a1cadd469189c2079c3cf463785fa5052315c11d27c9187654b8aab072a0e7455344e980ae571a219c6a109fa19da1ebc10305624ffa1bec49705c31a0c40f4199897a50da003c0070332043477f4199908e38c413a826f03323be41188efa855303649504199800e03644238e3104de5c620adc4452189002627882e0800f001c00481991df50026003800905f63c440ad970084bb17cc173415b80120bec78880072de6056c97b8f0682b7211c718815b000e51a4b76415b80120bec788800704ba211c71882751df23c0496a8f171e0900260038847001238c2003ceff0c3a3c3c003815b1df618b4a37415b82b63c2c77f800700de5c1c1eb82a909c613747888f0905e2025c07742a987ae3c0477f800700de5c1c1548f1105e24de40778179079a4dca154ceff0c560df477e82df02b63c2cb9488471c620184219808d0f464b1c4d487a72676) (q (ReplayFast.packedGroup 6 0x33122b4c291071a0a0450f8767195a3c4447f85690cfa230c96093f118ba317c2af8c62943f1d0c1b3942d164a15345934a1b870242ba47fc72511fe334a4fed5cf264927de4fb83712c3127de341849d0f4e19d4301887293e33f244b186e71369265628185e291ff23fc4ca8cc913df32f42a48cb293c70e0c7d749b58b4a12743d396590b3926c600185312c4a00ca4cac5a30ece173c49c86e31f9239924c7c5a30b9e1b9c37085990cd2242a317c0030c5d24e600185cf0f0655ac48549118d560f0a486c6930be1242e2e792bc920f0c4448349098b4a4f0a395c3b10d361d7a35bc72b0d9a0c4435b957a91ff1c9c66248fb86962b22476c00307564dcc7478eff0dca503414a94f691d354d437185a32c1d0896349897c81cf3bec4fe40e58c061a4c339873112f9038e32d8d9c80db0dc40d7406980061a14a8782930f7219d43748afb0019017e0869482804356dc0b340158c061a1433c8d6b29b1000e034805f00da0d2c48480e500da000c02f8069069608940108015029e4064073854f01c619544f740e7844a01a44f8953b24c1039602f806900da0d2c112876d0042005438d870d029e038c2a79261203101b64da806900be1db438f870d01ca4dec07386a1044a263c0368911121623b4893422580be01a43b688e9044a1c7a474c069214e017a3e5c2691a991b4e12c86490da501a63e58a2100d2521452947cb80d228ba20dcda504de369a19fc6850ce50c3e3938f04860b3ee420d8e4a82c716140a4d09121aa09d474f406980d2085c02f40d585264c14035c6e90f7101a61a98069131e0522034c98f121a017c00a806b00d2214c010898f01a905264d888ff0a9a23ea071c99500be008400a901901ab084c0a4405fa0760394795930700be434c1378275143d017e0728f2b260e01b4035806900be399c037ce3d1cc5017e072893901c63cac7c8930701aa086c0e781bf03663b4c81d89e300de01b4034805f02c63a5474e8e791c6a287c1878305011607749d187930f3e137c51a85f32125058e072893901c63cac7c8930701aa086c0e781bf13ee286c19f806f00d247dc1348eb11cfa150c0b1825906aa195451c416382320774034806f1d62000c0b187cb0f6a1ef42c292b910924c7475d866d11d2555c75351f781ca3cac98389e300d20c447424f91a0760394035806920323e44983921f04d247da7c8c17702ea09ac7c8526382ee05d47cb521f80d601a487f50d3a07605d4036806b20164046135901094f723a40ba8a7a9da724e47694a1b80da01a407280d5143540ee49c89089d47137c2154b9d8af6128a51ac06f00da01a475184eb1d3924e649c89f7800627da50dcf2b0646325250ad5fb2075282e19493fa93f30ca43939262927324e450d49ab871202cc34382d2927328d449c820d13f124e650589ab02de278c07180d5127208842f38311002a00840a880e501aa0c8c001806d142a09647dc4a15942a01b4035806904b2404474a8115007215dc43788710f661e3c0ae8a5b818201da50ac06f00da01ac12c90110a86434a49cc9ab127228524c1c7672ad124e64f180e301aa0884a9d8939130628ee18894a4942b0d3c19f4a0b973a0cfa4fcc54914a50cfe4da89f911f627e419f898f142927e64da833f0abe294c4c7854d11fd263e035898e867f0cfc4da806b147624349bb820d14b526d60b7806b00d2008400a814f10a526c62b3855b1415263e1069376931759b4856433f93160394071937b077a0cfc4f180d5064626d44fc498b867e263a47ec70d0e3d0cfe9bd80e501aa0c8c4f180e300da01ac1de88fd067e195407280e70d420354191921f13621a2c4c59138a43f278c07280e3077a035419189b5872a487a47ec9b5062223f290fc31122550cfe391921f067d59b630c90b6accb2aa43738fc8aadb0a5c1bd50af8d0a0a4c81f83790dbe1ba40fd87430ea23e721b9c6ed06e6596a747c37f0756551c74748918dd21b94375863d2ada5b3236ac6710cee0bdcb2d46cf8d9e0ce436886d5215d1ade44886b6a6cb4d941a45663809a020270dce1b17dd59863d092d30b52372ab29c1931e795236049948cac97168c29a5647a836381ab21d6431ed203f47ac564381ea03dc899514dadfe006c95080ed245d3e6e239928687cf0fcc23983e6881712b4021844707d208a4b5f840a80173e6c005914c9e6302240478f30ac83164427d8400ac775c740ae4f0b8ca23c2ab03c1932b0158062768430a60b0e041ba52b389ba12a42869305014144ee2a1913a90a30fa4959456d8ada2142afdc53f0a86465a61ec54318794ace03384ed25655756aea85dca06b40bc81a9020881b14dc023840c8a6314cc29850358d5a40d2298c5310065577e34388c4abab17943b3875eab7707b411055a9a25e150c81051a789be138c26e91a6aaef150c8bc5351807e06d49a853699afe03b49b446bd8cfa1424abb86bcab4307bc2fd5583a70a32c2ab5c76728b640242fd5561899638faaafc7b909fa3e72aadc05504a1555e11682df05095456342860b052219caa87c38105264eb20abc6f30272055a61ed2c7187a087a42fc09510bd4e1e0459386aa0314fc6474e8183e60dbc74054ff81ae03ac29254fbaa1e34e2660c5b50b663302a7bc3ab29bb0dfc1ba549d8e4a42ea154c2a90101525e028841ea92b) (ReplayFast.packedGroup 6 0x1b8ca2d4feb84de44aa56fcfeb1d3e1dea0d2c0f315bd009e01381a4a5ef03dc9a8519f81e6467a740c6e51d0101b60f9806ca5e7169497b5019821e4bca669c01519a53cc60458f3090471c0c411436b86d640627dcc0911f711466074851895bf010c56f488183c2220267cc17719f1172627585c8a95b1a14b634a2582ee289248cc7291231341eaa38d06966f2cdc2af94ac918b104c4624e818dd63a04b1754f38e264c4645e883111761e041869695262138f61d983b11c7953be1ce8baea9b31cc439a82ca864b0af4192514b8a5616fc8a554d18c8a2d1a3e4c7c9297f157c2a98c2090d7157c43554b9a9e6309aa53c6fd0dfe30c23a8c1f30ea14e6ea69939a9cfb4b6ca788c049a1334242af950a989706a4625859d0dd6436a625c1a90b3d06961c0802f0032341c73e828b034a03ba559cab31895224636f8890991353bca5f46fb8df652e2442c8850b6a529a633cc89071e319a8f9c37f23e553165eb854d17c552e637e86ff18654f1e9e382ca9d03173c740945a982f305c762845922f15256b0888d4a91b1be43a541a78a62069c72a548b8aae158c67a46058c0a18e2a42d6db22aa1d72a41c0ab09a9499693285d3214d50d63939088a49f16ac3b7924ea85b043418f43d181b203b429143c987920f42a06d63329c5211e1338846a813036405b4d099a12154c67d4b37966e2cba9fdd63309a14f260f993c8a78f539c167526181b603ac1104a8fa4c22a3c67a53af8b461d0a9d1cd1f1a6a4e862a48d0aa73753ec6934a5994b219d29bbc6e70b314dce06b9550a6cf166439c86eca67f0fcca95531d8bc607d42cf52cf8596556c16752bd8b6e2e32679ccf30a9a156c56852ad8a060bc40775283842a18da791c6811e4549961029126a4c3156c2a68acaa3334b6c8cc930ea14f1d9c85352238cfa5a3242fc85f040a2c9a34fc69f0d3a03ba90fc725250547de1c09518829704740a551f3874e341a358c6b10d4654a28f7c29306f14726294853925c146f62508670997732e42da85bf197546060c988c3258222fa40fc6950d2e03ba071c0e3103d4526167921d2ab506e60dc8586a24f085407750a7a14e1d7286ac0d923dd086e06d80eb043532b633e8caca1a7066c77d50c384922f227b1c6ad1d95393672690c30952129c7b150c3a2da12b47b34e4d9ed24604255916e995332a40ec424f9ed600dc079824e94a71c2c85394f486cf0e241b34939a7420b2a2b7d5cd2a7d15a619a8e4c802b00542b483ab14a6233c2b482170add23a62e788e890bf16ac49c40038006217a857c003291914c60018530a14f000cab55093800647ca848c003291540ee00194948fe7000c3f9500980064022771c0031dc5176600185d8a033000c8e448e580062392302c0030c093fe600192ac89d3000c2744fdd80064b3a006c003001918de00186369f73000cb644f91800659c2795c0032d05329e0018ca69a0f000c6834efb8006581277cc0032be93b4e00195f89d77000cafb4ccb8006332a753c00329713a7e00195c6874f000c1d345118006144274ac00329893a3e00195449cfb000caa449578006255a73cc00326cd39c6001940c9ccb000c99f4e3d80064eba71ac003244538960018e709b47000c7fc4ac180062b02631c0032291317e001939a81df000c0774b27800646f2019c003006515a6659856919051af647f91d68ad32c9c35e85690eca1bd400a8bc92846317c33d867d2c923fec2d48cac98bf3c4447f877924a225ac60c46bd8ad2317c37a80150eca584c78888ff199232b433e888f11421af262fc569041a4dc262ec62f1f392f862e78fc89273000c3b3959281c743143204015943e005449c849d0d064f740714b279992152465e4939964e287c49c870b221e2b2249cca1f0eca24e400a40c381861672593ca1f002a3c4464188ff195a19f444788a1164e332435ec3110d792c9e3b28938964b494c8da819105023be2591c3c305020c044a049398b46173c49c8fdd0dc62f8258cd5bd19652c1e34394d09603202c7de44018c0657ba00accb3002a287c200870b221d294e3df869301c528e61c385ad2c4d100655d854f1979005650f801508023182510c7ff061a4f1a200c6f50eca3c446628401239623fc6418b7b18320e3c84444019906508c5e48b290326499460c43678d0e02cc1684015802a287c071870b0dea5a24301859303ea4bfc376401586ce1b7437186e70dd6287c3b2840114425a2434993dd1e2e00541ff84ff198d28860718a1e8807430c84a91e11e2d100637184012c8250221b3c3670e7a100c510860327ba478451c4a2181c6100e1b387390e661cf4510870f0c061a4c9ee875f23c25a4a1b3c367143e1c2caa6840294731bd4385869329b25a3c3df44038946100c37a8b0686cf0d9c50f8a2f01c528d634c94f4945f180c3498678944332b433e8aab11fe33445178cce86cf0a041b38a1f0dea1d9438587bf286a1a6c33282990e860e246568cc514422ca2517c6fb1e090d9e1408367195a3314510c67d18c2594c5e4436785ea0d9c39b86852cb61c2c50fccb30ad332f42a68cd086cf0bd41b3829914b208fc3ad86932a6e1bd450f4367871a0a0478888ff052215a437a87650e860d9c58c8b2316024fc496094248ad315a436d86710eb61a4c50fcaab0cae38946d18e2d0afa))) (q (ReplayFast.packedGroup 6 0x1b6c70643ad8d0a1da4a5b86d91c190c7ea5388ee862701f438886f90ca223b43b483e506325ba418982cd03fe33aa189c6850ed20f9418b83190ebe1d8c37088e50ce101f637c865111da01f438886930d360c4ca2e85d886271c4434d876907ca083c18f407d80fa1be432888ed0ed21c443ac83ad0756084c47c835312b6100c189865e92b71c442ecd1d90cb21764940967291f3194410588ec8eb31da41f28763269e4d7410985dc8bb31964b64407d8df2194447688f9075601f41d68711294e082c1a9895b0eb2083c2ec495b96fe19443b48711044a19647048f0491f31c4437c865111da1da41f2875f0ec61c3c32c946f04160d4cb2290b522ce59a2476c6f911da256c79196eb11f21bfc3e4495b8df223b44ad8f23294e1c4c45a87ff0dde57f4a2396ee9e470e143b483ab1dff0a4c97a947c92b71c443778ba9179e1bfcb3d867d116a511c5d983ab12b60c04b67910091db23b43778eff0d8a1bfc60e8b1516ce59a41848f229dff3bfc5bf88eb2a5e22d43ff96ca9dff2dfc5ac8bcf17de2ea418493e492b7256c77f48ed91da2dfca5c86ff11f323e4b7748ed8df20eac47689838d26260a476c8e916fe1c4437d95ff0d1223b2affd5ff11de1c9c5c848ed87561da43b185d312b623b2b77cc6b0a9a31ba37cc6510df2342437c821719e55ba6342901d14be4b7404880ad21a60e9caaf86e90c5e067c81f46f9add21be2b76c7b92abe128a37cc6f90e4a3c14b75cce90cfa157c66d56e9842e276466d8567158557f633e8b2b18ca57f466d50dba1b6178a869c29301aa44848fb84fd21a55b761c696cf8d1247dab66c65f1c0d0ab618482acad972e145ac8afd2c2a2d9ab64d1d91d0d0f961c3945d07c95b1e8ec8c94ad77024c04b859ca56703dc95956a58d125872b4fc4bb1d3a3a3229cc1390a725852b4bc10905a54f9637f871311761e049f2552f8e2622d43ff952f0da23c125efc67d0cfe2df2581cbdf03262c0ab4ac49d155216943dc8cb10a0603ac06156938e820b4ab45c1f501dd5a0e0c781eb02d951d63629474abc312745548cb1182e13dc7ed51bd903e46f29d7c67d24d51dbe3b793aea157578485549f583ca27d2b3cce9509b159c698d8a9509a159b606980df06462522b2cd3590915519e04a809101a6037cb654cbb9976005285cc3d11afd1f6e3ed9556a11b0144900500da11a40341a090b89d3b12eca338e9c81c7180c0714b7786222ddab29c49701dd3c5eb198f16abff19fcb2c4f17adb619d2675c69b0d3203ba192c05506490c4e3878693044a1d7c78b831299d319f46744cdf8ed20eb4aff4ac599d6337c2b08ac496ef0c245bb54b38cfa321a9eec7690e1e1a1434993dd044a1d7c27d83af0bb948deb2992369e2f1a4c301843909f63c5ca595665893a1694b0c859d0dce1d3c5544b458d02338a59ecb45166a152459e565986124402b29c58b296d54e63b386932d3a08944c1828d2a7103960729094ac4f03642924cb5996a470a32bc657002955766908d0d0a9234daa9cc5d507694eee33986750c12128a94cd3bb2c8a1d828ded569012a18bc8de80329a57140c6584be1a532133a2c0c5812a4614a467a40e58c061a4c3878d6b01ca19cc6b19538972719146224b6d8cfe2db24dac67f1725263e2e7898f17c226d49a84c538d064542601c67f16e52cce6298c031665325e6958c96aa3716c434496648643044419054db86ea0ef4a6ac37503e60dea910c0ed04c146ae33f8b988cc3182c3304321ab9e0c82627c603270a4f4433b4bfb97f60e741ca8c4e97f72fec1c98c08a34b536c26b46618c5e198404a9568926f24dc298859a98ef15245504c7181da5352629cc77193e0e3c6214c1781b2036c35046618c5e19ac33080df24412b6e6388adb073a557462947878e4a1e1a442c885182d468ea8d91ab234a113c8d15625861a3c8a8d5c45b089246aab08c3fb086a32c2b02d6051a1931b65c2868119b5302e7838c4897fb31b46058393072a2ff2b07c683282255ec3385605880e33baaa5c5150d0647f29d3c67d19dd4c669e2848494474c646984a0f941e288a910c6092ad2488435051a189365042860d54b0b3534ee68a91e1090534ce3948c7c96ff19fc33e8b7e910b221469985b31a49305e4428d3a8caf195c60b4feda05e458c1a090e49dbb3b74236846108ce3b62532ca6523424302779cd89274e3fb2722ce4504d2391a76ecedd08c6116c7794edd9dba11a48d255fb805e1072afcd0bf21e609ac76a55b7ab6e3a5a47ec76d11f957de0ba9012abeb3a742248e9aabdf57bc309861522fd57be870861121d5571e8c59173095a3daaadec01d087d56de870845321c9564e2198672aaf70bdc14c556baad2478c2198609244155a63398675012e18ba150d08b1e820a848654ea1aad23a842278e9caad3115c23490fcaaa34594818834121cd333606c80e9043932ee9178ed6997332ec65c8cc1199951ae01c8037000d4306532946a8fdb118c22b87ed04ea4302aa2cd211a5e16fc6a04c17982e5512aa4c10b01095516764918b08a645f2a9fc6871cd954660878522aa17322c2a68c92a89b0254048944ca9f7343c2a68d2297ab0e3c937486b90d62f4c2a98bd4a917522c58c5299ac6612125b7c59503ea4a624d5c30916dd0d9e4d5805f06cd53de12c8bbea6a3) (q (ReplayFast.packedGroup 6 0x9ec13990d09d333ab41388e98ac8b0404a73563580ce023c27287a2ac231e5c95882290c1a1962580cfcf160157865de824916e556c616882d32b330baca2a53e388fe57c29cdc16b02d2035c9f152898e6a1cc418e93091cf20b426b1ceed1ac54a065c2824917ad288e511939b1a45299676e928914c946661c087690756434c77f4c4b8b4a1a0cb4a95e080d701ac81f496386224662054c3830b4e1a0c24e928112c6312c36e86e723ba02a22b4c569245d563689d958d20f9526e157824c928b22d445988752372251290ec625280944ee26e84a724b942861b792fea00f20cc83e4913811a244a752c7b3107e151c2758ea51ca13bc6aac921c9d3b33c460e8395190d288e9cd8a229ccf12d4acc4a7d86120c4453e44bb9cce12ec77882691d3a150c73144bb897609d41379006a06f07b40f794cca02356c460b949b0d41134e0bb84d302ea3e4a1ffc3ff2909399e8508543201640447335023a276408a50ad03714290afe15f831c9dab3a2485f914104ea3b52744ce891d5a09e484e49ab862226aa6b1c7bf1ac653d2744c27704f63a22affc7ed21421124757535781da4d5a821c015196d39ae821817702e639aaa2ed45d03b13c3e9848f0e9c6f38dc73b817302ee399c1388e629cef05cc0bb8e76abfb58e4a3782c8abbb577453155fb803257ea4d9c9b30945577e98d96970109565e17787beab1f113c75a50a19d3a4282ab5d1d92c5a1efaaa1c25902b23e4aa9cc441087e036cb95552f80c2019c760514589de13b48bd475da28a50143ae551b8e6a1ccc0ec81e92c6953a627b86a0a9ab169c86054d1a1c213ac87354a180ca5282a5bd025262e0b3aa56c2130ad9528611682df1d055256168805f05a523e628088f8a907267c26854758b4a2c1aa2ec1e91e1d1c060a282208c371c0430d54478dea1d948e5543da40a25ca44fd4950e9516462c885dc8d9b515c35a86cd0d8a227a9f9c67f0c921a2c9f954358cfe4fcea1e9564908f08c442353ef99a616d466253e596962fdc09c8d0ea7c31bc43798bd69d3f3a7c26a53d3ab9e55aa9e6c685094234ac1f251a5891e19da5f8d1a50a3915be964856e8877431421d84d697b72fc49f78bda8efb127429389512c1e006c3be5319903e18e228bc0db0a2e4c629c2c81f26794ddeab4867709fa18da9b1c29107c94d7604a8091059d0a3e1478022a39f473c268534381621054aef52f3a8da516220ec01700561074af64fe5812a4f32057c5ad015e3f927f0c5ad015e3f82054c683241e19c4a0880a900050dee0cf837a9a5734ac3385249893600ca4cad24907064a043738994a4931a0c2d68383249253a49405249834659921f2c5a727a60f924bec603249110de21b96108d3b175c34e897ca5bb196470350d3a1a6543a924c81f24914a0624e9596a4931a0c99e8671052a594a4cac5ad093a2aa44b18c4b13290efe0fd83bf05ea0bf499e51a1806252827bcc24d00f93d263418ceb2d5538f67a486191ef138265928aa910361a2470440ab8d060e041498a5f016202ac35b80911d1e341ca6a8e3d19d6125c33a518187020a4c80e8a5f0d6e02440588e8f1a0e31c416651018162107281dd4bb2a363aca06ec6030d0616941d78fb9093a4bcc9c282e10f4e0a4401980dd103e3a54a414e818d0e16a42bf89790dbe1b6c7404fb9816210544a84f238d1217c24a2d3f32d4a25121d7c49d0f72035437383ae9d030a4c775955f255e0e9a4fbc2930be21a5ca6d48ed891e25122e6c31519c6153466d4315862a17342a685531a09173618a8d170abe33d218ac6511e463ee4880903b062a19f42a68c271e0e1c9c67e8f230cfa3ee481d9101062a153461388ed1e0e1ca44fb8e81294e1c4c45a87ff2dde173498996ca862b01f43778d230ece0c543228d1f136208944c18b8d0b9e0e34a1a8d12862b19f418a9167827233d2880d03b00fa3c8c33e86ef17522fdc3b3910129da26c4112898316b2173c1c6943517d5440678389f70e4e1ca45f58bb31d0217349898b58a0773c8c33e86ef0e4a230c880903b22ce0ca41ca8822a2cf1534613503b8dde1c9444788d51052522481d8c30a2031bbc392888f11aa20a4a448ba92077563c35594ba9f733c8c5828b1506522ce403e867d0dde3ee45a5876720762c6c88094d1136208944c18afd0b9e0e34a1a8b3ea2033c1c4fb8727167e3a042e6931315f940ee37793629f731bbc39283951046230a791c07d2a15208e8dc880910453be641895c09d4f09645f94c0ba912302a704c8dd297534ce3928d3291db522468788ed17ed27de3778829105651d444749d1871a5a62410c0a1104227422e6ca5f295a40fc775901d059a00640f981ad2d02557c2e6849f26ed27c6344969c93632434a9c495b84d2492249bc7250ef10d26194896b069204bcb5148f98f4238fc24248ed82720c569f086c50da20c523acc67d179d1be62d3893681bb006406e46b78c1246822ecc729230110963938424834f550c75340dd81ba069a201c6490d6d0f96b5d89b0875f27dc4f843ad81b640ea1b5c60326850c4e049836a859b040c7dc407d8df201f418983ab07ca0eb418c83af059a33aa1f2c3130df20eb432888ed00fa252410783af19d50eb637c831307564ee418986f90ca223b403e838712921da434292dd05a63be41d684fb0ce2) (ReplayFast.packedGroup 6 0x3d0466b90e299b332f422b8cd8a763016c9d853cf8a7e3f4487352c982e25ac43c8886722764b229dac06d08b611a486f8e9700b6020299dc17114ea48a46478c0d20994ca60b884791d2e5ac43c88867248a44ec871963323c2189425290eb09c649726e5c4d11b964b4a993c1ef276e03bc66f8220a48b17a492290e6a5b3191457752c9a18a438a7d9d6b1094e0fac7d9878aa10f01b427885229ce32cc47a04b09961215d266cc0811d2d335e22b8302958b323c826486d88ae210e2a18303965a4a9a17bc543197905c6436830321ca05c42f990e702de475486f8e71090211dc87490e12482210441b9359276a3eecb04908a82e305c49ac8fba838b0bdc8654171860643940b791d521be01b40b98537202607ac90188430e6616b42d381c5209a05c487183d11ff105c60b88f4102de12ac66b8cd90afa2b1487392190e3d210e0b7812f02e6404c901806d03d6421c0b895cd03b105c6421817091e71e84a9f92d286070c0c0b7931b060605c60b892c91f7505c60b78e9702e223ca964c16f0a0d4ace95896009d771aa487543038606437c0b7806d0b9621b2479cdcf20250c0e0b7806d0606111422f80851d2d0c0e181886d9d2e05dc7dd87df2bed0c0e7a08303002e013c0268fbb11e659cc256804307ce21b441c8537082139c60b780d290db12b407b816f0f2e2194971850d036606d42f3886d209923ce0b7806d010a11e47d590e0860705bc18143e789c613848758ebb21cd0c0e036929a81e312b447940d3810a01b69f881071d2e035c1f380f121be0c0c06980db00da036473890cf020e3a5ca40810f21ca4a9c98f8789053e20cc86586ad21d619b494fd0f721c503c618180d301b601b406c8e71219e041c74b948101e24c7c14d82a3053e422c865805d2651273626e90e287cf05bcafb8177279d03c60838e9702de57dc0bb80f11f750c0e252806d021e439425490e3095a437c1fa80d301b60364738810705af4e744e540f181ae4b22036c10f21ca439c2f4810f21ca439ca40806d21c204047a08107021a3a5c867803701e2438c9e88303256503c60838e97021a433c1f3810f21ca1384a4080f105ae143443187952806230216bc10d219e041c74b808900ce043c87284e1290203c406b84a5095a19b486f90cb05ae4a7c3f592b926764b1499389cd254e0784809816f2b96413294fc3f50f534a7c9ce908a8d231f7c80943e7a1d60f9c08786ad21c9040e35690ea80db439c348806d21c61ea41f3406d821e4394270810310c621343ca806d07cf0434867406d821e439416d82dd05ae437487590cb28663d0403690df024e4b641f38e9680db41f4971857b0afa06cc036904ca8670c0407f8a9921d6043c872812721ee437a081d481021e4394078850d0952129c7a090df0206433c16e96aa8d231a449f8c1011e812226ae6904c8f53043c87286ad0d6643acb9b90e88d23043c87290e709c2520407880890d22404c03181e50f3e1ea443088890a1a129425490e323c215ec29f85c68d23022408790e521ce138407880db01b2034c08394331d2e433c03096b3270e1a4482693f121b95aae35990eb024e43a29f8c1231d2e00dc8679481021e439407892d92d764a9c3c5879527e21ab4b5556bb82de5732b59d481021e439407888610a1a1ab496c96ab895a43ac09390dea7a33a5c01b8061219e022408790e509c2520407880d909524acc286829b053e21844e590cb270e1a449e8904d06e24372a40c10f21ca036c222845b089e437c9f490e0a83b4c7ca01c29f0cda432a9f8c0a1013e0a7c0d9941d21954f3e9648fbaa75f1d9438594f528061d7a6c2cd850e854b7e37a87652c252c961c792df16493f7638383950d1654ca3bdc0b312a214cc24e86871552545433a86e70dd21b6c370828d2c321dec7ee8072922b068c14989148a6706842999618a6c71a141c482d3279e02b49b14a93849a0c74854412d84362a4c85792930259317e73280032ba91dee2d6877b18be166248aca1b12294b863798729275d1d861c687610b6249a2591c7310712029cb59499b933604bc97087fd0ffe4b044148b2327e1266e2d680b30712266c0ec46cf8de21b3a957c3851dd60a4c8fb80d525ea1adc3728379255e13f47c891e306253f861c28685052647dc06a92f5290213f460b91e3278d3a563438e951fc22b7aa8bc6851dd60a4c3749592855b19fca93824910061fdc15650438e4a545a7ccc921103d1af635e87230ed61c7c311865a8d7b3e643c386bc9f331dac90e871b0e1a50123c3c1071f311af63b585fb0b52105c76b8cad27c21af43b585fb0b52105c76b8cad27c2168c3448cbd1906085c82187030f0e16fc66254318c4e50c2b23c65f2c8d5a962ca9628996b48fc28a8cb4ad4715ec2ed5699a3561e1ab4bcd2b0b3159aeb358b989f4f3e9c7f3569583f63992ab2c76b0e3d543633f9564a46b1cb4a868f04884b14ac2df842491af16dc65e43458e0a0d1446b88b0860f0c1c1249234a6cb0ca412c93652a4d4bc612c9527060e4bc2b32c9eb1ded594e324830904b24bc4a9353f7a3425bb2868c6852d3a58e40714f19862248d2748d59527ed3a361888f189cdf3a44234844f1d19394e2278e5302e639ba78cc30916e53ab6083830a967b51ac03b4b37966e2cf274ccf1906823d025e2cbc51d32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e17b9012800b01fc872800521c2476c74b845700fe43948ed8e97008648e47a0800521c2016c0b892a70f121ecc0a8811b023a404c8268543191d01fe00290e1008605c4036844f02fa2194962807f21c606947a092a704034d1c74b41a5897a2ba20bec00521c205f422784df00b603142f388431d2e03ec28684a5083d05f622784df00860fd444b90e300fe21940be81871d2d05f606285e701f60694215850c80ff113c958901f0a861a42002c05b00da0fcc0028e9708e601fc0be9013279e080487293b5197908060028e9707e64742002c0052c9e4392002c0051e820fcc06281d10952438c04b84f9040243ac354915721d10806036812721d21acc86782f101de081c98441d182e211a4953879110ce03cc06285e70a1a138c26e90eb21c6025ca0e83e7219d0016021817100da2ba491c84bd094a439487184dd03a23a5c07d8469034a219443192c5109a001403b41d180b601b42398080834b010c91c90e500da2ba406285e701f611a40d241c9a1ca43a42799226837f010c06285e702e24a7cb58934d24b9010e0218604834b129425e89cd0a1905ee865919f219d010e9ac804321be06cc06281bf0402084c826869102e207740bd85f321ce54043da87c32cba15ec2be85df21c505ee74b80f300c20224872817b21d207240d284df09ba43848718471218907268728e9701e605c43c9878926b64a9c8718445218a56da0d2c1dd02e21ecc3e0879f253a065416a839906b20ed486e417b83ba00dc0b8846b141e4a9c25284a90f12438c3e0965d0af6509c75d4043808603cc441414f89e64b9a021c691029e150c29f90e121ce06fc27f8043036603146e1904d03ba04640bd84a5013e1e4c3e081970af64f040e88c5282f7413408c81dd09fe031410980430b5606cc0b88dc31b8237140bd809f0f2e1e4c95587c1253a065c0ca857b278208340e88287155a19ec9b0417b895a17cc872414f818a010c0d9817102f621143cc814f013e438425284ab21c647842bd81bf209a07743f0417b82e229d20a7d331248243940a5c5f321cd03160b8806d1b863364222814f02f6437c0a581a5036622e425284b91e82010c5078e97090211dc44d90e921c2404c1f48543018a027c3cb879325624aac752927b191e439c875904d039241dc3a78e66818b33640a78171088a06940d988b9094a052c25c8f4102f6437c0218a0f1d2e11dc870806d1136404c2a180c514ba211453ac1bf24522b12507d2a701e63bba45cc14f210e052a435c86b17b506960a5814f00da069425c8ae8834b0694441ce97108701b49a341a599b23d040a7814b09e2069466c844502e2053c0a584f100da148c252931f053622e20d2c4451e8205c4953878b0f2a01b48458523094a4c7c71d829b0542433c9a78e788297052c0d28f408c57046cb6f414b80da052c44d817b19b23a5c86f90e307d611140b880f3095643620d2c1cf00a647fc0a5d0e3029e3364222817100da404c0a584750902438474b8543034a0c0c80f8f41108a2ba491484a5191e4b34826857b03d218aa0a5c14b009a0164743414ba1d2007c809817b029e33640a5853f0a86439c87084f508ee210c5608d95276e337ca1e48439d2e0694871414ba026438c0a78cd9088a05c4421847721c2407c4229229191e41340df817119b211140a7847721c2407c4229229191e41340c3814a9087404c8718cd9088a05c474b81a50e021e243d98c8f27e11c0674b8171254e2a6474392fb1e8106960bd90df02e206cc0d28605839e3d020bdc14f19b211140b8847d08de3a5c87087012026150c0bd90e30606407c7a08845247248a40e38ac482f73a5c87090130a864f44843414f9106437c02d814f1106437c66c844502e2404c0bd8091012e007c7a090e321d211fc2388e97108643820bdd01321ca05ec873888321be336422281710c0a43842a18a0f08fe3a5c99d8a750af648a4647904d0b2a438c9668303094a39c2507c6052cb23362302ccd91106437c0bd90e703de016c036847109fe03bc9db844326f61c3c34f8cdf0c0a15b2380c05b029f046c0a746058e021812215c4a91e81057641f87b30856003c0ae4005800a124a0bdca0f2026046c44190df00b6053e0bd814e941f439427085e91106437c66c92151d2e519450752158a7e43942f48171264d283e29f844502e2485450790e1290311c487454658a7e07940b887b310fe54042e3904d0af63032507c5e9141d485607d81e500023a94a324a0f90de19442bb4883a1ca283c87384e10bd205c40369215202614fca4081e5209a06fc60681e90af608742e3818711063a5c96296b0a903283c87390e5242a404c29f85e902e25404914878f2d623a5c993c18715a94856036817b03d6226c10e92151d2d283e9ac806d19b210148728e97090a485427f947b26f6283c902932722a94a7e03684a5095a2ba47a0521582e206cc0e79214a1ef20cc87b522da1c2431494f5215a42a3d0266cc8cf19b2437c036937b245a500c872966328f7176c2bd81711d2e5ac43c4883320fa438ca19c4fb276d48b691690e6a763598c74b522d99b2437c91687df1d2e404c231853f19793366036805b27624384a1990e70a7a3362a19c8cf15924ec4870940321ca113c65e854302f6404aa01d37b09ea4eda9f8d47b20994f460b884c70966) (ReplayFast.packedGroup 6 0x150c26f80051f7605c40368dc30bce0094873859511ca17d447b85ef280e0b54017800b2c52078c9e1836921b900962a1811509be0794752963b004a2184437850d0aee19144ec41df83d228a4909920302465a0483840d38302034a0e8ce9701e600220e2c4b9218a11d423b90e91d2e03e486783251cb504861fd9155012e13fc036869f00b6178a004d0e3012e00147dd8e97007201840b8806d0012439423485e909c201dc3c4878f107e1ecc425887124ea404c0e2812121be14dc920857321c24b24b19848d0c1a18940f590eb01de0b54b1585c300b6285c3cf41c590fe20fc27085e921c605c427c84fd21c243ac29e86a92c02185c3458ea30aee1a3438985c507de4e1c92a4121801243942f48e9708d213840b880051f7600e403b879110ce14342528a430af6105c078ce9721ca11a40028fbb02e200e403b87890f6649d480981eb10fe20fc2f484e101e24384245853d0c863a8c21885c70b8a0fc40f3861a81e30474a4040099d2e01b427880090a4613c40028fbb007205c40368dc3094a12e425a84b3096e3d0486f846300ee283c3c481b3036a20743d9904d24ea42bca0b901305aa0f041ed89e90c66433c86e8359283a079c1d1874721d500260028fbb1d2e00e40b88009094a12cc86f84630a6e01dc04ec78b106e1042004ce9700da03c40048e7515323a1c237832521c23d0404e8121209903c62f380051f7600e40b890df08c614dc03b87890f1e20fc43892410af243841fd973d0ca243a204fcb2d00ed010e0028fbb013e045480981170085027e0028fbb007e05c487280f1038a072404f8e9721e20a6c50784a504a60a6c04c806d13964ffc150409f81e201b4b7b809f094a03c40e283f5292d027e87290e109be03c40e281c901ee00147dd803f02e201b404f87970f3a4ac43d78867027e14342f4854921ce10c44728cbd08fe43a435995ef05e2433a0e4c44f02b643820e2c0f121ca03dc0028fbb007e05c403690e30952027c3cb87af027e071474b81c9088a5b5a0e4c0f102e200147dd803f21ca438c25481c51d2e03dc04f879d10ce1374036850d0a92277cb7b90e0838b11a450740f1a1ca437c9718793106603c42228447245903c687290df02e200147dd800fa5c61e5c3d780f70a6e4a5c00780f0837f025c0028fbb007e05c49538a0f094a4784b52857b02f641320d2c089000a3eec0b8806d022a079495482d5215d05ee0028fbb036a045c3c4878b0f821e540cb80051f7606d403681e103be439c86e84fb12ae38d40bd414b8af6177a012c1150a8e0094728409d89d613c42f38097000a3eec0b8806d013200fc0f490af05aa14f40a580c103ce079486e901305ea38d409190cb219e0a7c0d2809d036606ac1ac87e91d2e115c59e87890fce20fc9089314834b432c3cb879325621f9c92090df07ea12cc3d4414b811213c404b814b01e603d474b90cf001a38d487590dd0e8e172486f817d87ea12cca4b414b8a7a13ac03387a30f4a4ac42bd92410bbe437a090c0051f76179c0da811f800a3eec08b84eb02e214f4440857b0bbe437c062d2412ac64a5a02dc06d00b65bdc02d802187e6031491784ff21ce54ac87584db01d64314871928721ca3a5c07d80051f7600e42f3817100da370c2348077197a1aa43c8853f21d2219c80986290c3e143401084a50952083471f8f40818b439474b80fb000a3eec01c8171088a11c403b90e90f121ecc062811d803e01b435986a9219e188487540c5800a3eec0f790e724ea07ac809407fad624d3489d405b800a3eec02d90df0a6e05c403f818f159501fe03f820d018a016c80990df21ca116c0028fbb0a6e431465790e30a7e129c8738cab0bde372a062c07f042e437c87280051f7614dc6e08dc508f243a43918651191a1abc8eb407fa1be439422d80051f7614dc0b88ab508f243a439180638ca22b3a02dc1eb26fe014e0f590df21ca179c0b8806d1b863a5cb5892c90f221234433913b21c6025c27c9633252618a4312861f21d600843568217219e0bacb4e831c800b00143484043a3f64132002c05b21c2010c06281711b86014c017811f02420474826806310860014872807f0e021e243d99501029501fe2798475244d00164218e9700a6016c870800521be370c0df84e3074243aa031c121023e00bc02d90e1000a437c6e1844508b611840e44053800a437c0368053088a118c9d84053800a437c02180c500a6439c2f990e5253e4d6474b81d12dce3d02029c053209a05c4036950124521e3c100804302e24a9cb6f8f4080a7018c00290df008601fc873853f03ca05340c38e9700a6439427081be80a7010c12a8c0d029a061c74b83590af6016c870806d09e642bc0a882d5018a179c0b8805300b23d048458089254e03cc3c487a50fce13bc96581c521d501fe02181f511ee3094871857b029a001486f80c50bce17cc0c390e52b1a3a5a02dc04300b63d0403f862b202501fe0be806d018a001486f84490846150c65e8515268e121202dc17d000a437c22480c500fe439428a87df00b505f6036804315d23d0403f90e5084603143ef901302fa17cca68417d8086001486f8449018a179c0b8854327d621149148871191e15dc82685cd023a516203fc00521be112402180c50bce01b426f929f01ee06fc2868e9710ca226c95893312025)) (q (ReplayFast.packedGroup 6 0x1394033817100da57143de92ab1092407c22a90e9067a433c2908a2d09ee43aa062c00921c605c443640c1a0260004872800921c6438427280051f7605c46e19239038241340ee80c1219e476c74b803901f2115c2a1807702ba1e22060d23900ae378495b4001894a00147dd81150012438c87083ed00ce023c0b8806d0952129c7a090df00ae3b94a1b892b036641340ee80c101fa433c15882bd2196422c2a1800104564f7a060c1dd000a3eec08a90e10012438c06087b525561f0cb1a819705aa15f487381ef1c4a140c87582dd05c6433c15890ca818307740028fbb21c205c42a195c48177132441290ec817313cc9b6409d822e413202dc99f1e81014e426907d0af600542ed401f803e01b435986a9219e4ab48754025a63a176a005ce510a8e1ef442493ea8013002c7a080090096027401290df097a11cc866402580b606cc0048025209a014c87380051f76045c0058f4102e24a5c05c87aa80b702740058f410012012c02990e7000a3eec0b8806d016e12e425e90e521be116c2f48537017615cc29f805b2406404a05dc0051f7621bc05cc7b324ea030204ec00b1e820024025805321ce00147dd806d21c214f404e80b7094a12e425e90e521be4b1cb5f89c4813b014c87390e10a7a534400480051f760094826811700163d040b881b3018a437c25e817d21ca07242f48cbd110211fc2bd90e9284e57bc31d8ad9041a3462004c05321ce0094826800b1e82123c0368e970012033407c90e5219e13c425c81c5064a438422b809d03665b0408f409d8a7a00147dd81712472173486f853716124902029c0051f76002c7a0817100da370c05c84a5097212f425f84c121ca437c04e80b301763a5cb58878b106e271487088e503de39b40c790c5091a2f840908053265218a486a923728f502ee05c800b1e8212f486f84b921ca12940028fbb017643844e28835107e4cc4060c7b7202502ee05c800b1e82027405880b3097a12e41fd90e503de02ec23c88c7087a040c86740bb800a3eec86f853700da43a41d286511a190276002800b1e8202e425e90df00da3eec012904d022e129425c90e5013a02d40d98171252e011c22d85370f6220f4208409d800a3eec29b804708b605c40258e97013a5ac205cc4fb000a3eec012904d022e002c7a0817100da048c86f8129017602e4af481b3003a3a5c94b8cf909461eac060857b221504a60028fbb0246437c0238025209a045c045800b1e8205c4036829b0252012c02a8e972116018423188e505aa0a34865822b050a1fac96287772d6201dc1f490e5038a4382094c12321be00147dd8025209a045c0058f4102e201b405b81b3252e1eac0eb8685071206ccb2084fb209a025c0368dc3220a23940f785f5051a432ca0090dd18c61d4c86093ba8247002c7a0805707ea107a05fc5f30a4500960058f41012e01b405f90e709f616540fa80ef004a06cc47b81af005a006409480b7016a3bac260828b07020bbc9674025804a43940058f41017e439c27d8595148e437c22d80051f7614dc02381f500da025c07781710246404c08a92970f561ec43f3883f107a4cc487091e1094a1024008814b0382501a0a5c2d506b20a5414490ca824702fc8738123113902fe0058f41038202fc0058f41091e009487280cd009617a42d880051f761e8425e84bf21be14dc59790710bf61dac0ef8b1d166a404c18886510402433c87488c721c102fe0058f41091e009487280cd0bd213840028fbb03661e8425284bd21be011c29b845b017e14344328839082102fe01290e500163d040d9848f019a1e8425e90df08b600147dd8047094a4b4c2f484e1032205c405f80bd01fa433c0ef82b125f6404c865908b0a7e08ac4fa852d0371033674b80fb001100960058f41091e01b46e184b9004a439c066858f029606cc3d094611d2e002407c90cf0d0a0f6c16091df282d052e0f480cd0b1e00146e1806d00163d0401290e7097213c42478fbb02961e8405b94612472539c74b80090032437c2e680f9035614dc59a90cf07021a14a6094288297002c096c1c11e8103360058f41038226fa012c4b9012e16540fa96a5137e00bc00e8609039646ec05c86851f3a477467592d68017025c0028fbb02e2009474b80f3019a438422b92a7001641340da8cf902f6010c0a590de8017009424781d121ce16541a1848f004a074487385951d2e0334870845709f603cc8728043036628a4905800b20250336247802503a2439c0f7806d11ca13ec74b8097000a0fec066904d0b2a097402181b3236e06b40d78a29003204a414a818f23e604b2066c3fb000a3eec0da815b037d009601283fb23a2009401f84f9013200147dd90e5008606cc0da904d03be404c86280cd21ce26bc2ca954b2415033607b84e10a7e069201fc06d2ded0096870803f21be05f4872844f004900fe870803f01a6404c0028fbb089208040128063a3ea439a01fd0e1000a3eec0b88445004a14140be848121be43a429b803f2026060403190e72482210494a8ee71111018e0c090192412018a01fd0e107d200147dd81711b8237142a18201007e297406695c50f6a20dc206403f8a6e00fc4208845106e21c42048573095e49a2100d27524564902012d0e1000a3eec0b890e5008603dc0d981b5209a077c809800b05ce439c2f480248017) (q (ReplayFast.packedGroup 6 0x1f7c7e64063888a11fc54a847900c501b654382491521018e84d912d226644bc024840b04520fa47ac884127ce57a202dce8d00a60c741a7913680af16a42d585cc80a71944022c31d16ee0934b35834f2135010e32f803f9abe00866db801f84ea37f2005ccf515ae158468b4009adb60cd4ab740058a0213dc24140018002007c8734001807e437c000802108de439400490e3000a12a47a08057094a24ac826800b1d2e03ec2be80f0803f00fc86f8001004211bc872847121d207bc08e400582e2002c74b8021088a00147dd8039000200fc86f846f21ca03ec03b879110ce002487184dd08e243a428685e921ce07bc00f403f804211140028fbb00163a5c01c80010012438c0b88dc30a6e3ecc87284f308ea43a413c908b007e1e2c95387011e822a640ea92b7064a49fc990403f800a3eec29b817100163a5c00490e307d600040108039088a3ecc872847521d209e4845806d106e4a5420484a509563d04a7381b30382027494b402180864394010803f00c5008601090df0016118c74b403f80864394000803f245e00740028fbb00163a5c0b8806d1b8601147c792a701f23d0486780bb256e4fe4a844045997a002487184e7008a000401f922f005e008486f83eb02e21e24419849119aa15ec2df904d002a07a40d68cb9041a2afa022c04321ca000403680b880870024871802121be002c74b817108be5ac403f87890f16179c4198053002a41f466090e6807f008486f800b1d2e000400490e302e213cc27f90e521ce117cb58807f197a1e242d990068043002c74b800102e20fccb27922f2a56439407684db09fe43ac873802108d217a405f8ab90d5a082c98390ce8017000401f800b21ca000400490e3000a3eec0b890df008e0fac22d84a70a6e102452b883b0af621c4021847921d219442bc85e72489010e0028fbb21be0024871800b21ca129c29b845b290632aa005d1db000211dc279800b202607ac0c093008017437c000847700b6002487183eb095600147dd8537008e103c0028fbb106a1ecc93a8062800300147dd81710002002c02180450302475486f8537158d01168708e9708ae00147dd8039008601140d9800b0012438c87083ed00ce023c0b88dc30606407c6948f4110924a540e08791209a3e3c08b80f90eea04f48678247256e422c02a8de08087010c000844501a656da021c0450366010c7a090e50002030407d809e81830024871800b21c2407c4248791008a06cc0218f41000200147dd81711f1e027e3db8e96808b002c00090e10012438c0028fbb02e2011487280c124063a5cadb803901f6027a060c04521ca002c00081eb21c20024871806d1b86179c0608181018a3d0407b84a923ca111406940c58f4223cc265966081830114872800921c643842728e972b6e02fa022c00b0002438400490e3000a3eec0b880450bce373c0c08e9719ae115c7a0901f2472211486f88712665011600580010012438c87083ed000a3eec0b8806d24063a5c01c8cd708ae3d0480f8d292472211441b90df10e2271429b84a50aea539c18a400b800207ac87080450a7a439c060800b21ca0d0c2fc937b166e07ac00480051f7601b44d1816d23f600648268e55036a02dc7a0400ba1c2000402280c124063a5c22b80051f7600e403681eb043a088429d85410012438c1f684e500ce023c0b88dc11b8a002c07d80bf21be01dc2a985490f121e2c41f8795252a59340b691fb0032044c826877302864bdc300832d1e821b5c4568ee52ac254243fe880b160e0d2461440c1a1c214f48738045000207ac00490e309ca179c2f990e5089e02fc9bf8e96817f002487180051f7605c401c80fb00fe01dc86f879110ce143425284a91dca3d02022c04500024384002853d21ce02fc00c9683266d02fe870853d21ce00040f580bf018208340b540c1800207ac4d181b3119e4deca0185db008604b4a6a40bf800207ac05f820b02d502fe02290e10a7a439c05f81b3000207ac004806d0446268c0b691fb022603042d3859e818314f4873853b0a823a5c22b80051f7600e400490e307da019c04781711b8237142ed834326f6439443580fb00ee1e243c5883f0ee64a54b268601065a04fc36b88ad0a9215343fe880b0692310205fc1b3000207ac6e1820d0be617d40b38043090a00bc7a08e0d099a107a022c5bd0003438480985430002002487190e107da1394060800921c643848098001018a407c22283ed09ca02fc0028fbb022a019c047817100da370cae28e51191e5ad40ed90e7209a43749c8908b008a124c4278777044e08ac86591e912ae39fc1b891bf07a60f2c1ea85d7035e01cc15c8e0c818b002487183ed09ca279a05fd01321c2002487180051f7605c474b8039017e0314066901e818b00147dd80012026045400490e321c20fb42728171088a56dc8fa90e71ca203064a987b4817f404c2a190e08017002487181712d6243dc3c44001800a3eec80981150012438c87084e502e201b4252800121ca030486f84ab1e820314481800b21ce13d405f40cd908a2124914879114b65712062c0051f76045400490e309ca05c402587a1125606cc82681dd0892150c94b815d0f550306809800121ca1294870806d01823d040628e9708fa040c87381e50199040e2f9851e819b031474b854308fa00147dd800921c6) (ReplayFast.packedGroup 6 0x10de2188ba9184e04e409b821714e110c6109820b086230846828555153510c6109820b175204dc63b8a9c885715245f744119c6a4242207c249171910363228b9302b2347a205d6a11a19102696c8aec87f70fec204937b07b20d32204c3fb2cce1964204873b0e7e0e24927804487f70fec629440986a626647f143fb87f6599c32c83531c0d0fee37a8c5287eb0c4455843f1a4c643fa1eac3111641058eb4f84bb0ae221bc41f901f02c501be18284d307aa05cc0374305860a130c72243ef9f46390c1378fa487cf58cc274848487ab134c87f43cb84ea42b21d1c2f12b2d0d8ea2f8ec4868b09a474542f38652499c1ca904704d20d12155c5b70e4a0aac33e850924d21d142f383630bb615ec15584a526461424179868f0d164edc27d84ff1c4238541f68495109e4ac42a8842c86c70aac252850905e61a3c34585e70b6e389c28e84450bd6546444584f309e221d470c8e232c2e0fb4a15964c85e716dc97e88db111a17aa155c2ab07964e82155d66507aa0e9432a870d07461a0c490860303660d64179849d01ba50843d38d6b0efa1a24140863d08de4bf438d8fad11aa1db404c87f518062dcc74682aa85e70f541d286550e1a0e8c17b86030b6e1d1439285e70bb60f9c0c9961724f221f492b86891036435c99e8cc705020bcc1b186c311861c6c35286a70d461db48ad8d7f23590f9e32a870d0e361db464c43d58bce233c1d183cb0aa634f40d985b70e060f541f388d52682311a1f3c55310ea585c69743d58d062484a1080dd0d12523cb4c43cb8746154c306905111aa21d4b0b85550a92343467e81b30e8a179c6258acb0dce1b847e49619221e4dcca0b43a58aa207521d1c54919b50e862aa8bee8733142433e86f10ec247321c5c3890e7a544a1bec19f0d6e584c31786831a0e1d44339437586524dac4b543698e1a4e221a8c38922090d2637f892884a71c943bc880d04a6410a19cc731292902ee1c480ba866b54ec65a432d80ca244a192d4692bf90c569f19670815302a44ca430383e6428217bc69506f90b8eaf6967881cf192407342d78e4e452a150c67f1fe10a7e30484368513180c3304287827214a40c9938312ea3c4a142c6ef24690976379901b049252a2125c331259d075660c8b1919a207546418bc9065223fc65982890496318412e8b2928465b547899649195a064ca3a8cc484bb0a14669825d11ae3322125c28919660a145e4832911fe092cb6a8b29050e33241068abb160232f2144ccb3050a07546418bc90652334c47f839d18c2092cb6a8b29050e084c664428791ae334a125c1d519060dfc1428b1919a25924656824b28ea4fbc664428597920ca4669870511fe0a145948cb32c2a5b543fe964923724d0445887492dba3182142c9ef199209760ea8213190507560ea8cc91832334c46b95aa83ab2c646688cd318320e540ea88ff1e2242245bd838124d6092e33d80b91959075663081d5199232f4b328cd283ab318450f8c1903aa092c66983932c461c348228cce83ab334c65682851652097466786031c1233140c981d519790a16656964919a658f466483112b562c949f7425d99a60e4c82242538652256ca4e424b99a60e4c1258b7b29322f22125c65f2c7a2ca447f8bc906565b5465942478c864fb2117d2af1fc108960c996d1213107ae349969b121a0a349d741dfa51652ea07bc34f01ed076e393872d10364d7cae990990b8208bc74141d78de619fc46441d5873a56020e8c1391a09072634586452a61030e2e78767044a030a0e2ce3d1f1906fe6af8e1d089a3842061c7830b9e1d9c0e2945b0ec61b8cb1781e919d607142e7945b0dc6168c2cc9633299a06fc06180d9042a0844087810706a2263c25086570cb2099416b8486838b1e0c2e787670b46071480485fa838b030c48586e30dc258bc8f4833f0b9e030ca7a8044837f030c3c181bf26ae38d20dfc10d0b9e1d9c2d1945b0ec61b8c178859909fa1e0c2e790af0c6e4d44b1740c38f06173c3b380c3040e3b4c10c80ef0d361d8a061c0eb0b9e23a42d18213093e030a0d7cceb18b906961c29104832f0c4450c417d8b5240f20bdd5cf273d05c612c86b50d9a228c35f889282cf00a400b894904950576585833a82b75764859414ba27242dc13a8eca82870a541c5413d9fd63af209ac26b131504b65cd824917ed04a63a186df06e9048e1458e948243207c2f8411f8de21bcc5d2411d826a04cc5d24103a77631c48fb40f784b20002078cfb71f8a09ac72c40d3a97203340628a8f0e2219eca85948b191216a42bf8515040a085406994fb0ece53144d88ceb0bf60ca407890d70ba638948aa828d0cea12f4a6b40f18a2a16a433d88c5241e125c24e80ef051a4df436d86e11ff657541c693b9274a570a069c3950d624be2066ca8f042e3222062c67f01831944388804516b22e145478b670dfe4fb476d81390416425a05fd4ed17e902ee05682ce817316a4a60409f9d9609bc89c409dac163b2a041c0832bbd01fe33f947280c7169c48a405b82b24d92029c471250d01160228053063a3a3402d86590cbe1834031834f1d1a093418e909b2bc20f1c414882b0ffe22dc38986cb0dfa01fc097833917c501fe126909b1f9a01fc70d855f250101fe1069097250204e45f14063849a0d5c84d806d00c63aac0ba81772042)))) (q (q (ReplayFast.packedGroup 6 0x1c344b984cb082a0f7490d4009870a07441a5931b2486125a002cc7f28ea1a1c1c28a3907e207441a5876d00124c6c9cd808305a20b4c1e681090b960d6c002831508f2266400585db14463e8218ac71b0dc21c3433884b52819001633683150e361c34002435b9b3a1efc336831480130e14343947514720fc40e8834b0dea002491d91d281e358e4a3782ca8013002c0e8834b0eda1bd4078870b253254d4a6693dd29ea0f34ab58699001212ea078c1d106961db44cc835b0e36288c0788ac91dda1954a8a826286b71c34385838506b651bc51180f0889b2b4c218c54f0899106627f91550caa47c21f8c1d1069628e40a643ef81b24ce21ecc555154508765739653150904ce392957480eb0c245a9400b80161db4386871b03a20d2c56b8655197a159467a400b9a3e07441a5807518620964266813328d2002c10e8177099108760e8834b15ad002e68f81d10696002c03a8c3104b21334099946d02d251a44668e471f2605d456b4133849a013c921921b18fd01d60e8800b069605345f181d10016133403a834b15ae0f641ee8b3919c604cc003809b171a0b4c39e8c7e80eb07441a5843128da05a412694750d0e0e1414d8075001623348d084cd09ba129422283dd271a0b3c1198251082a4d0c28b9233199a08744cc920b215e40dc00383ef07e210644428e58886313a45f184311a3d13a60e884cd070a1a1c1ee82d289bb099c131946904ca51bc192801b005a036456b8169253629ec5c644cd80161334133826328d20994a37801b01b202dc90680b4899b07441a5931b00161334466824d28da468497d805504a208d411b964503a20d2c0b486f528ea14d456b8e3709a71c5c37644cd83a20d2c98d84cd001607441a5814d15ae01be1ee806e899b07441a58dce89830194b284419800e0a6c2528b07243600d41f88e471c96390412c80f510410fc698f83f102ea106225cc4b91c95054e1f8815304de12e672e86ad1cad0d6e182826704c60994192878d00365022172c26721464764a6e429d84ce428c8ec9304823b2a2c08e8b0f026e2bfa0d5cb4d169e0e745ad41539f7e391c7e18fc11f8a05d42f48f932b1a57342be8fa280eb07441a58ad7197a12e4326800b03a20d2c03a82e509820964ab9812f03a20d2c37a83cf0992099c851826328d20994a37843d29ba00b401880d901d203b40d581691cee39ac1ec8ccd0e2e49f4b258153025e32f40b98af521fe394c72f8e61053a39cc1ad882516d513260b98dcf1cc513065d3813316210b9665e84b9001607441a584c105ca053403a856b185e09647238ccd04c90b9665e95f1010a257caa480d904ca132412c82e489933f0c22d8fbe898307441a584c9097207442608ba704b232f403a83cf099a391c727956b04ce428c5f494dd29dd13360e8800b06960532260c1d106961304264c2190109130665e80750972002c0e8834b029a1594610870704b20f3c1ba8e472ad6099c8518cb729ba0e7463444b983a20d2c56c8cbd0aca33da005c00b0eda12e4260836917c9130625c800b0982133432a81d106962b64b1e84c8899b002c3b6871b0e1a347a264ccf70ac23462260c00b0eda130438d8d9d0e1a34946198b8f09871c9403f44c18972002c32a8d1e881f103c5f144b9842605e647d81d0801718340058cbd02f2196c0e8834b0eda1bd48e584b90426147225cc4952be254e48d14495914e4a1c76e4179801632f40e8834b092a05e403a864d098212e409b96531841130665e8565170112e6124833b10061f94ac2400b892a002c218cb8d2ca630c21f3c72527e505e654e96531501002e0e8800b07ba05e2002c005156d05e61a58387041e1a1425740e7aa8e05e2005cc3100161d14306876d0dea1b4c073838d073a28dc2fe8c6f140e58f421895170f72434c198833307a20f9a073c68b0eda1bd4369839d18de281c671821301cd002e1c381d106961bd43428d2314a2002a073c0e71a2d12de8d0939d12e512be98d93db05a5125e169804f243512560e8834b1522084c5f784378ac22f4a0e8c1d1086e2ea2215d46d26050b962b58c2e83a34dec21b81d1186a0b94621854918550b96615854f042e2a920e8c42b0d161c9421b86f30eda47e432181d1070a125a0e8c4370eda10ac618868b0de607448fc86430e3e125419d88030f0254341728b66892b1db421b8c310de61c7cb3482e585ca10ac345876d23f2190c38f86f709290b9633e8c1d05ca309c2a48c3e892f50d45b344958e4a487c447891c886f10dc2154493abea118c22b90f4887b10fc2208031244110c6aaf8f9d27523baa215c42b11fa4e8a215c8fd0eda1c7c215867d0cfe10c467688fd0eda1c7c1728b8f042e153c544443199ba0b945c3442b91fa4dec2158d251a22153c10b8af288571c9421581d111fa553c622442b885623f45ec442b91fa2f9421582170a9e2a420e8c43d03a210c4109820b08df0e845484431886223f40e88bd9087a29dc2a4821717dd0746237843111fa082c249821703a22d0a249c43d0a9223f42188d0a88df10c447e8a77042610f42378acd0a922b9a237c137089b1554682443d886223f467b88fd08622f9409c81371676082c56c4431886210de3b691f911fa09640008eed04ce4764131946f003600b446f956888632ea42188c2702722c4421b85491625) (q (ReplayFast.packedGroup 6 0xac605e81c1014e02b41c480870195076e1ec907a819740fc149833306f20ecc0d740c990b622aa063c8e1130902f6059829b017a031c06480cb0116023c04682b105720acc28989e11406291463a867d2132076c40c86c11ef9144e045808f0112023428d8855201e147c4ea42b994c2144c50442b38382029c0568389010e40fc34282930dd20ccc9bb83788563070405985a70a4614ec059808b011a018c29682b90aa2416483982b305620bd4af393628aa3022c0468509141226f484c881b11ba3bdc4ff42b981660ae4284854194120e4c4de42b987121bd4045808f011a41e482c82b9056219b47d7906121061aac8358719210114ee88e8c812ba114b6045808d13aa26e433e8f3d12d9148e0e080ad0166280c33e806314c21c944f0808b011a31d484c881b11ba148c37c85b12682269a291c08b011a0a446cd872c8a3f26f450092592131146e045808d2582146c4ee8a4f2132272228dd2c124ae022c047808d2072161c81689d28a2f0a243dc45138116023c0448a4f1482403c43c92d08a1f029c05680b300c6066c0cf8293203a04840a9828927a511be2588742838758f40e142119e8e3e2c30c8f768387125c258846f2a76070c10844ef94ce022c044808d1e4e3cc46b5866d1e4a3ce430c86131e5e11d479b41c38a26021c2d595b50ed61bd40458089011a17cc70681c31b46294c79a8f271e620bd4175866d1e5a3ca479c84b98e8e259418689ec842356d41c18a670b561dac37a808b011202342fd95a1042238340e18f271e62000c6b58f391e4a1864b198f2e88df25fc25c846e89d7022404682a08973083425c44e992861c1451f44d39372261caa989d289730e0c26984b9026e0fec2b289ba89730e0c25c44dd854219fc8e044d38112023447a88e711e2133647084cb902e13263fb82a08973022c046894f1dd2270225ac2a12b0e4c4a24bc00514d111be25895b4889b471c75444319d52496c7f34419997e1b7c77543fb902a23821f8c08b011e3aa48d98a0c838b299c044808d038a0fec79f8f430cda18447a541c594ce0fc4044808d1eaa19b40e243fb8112184c30a8f7b0cda3d3a1f8c08f01124a947a243d990ba51121d0c94d25be251a1adc4b11f5d0d2e6c08d790d5a361a18ac095012e037c0708e3885cb054c128423d822214743438bf0843b452416541d19cde3a84134826b2b1e5a7a0d5d33505a5054e01886850c16054a0d2c68504a208dc0a9c29102a505e60198e8f2d21056604b924882a719cc9728676826b04d404e40e780ba013c24240b59af61d0a041d611043d002e118955a800b0014005843103a20d2c002800b010634142a78ae480df3c7c2a18f7680b7121465d400988323f42002c1d10696002c002800903aa1564005400983aa152c5654005800a002c0e8834b2a76016c39e87410b5605340a9931b273600240378d9d2ad611e454a93e3016a2664073815900da2b0c24b82d11de60f3433687be82b3550c2a78c2681cf2bb42a78d0a816b053405a406f80b61cf4004800b03a20d2c0a9939b263616ac0a6874101ce11e41ee82d300dd039e103876d0e361b8402d873d03a20d2c0a985a3000a039c289851b2536005c00e8b271a2a560a073c76d0e361b8402d873d03a20d2c0a985a30e8200141e782192402039c2e594e3003a34ec3f9400982a6016c39e80090499054e0a9805b0b4616aca9d81d106961bd410c85f702b2098c8518075047a556426994e282b307441a583dd029a06aa0a9c1d100b60d2c2d585a32a7600143b6815907ba17dc25b9469029a111437a87171de24684126946d28924e74019829b02d2346c02a84852db626640038ef302a64c7c25c41598bda46849ce8419090901be0bc80b480b7086410981d10696002c6e7953b000a01bc02d8159034a0874a348263003602dc192806d016906960e8815900de016c109938d03a21db41a5800b1b9e1bd405a81a500d908760e8800b0696373c1ee8159097631fc126415983a20d2c037821307ba54ec03a8159003a468490081ab93320c120acd53b0eda0562037c21303a20f743b6834b0016373ca9d9359112e38c446682630976325420c973d20e1016e0e8876d0696373ca9d805b00ea01bc0acc419278a144c838406f83a200748d0920100dd01d613280ed2795016e63f821303a20f741a5800b1b9e54ec0028859049a01d40bc899314de047453b870900b501d61268075016b26644c94075acd205644cc80071f2e153c1518b54800b07441a58315000a4c6c846954b2ae500161f881d106960014548800b062a373c1e78e6b04320f7410e824d00de58e410980752a760fec17282630356006c05a8a7a80eb0d6c03a8559174101d60ac855900ea402a1adc55921862d4a18ac00b03a20d2c002846e843b07441a580051522002c1d08687070a02e2002c00503a216a437a86831fad05e6036854f250100163b6817906d200140e8834b001610c410e83d91541087610e80838a922b2a002c1790d0e31fc002800928ea0e1451c81d106961bd404187170caa3bc48d0944904a24b5402a851706b61214287831523a63e4218ac0830caa0014a3a86f503a21c5c778946d25aa094402a835b069605a41f88a3906290d6e23a93fa862b002c2ed81d1069611344cc8fa081071a1c63f8005001207443b6871b2342) (ReplayFast.packedGroup 6 0x17a40448f5d09723dc20e5c1c1017906660cc80bc833b036455494c683330224034806f025619b40e08d711ada0664282819d0b6e255435c89da833b27b435c8964833319b404485e91f0d02f605e866d017a01a404580890cce19bc0cc8f35210a447483f89fd0d5a418a0ccc0bd00d206640ce82eb29d506760ce911d0116022479c8f370d563ca20cec06909e24474a57865509dd066605e866f0cce01a40458089033a3ccc0e589fd20c204040e781991f5241d429b8efd061a275a0e5c06f00d204aa0cec0bd0cde01a4037812b0a12072c0ce89ed13aa16d455489dc839725344b28aa90b6a25620cec089011a12d205ec06f00d2022c044808d03e2416c88e90590bd202f2095c08b0112023405ec9e114c231d44ae84cb213101be043806f2a9a02f4a6694f5277e18da05ec0bd00de01a43b286f5025606743df81f10cc638320d0cee912d906760378069017a04ac3ad808d011641740ce84b10ce50676045808d0c06182c533963320aa1864925904a8257553438586f50cda1efc0fd85912ca902f603782e7299a51fc0f983b480df1d9403486f500de02f409580690116023c046905705ea06742588a58833b023c045808d20ae01a4095924d046641241208d6b209e01bc33289fd033904ae034806f0116023c04687bf0256415c6b5957b0cca19ac827823313fa41240cec26920bd04ae034806f0eca1bd405ec1cb039a11ba037c70b0dea023c044808d1ea23cc403794cd0f7e164c332866b0da901be3b2870b0112023c0468f511e621bd49269655047e2a5c7bf968907fe423c7ba831d1e3a151c4d58f5a80d31bd40478089011a02f40ce8069047a01bc7a88f3103425334a7a95c9060604aca9b41a1834202f40378f310112023c0468f5100d209847b78c5b1dc50986047806f011202f41308f83033a01a411e82551efd098605e8089011e01bc0348f3127923dbc0ce81b11e3a08f47bf853f057106860ce8069017a01bc11e8a350112023c0768f3103623c747bf94c91ede068428083391ee9068604780891efe09547c1406f847a01a40ce80bd0dea022403780ed01d6553427e84f9077609840d081b125fe471433786ed0e1a0a245338267051e0842037c23d00d2067405e86f500de07c413082f10e16511ca66830313650bc61c481f105e2022404693c91e9a0d6c983894086b7023404481f103623c547a991e11e9e0ce62a382b885e30bc49d64261847a01a4a7a83b7011202f40468f57047a53d47a98069033a09547a6406f847a01a40ce80bd011219b4a7a806f0e1a0edc533963304ce068410881b104c101be11e8069033a19b4a7a86f500de40940d092ff238a4d220d0c23d29ea01a40ce80bd0116022479a8f3904aa3cb2037c23d00d219b4a7a80bd0712022c044806f0b5a57940f48f351e7207647968747025e0682130c28f051101be11e94f500d2067405e808923c2128c01782610362572414482b900de0a3e15c808904aa3dec2a38f20851302247b98f6d1e36151c5188a410b6a28aa130c23d29ea01a40ce80bd0116022479a8f3904aa0edc79642558e8e0ae453085b3149d08f60ce80bd01160224046823d03ea07ec7988f270cda1efc2ed423d833a01a405e957924321bd479891bb25fe164c01686ed0bba022404780ed0a0613fc301825514cd01a605e806901160224046819b224901a605e808b01120234892826125be01a41b89591128101a6147826100d20a544a080af85e247da034c19f017a09841c486f52c261a0c0348adf015e0ce2034c087033e3a5403485ad096608f4a8740698d06021c034890e84c3067405e86f504c20d6c385954d13660a4c144836f03e10d6e05e835b03da5644a87435b817a0674130828994be47dc33493f684c302f4044808f011a0a4c7a842558f8e09847a2419d80c606720d0c9d307f626120cec1a1017a09540ce86870712021c0478089011a12743bd890f194e3d4212ac49d1e6106861c486f50342069e3b2835a834302f40458089011a14b452a81a11e4e579479685411e62022c0448509093e546479941a18d0a06842d380bd010e0a2406c80db26e6095437395af034e19bc158425585124dcc06d80d9034202f404383b32b5e069c12a84a1017a169c34282b10cda036c06c86f506a22c8ca8d9567273a0f64b198847038a121432d43d98dea1c345098cc685630e2416882cf260651720d3d5af09421a142d383890dea069c0a383e503560a44a8a91e305620b421d9c389017a067434294b70b4e021c0478089011a165c7a88f6f1efe0a4429882b9076615bc0a381a68767023c044853f1e390ae64ed8a410726271a144c389017a067434294b70512165c044808f1ede2ccc5fe854915b50a2604380bd0b4e0a2400e8685033a0e2415c814707660f6419f8671051a127c0d343d98d0a0e24044808d0c06299c1ec82d1059e3c5c7a78f572872186479f43d98c06299c37a85a706a20e240478089051a19bc0d385991f0613fc7ba86111f021c647b343b38d0a023c044808d1f320ecc7a8866b2d2d0ece342849f0cda478c16742898d0a06840ce838905120ecc01981ab05225454ae78f992b250ece34281a10512067401891bd27990ae60ce822285631c3484940bd87121bd405e876506b60ac4045808f139e29244bf88e1103221ec159cea91439))) (q (ReplayFast.packedGroup 6 0x1bc034893112f6284409c896b134102a603780690116022405e80a9126225ec7f38a10817b01a424b808b0112248c0cc896c815301a449a808b011e0acc50e887d1036495c39380a9096229a437a808b011202343788fe712ce46d44b4838122a250944b740a980de01a4045808f011202a452780c7127502a605480c9017a01bc6828a450116023c0448ea910fa1f5c7f38bee819302f403784970116023c04480c913ba040c754887d0fae3f9c4b64103892e275a064c0bd00de521c0dd819d141a06ec0ce808b011e02343788ea90a5221f492b82250fae0324a128102837729a4342876b00de022c0448a11038616a4500867d037625ea0e1c06f14d21bd47fd89c912f604e41fd419d8116023c2c4887b11b616fc295808d044a3accac09279071a1a248fb898682071a14534808b011202e40818fe712dd040e3428a69017227ea064c381138d02f6064887b017903260378069019224c205ec06912361a140548933092e248c0378a691032236c05e94bb07020a4c34480b902050326045808f0b1224b2054c06f00d2125c0548923127624c40ce891a815301bc045808f011202a452780c7837214ac52040a980de022c04780a91d861f3492b903912f6284409c8805134102a603784970116023c044896d13ba40e443e87d7033101be03780a9130a02a406180c917dd02a624b808b0112070c05480c713ae3f9c09c934a818f070c2588a69038a1d9405480c70dea125c76187d10faa494441794f12c2a0f1c1e2824506020e34a6689c107023fec91882d2838b02a40e1806f1d861f449289615144d02a603781c5015229845138549148102a6063806f13a60e040548a68838b030c4d389970a9226720e1c06900de24ec06181b1926606c449340c780de01a4063893b018624cc49380690363152449640c78362022c04480c701862fbc0e18d04818f01bc0458089144e031c40c87d51fce2612063c06f018d06c676187cd25822384064c9710a9225da037c069092e03240d8892300de0ebc4dc82ab13b501be0d8849701921c944ea907b0cfa216c03741c39f4e23820d8c08b011a03240d38ec30f9a4b0484c91b90fa6216c0478089201e28141d7903b130d069e034893481931a1453486f500d2125c04580890192248c4f0876b0b463fec4dc896d11c220643ea81999fce275a064c68514d203241c08a550b465302064c9cf0116023440840bd80d2125c045808d123e426449140a98b4612c4a60406f884225b2034ca69092e070c03480a9017a1d940378a4512b226844bd8a110aba27cc1b4965314cd01be03780bd25be01a4045808f0e4e066437980c9128626440d3899683331c9c045808f127e25bc4b886810899032603780bd00d24b7c39380c9129e27ec340947281931bcc39383590116023c754887710f6494446495270cfa0e8205ec0c900d202f4530895d134e0c1c5f740bd80d203240548199290e02f20d3c681296906664ac89a112f606641948c5883430c347ee40bd8112023405e819d12ca261437984dc817b022c04789b7128602f44b3419d872a022c047903925d257ca0ccc9a1072a293a095c137100902a603783830dea069c0378069015203240958d0514c225744d386f117be0c34821412b8256259449f894d0e4a1bcc0ed412b811e0224046812b0cfe0a843fc885d201e28244b786f3115504ae044808d09910326034806f0dea252c4f0812b13ba02a44ea868112da12c437989e30eca27b4064907a82572634034894b0116023c4b689d71d5255c443b40bd83ae21ec81c406f817a01bc034808f011202341db812b0332251c4e98987072a44647b7830d227a0bac992419980d201bc095808b011202340cc8965136e0e3c265835e833301a4037812b0116023484c881b11ba06644d38ef713390666045808d2132206c46e88170fee13ac4ae952112a904ae04589b913da27844c688bf103623743a689da817b022c05e85b1025606644dc898d117e4c349a0419980d202f42d8812b033201bc0d884d28333022c04684e9128d04ae034806f033102f603780690332023405e812b00de06744dc83b7130e0e5488d419d80d201bc095808d033a022c0e28703147e06820e2c9db00de01a4095819d03630e4c0e2419d811602344a5894709d22592095c06f00d206c40ce812b12ba16dc4aa412b80d201bc0d8819d025631d42db89c6825701bc034812b00d201bc0d8819d0b6a022c0468361102e216c0e289dd093a41ec4ea41c5811602341b088170fee0224150419d8116022404689ed12ca06744e941b180de01a415c81b10b6e04aa0d8c96513a6022c0468ee91309067626583608333022404689ed12ca274c2668984817b02f40e080690cda06640ce80891f163e14356831d1ebd06760cc866f0cce19b405e84f1223a02247c580691ad608f41908f5f0d563e240d8851d033a14920d8c089038a11d41088a66833319bc33380690cda35ac05e806f0332072c0f8823d064206c211ec06f29fe0714533868b14d907163869492836313c4337866d1ad61bd48e281b10e1a18e432a96272cb506c633794cb0cda071455481b104aa58cc14441c594ce471433794cb1ad61bd404483d105320dcc016816d2c661a2c0e289ed12ca29044db8717061a3a6481141f18396066403480bd063a01a4037812b2996) (q (ReplayFast.packedGroup 6 0x102c84a898304ae0e340d84057802602fc2bf80c30b5203343b386ef0e8a015c222819d0e4e2a3ca85926501a61a6c471926a80af529c05f8b190c9e034c18780c30e8a56240ce864f0e26158c0618745033a193c02b8767019a004c6459311170502fe02b80c3017e173412280cd0dde2fac5ac8bbd160a2f3c3939624817f02fc2e682452972030c0a1854d0e4e344a0a1c6ef29e2201c2a696af0e5902fe2e6824500ae19441174057819a1c444d894b92cce1bec06187110dde1c4c45b805717d6488c05f8bce80af030c37d832927da06e412287270b9a034c78240138db21c2ca4782a101861d9c02b801302860aac06682b9054e0acc3ac8bb111864b042a68ba717722ebc581925285730aac15080c30026050c38786f729da2dfc782872717d50aae385801317e9050e00982ab0e162fd205fd48f017e034c3898beb116e5a32009c2a10026050c02b80c30572344c61887270652159c56b820d1672034cb6a42b980ae15340a140138286015c15080c30e16523c38786f70e8a158c2a6819d1a3e1c9c29482b90a9a159c5c68c31168a24141948f072a9e230c2ff86010c1e04ec098880900250ae60a180570a9a033415087670db20a9c1598b392a1630c46378139065d050e15c8143002a152c02b41438e16311c17380570542030c3a28445033a0ae438586e10db20bc42bf8c530a9e050c57742f186521c9c9d3854f2daa2bbc1068b4885cf0a8415c870b00ae153c10b8aee85731c2c690422fa7da08bc33f8b5e80af1c2c02b8d0c856716ac1a8405785560a843b380c30db2309c5eb8cfd0e4e0acc9f68f07048a31b402b83510b990ace387870b08150aae06682a10dc21b642bf8c53151e050e10282151e92083467580ef267a0a340a142a78dc21b9477587571f390a86385829999125572147c4f727550a2677d83190baa3e42142d669212e585494042618702435493090af2bb909563ed89a884830e541948831100e1e141e1895b29e108fea7b8b9e847b2e9c12c8be4845f0a1436286d1257d01a603484c0844b01a4428401380d2004a108c0690ee9082e0348772840301a43cf41f580d21dda0f8c5030eb61eea0eec30906222de20edc5d318bd075ea3480f0839b31c43dd41cba5e60b4a0e2c19d1a26152c67e41c39362196a0ddc00526e106e667e8b3f02724e2a0cec19d19fa153468940878756021c486822e833b34c40ce8d2e8363503c5e541ad87023bfa0cecbeb002a067405141a79a5a54ec693419d8eca0da46ce86432ad61bcc37a831119fa292c6968c392ca60964a0a8707172231cc1c09105033a16ac5038d2719ce142478182590622100c6df8dd30d123caa0cec3811dfe2cfc1c6813906e9028e0028c98810b19fca7e404d94e635ea00cc0e902d9003e083808501025b5c02691731fc6028c8c7800f22fa08040c09032801f028c8c78081009a0064b6b8085133e003c8b98fe30a6e05bc7b58181206649d43da884d252a3b9c83781e9035a43142bd918509560fac2738490801f020400e800f245d028e040801d01463f448be40a3adae45cc046c44903a9003e040804d1fc65b5c8b9808502de267c7b581b3001e41bc08b8181041a40cc29b929703ba28f43d5857b0f6654048c788d3119d003e0d980ed01025b5c8b99391216a00d400b8085133e3dac0ce917d001e462c04684f1231e461425581a70f2e028c71d829b226e082c18d41a7a5624902007d6d722e602040268fe3010a05bc4cf8f6b088e003a0cec4db22e63dac27c84f3230a462cae383eb134a4b8a0ccc1ab2c7d059e0b38c9482531b8419f4103ac7258b419f40c98e1e0222063d18f0c2a45ea05ec76919be1a7407740ab852602ac1c585ae811b13d4b45408b9a82030c69b4089aca634f2043c3ab070e1da48cc829328fa47dc053837903ea33aa037c6f10e5901a60378069011622d4328967b25d626da037c08700d2022c45a93d914ce02f4044808d121a0c44b3d88eb12ce250c365806e817b022c45a8069017a59ec4c340bd811622d44058069010e023405e86ff2b4659d41388712817b022c45a8069017a032438940bd8ca201a2047c0ab2301022e50e80c7020621d4045808f1d5204a452483af102602f2094c08f011621d475488130f9e021c1e08089140225bc4708fe7137a018c49241038fea021c044808d0205031e3fa808701120234063810385422582063c08f011621d450e8ea9094a204c0818245018d040e04383c100d2173452480630179031e3ff80c6810f01a404388eb00d21bfc064c6fd1339031e4d694f112fd02f64bf88e1139d021e45a881313ca02f40638769053651e41c2808712fe23844e783ab23320a4c77f9121039a04a2063c8b5017a01a445991b910ae204c043808f011226b453686ff0206273c14980c9018e0e348698419016629548078a04818f1d2ca0c80c68207022c0468364819324d445a87cf1d85031e344969d14cd02f64b0867f116a1fd48024069817a125c4b6898d00d2252c04482ac817b069c76187d5105e3e52054d273261d01be12482a680d301bc034808b011e0224054897b122e25c429481b8815302f4054806f018e284468283f124b63b0a063c08b01123f9c06387d113424944b0a40c78116023c0448430817b02a403481b08153022c04780a90fa21f3492892570566) (ReplayFast.packedGroup 6 0x3d617484ed001a08943f881e302ee36346bc811b1131010604a801703aa061c0ea800d038e353c6a98d5705b6019c2248d55082e12cc26384a51ab2350c272804101ea0a8c93881e723ea35720e3c1d5001a115c0dfc2751be5061e6a584571b5d025600b80950dea11d432f417f9b6e003400f4111801a03e40798d66807f005c006803f017b1bd432c40b5837e35540248d4a812b003401f402984ea36da00bc029002d0246b0196e4802f003439d873702fe005a036c00d0121005e00b800d00da024613982711a9d01b60068dbd04f6353200bc06d001a1ce439d872f0e6e024423a8d5f1bfa005c0888d84802f093404a806d012211d400b80b5234225ca05ac73b001a1cdc9ae847514e65ae46af8dfd01f213cc05a8a250366060c6cc853f021e38b42f98d9503de0d0c05e93b6816b04540c18d98812b01b404884751abe05dcb5c8537159502460068091012a37f405a800d0e761cdc0bfc2312c720596967824c82ab02d46fe4111ad0a02d61378dd4812b005c37a8659012a0d4c1269449002e003439d8737031202d41189639259d02d60aa810f001a1b6c36c86df0e761bd439b86dd0c8213dc1a7821704061a7c65385e3059e2b8c88e936714465b8c6c14095802e003404a968502fe362c1378d8c812b005ca36809502ca35ca04ad46d012a05a46c8853702ee2b2a04ac6f5002e1964a24800d0306364c6c88d8d0a6e29cc0878d7d09ea17cc0f783431a0a178c05e8311205502460368445002e1bd46ab8d551abe0fa4a3686590c1a01c46a3817f1a8a29cc29e889d1ab901c6a36824d001a1cec39b854314e610bc6a288450856367ca2c922902de06ac64781c71a9101b60ea8be7030e13cc8d0922e802f005c700802980ba003439d8737049a4684128841f098e06aa00bc00d0dea37a46a880171c0e197c32c84750c1a380c014826f000100a60068de901f21ce439d872f0e6e50c4b428e0b016a13b40bb87f0802f003413d8de8801b024401486f50cbe00a400680712586357a006c07100521b6c36c800d012a54b46af801d23d900360888071002e00a436c86f5280a197470e8d5f133e01b400684f71f624c249a7828923c50446038802903aa1bd4088865d1556357c08496d90102384400e843f08923872088c095022105367bc966a822301c401486db0db21bd431c95070222506c6af41118212020400e914c80e307fc0148071022213cc29081ff0052431439c873708760f5c8814071805207fc86287390e6e01c40a6843a80e30254014807103aa105c76e41ff805207545f3809108ae38720dfc03d007636b20c3c1bf030e11946ab4187889611646aa414d9f8e133a04ac02917cd024601486f5283501b60ea87390e6e38a46af84471c22105cafd8a3300a23a7a014c06d002f005c04a8029012239eca1f406d80da0a9c983404d830211e40c38d8f1c06150c026406d85ce01b40ec83dd0299076608688ae80db07fc0ec806d2b3e1bd41ab82b9151e2bba15cc7390e761cbc39b817502ee363c3ef80b483b31bd4a56406d8e721cec37a873724860cf423c848126b24c6c0ec84d92b9a35d403694ad0dea0d5cb5493752dc101b639d86f50e6e2bbc036807d00be0b420ffc1ff05ea0bc418741ff85e20ae498483dd03fe0532187c6f506a50ae637a82f1021a0ae4b3582a701de0c8c37a8aef0e721b6c36c873b0e5e1cdc1ee8e072cce45846868439026e18f405a85070ea90ae637a82f115de043439c873b0e5e1cdc153832307ba381c6d591611a1a51b415c430786a636aa181c63d2ccd0bd63288e0685e31b6c39b95cf05ce4c249ab810d01dd0b9e10b82e399121bd4aae425785c601f20a6c7390e761cbc39b814d04ad0ae6981813701690aae9f68bf6854f1b6c39b95ce85431a2c6244257933202d2117c28d2b9e4eb20f5c5a70d0e02cc24c841309ad070ea8191cc836319fcabf41afa5724c520adc15b216d0396379825281570c7484d40158156015c6868bd7035e2e1407280152a76342cb298c26835f309c05580571a1a2f5c00981af19160c440d880152a76342c0a19415071a31acb1e92f528b506c605580571a1a004c0d79623088a070a0d7c057000a34320d2c005069902ae02b8d0d0eca1bd45eb80051916039400a83691a16309c1889653282a2e14635868507020a4c7fd8143071a533406a8eff06f2162cb0980ab23425a920a1c70724de49b492f40e580ae34340028c8b0eca2f5c00984450e36196c61383290d261efc1c68c59170a1a140f540d3961a04e45cf40cb812a025ca0840c5866255b205fc38303660334388829b0d0a018c149890d014e543c16894390cb219441a793f5289a4684a3691151ed6000416f822d25763b2402781a506fa05e2053c3830122029c05680cb033e066c0d740579912004c02b80bf018a1d9c2d58351019a26c4388820d06aa4b72062c7670b560d4406689b10e2208341aa8409253210346c740bf81861d14062819d0ac602fa062c143019a034c39380c5191623bc33f8b5f16d20d244158bd4818b050c06987270a9a03940628f0481cb0334321864501ca347a0a1c0d3019a1bbc37e86ff2a821bec5b08bff130619fc18689d081a702fc3b380130e56015c2a68a37151e217ca4540bf8ece03340098c8b19ea1bf46138b8517ae0c34a7987110c86))))) (q (q (q (ReplayFast.packedGroup 6 0x20a444583c5071a0e54698819d299a142c0de4041808230dcac58c3a808301040268b3f19362fb418894a51a010186006817c809b010c0028d2e808730e4020c65117d60ca40dc403f8e4a5672014c0292a1500ee305802d052e0cc406287a729bd00a632886ff0e2622f44188f94802f1ff43ff91b9105224443a5400d8e6e005c020931b0e7200fc39d93590052136401d800d0dea15b4083834b095e01147bc821314f1010600b818d008500a602080290076005c39c873b0e5e1bd439b848108ee541cb338e1d1b325b8c6c24043805200ec00b86f50086120423b95070099010e01d800d1c1637a43568e048083005c9cd8181002d00fe014803b002e003437a847f08e611f4a839667008500a600b803f23b61bd45f3941b0052005c01f818b03aa1ce439d872f0dea1cdc7088d850892010470e9605133e10ea01fc1d50dea018401f8be72836384422d8e2880c300ec0ea86f517ce541c5558e1d089e38a2026d6671c0d010e7178dfd0d5a38a201dc03b002e063418740418aae29ca01dc03b05c500feb5680168077005c01d8e05007e0754020845d08a23804b568e02808300fc37a96cc807f00ec7028689002e1ce439786f5007e381c23c847f1c0617ec700804d0b6201045778fab263635a2020c057075233ca01fc00d1bd200ec3598e048077005c36d86d90dea00a424084771c0e0c0c00b80290902381c0068de904be09dc6d540298dea591a010c45b03a9007e2809152802f00ec014860d003e005c006873b0dea1cdc010824d059e00fc0208d5b1a9a35440368d5f0cbe0c3c0308043080a108c2424061888a3554b5b96bd1aae35641f680710306351a020c737001a1cec12692cf00360b3c8d0946d0dea50ec13d826f1ba2375432f804102de10ac0bb8d76808311146ea860d0082371cb588789107e08a46e486250d5a375a020d3792d7a4e746e48dcd01664d4c0a8884900c235da01fc03b0e6e003439d801f00420934967822700360b3c8d0946d0052183400b86f51bee353c6ec8dbd1bd250ec0368dfd0cbe11140208df12d8a5af49ce8df5016600fc9a98151109235e4030c7911f1d0106306800d0dea00f40308df309be0102030c44505be093414d860d001a1bd43128dff09c600fc03b87890fce1f64196931513520e6c6f783cf069d00fe006816f02ee10ac6bc403b802e003401d824d04664cac14d825100ba016401f8df71a9e359c6f880611af100fe01d823304a2016402e824d05364cac00f8017007e09bc6e88d651b8e35dc030c4ad08be05dc98f403f802e00ec995823304a20174126829b0052007c37a8d5b1a9a350c6aa806d007d010e6ab86ad0c4a358201fc6ad043e357c6b096110c4a355a01dc01f0043008401d81111a9500ee13a87ca804300346a780211b4d00a600f800d0dea1964b3381551abd007e00686f5003e1964b3382671abe37f4014800d0e761cdc1188164803f00ec00f801700c2007c041803f0076005c12680430c4e00a2021c24d0085020e01d801f002e18b431a8e290d5a38ba01fc03b003e005c01f80619abe356c31386ad1ac100fe01d801f002e00fc70b8e1d0c4e1ab470f403f8076007c00b80610c4e5a9c0ea8487007e00a2030c29b0076183400b806101060244709822910821e5410f82751ade002c6dc40918d5a00ea041c00d28761bd47158e0f09da1fc40b783531c09018601f8043808609d46d940438d5a09d46dc403b801a005c306801f1a9e37f43168df30c4e37fc6fb803b1ace453c36d87371bd2010c6f896bd0ce1010e07d86f500834cb43f8403b801a37f46fb80fb0082369c01d84530e761bd439b809905a60114b35805700fa04b42528043054a5222021c0a1263e1e5c2ad92b28083003437a803f001609346f88d670536020a00fc00d003e353c00b8df708d6075432186a91bfe18d4243800d007e010200fc27b003d00fe02e9394803f005c3598d5a802f00fc00b801f001a09ec020c2791b4d00fe00f800d1a9e005c13b8d4a803f1b6c39b801f09e213dc338401f8082005c00f800d0836003413a802184d636f200fc017007e007c0208021012a05fc23d80b5008608e4951404385f211ec222800d0e761cdc16580430f1203d439c86f50e6e07b4712966b04ae0112021c2f908f6111441f80610086376c6ee924107d259346f1842d1bbe07ec2768097164e07c46f24061888a36bc6d6964d248236c46da80971581010e41f8061088a003411582751be637c41f494630416150c08981f71b190086020803f002e003402184750041010e01f80430912183400f800d0e721b641718515272e492c0b38091275221cc85340438c1a02f2020c0171a9600346a787cb007e005c6a5800d0e761bd439b82e30a2a3544b1c82cb029a0d3a01fc017001a1bd4021401f807e183400b800d012a0104222801f1b4e352c6db8daf08f602d46d683e901ea1e2441f842d09da36e4313811184de369207ac00d1b4e03e437a807702de0c1a00fc041012a00fc006801f1a9e357c6a98d5708f635541348d4d0c4e358407a8d5d03ce1d1c17185e70b9103d62f982e2803f025400681bf0082003407a847b003d03d601f80950082003424480f504ea37c207ac4450c1a003413a8def04d637a46de86271bfe03d4088811b1af2365c53985f30a7a37e208dc1890a0d) (ReplayFast.packedGroup 6 0x40657781011a19049e093814d8426328a093cd41291e0f040938bf50ece328c0a6813725c233ba0a6cca30e5242245cc4149a8a22fd4b358918827720a4413887523721b242c1412799460e3c6234113a97a3432080c54f1a4103dea218c7a80c7068c2d3829300c6448410783ad074d03265fa8c470ed20dfc8d581871692062c6868041027227e2054c0a9291e0f0402280c901a70e5462340c98e4a49bc41895a5075e33ba054c3c118f6293405483c1149a49ba054c729104e20c48dc95a71a7a180c064849d274e02a2064cd210e061d2c344961b015301bc68640958152576a044c0890082030c14c4089812a2e6404487672ab90256535890d014e466469e832501ee311a044c0891946061c67786810e4e523ca7e4089988e2fd40648769188e0eac5fa875f0d260222015c0a714bd007e34385a9022500468b8916d0afa4192006c011001a00ac2f985f714a50046008810103a9004600f81bb001a00ac9bd8215031a40dc04a870b02aa00446ce876b088a07fc2e9841101de0ec43df8eed03a100360698101024e003400281bb26f607546ce8eed063a0254008818d03a1049e0698101003e1c2c27b85f30bee4eac85384c50839034e0698101801a001400f81bb1b3a1dac1b4956b063a11fc04a801126f6030c0c1810109762e32080d3e12ad6001418e8d9d0c86010439384bb0362324a069cd9d0cb606eca7a85d50ba61efc06182151cca0daa04ac01f1b3a049c1f9810129e9007e9bd81a5012a367409d8475041a003406180050e161dac1b49485005600740e38435206e007c017816d02a2085407783b12c6654242688b7f063a55ac9f0801100821c9c18291d72bc2322c29b900d01a504ee00680950ed60da400f80c300b6145409d8689068653d209dc04116fe016c28280051b3a190c393813b0d7622843ff8149049253c40988c1282932fcc0b88ba882772dfc5b9872716b204c637988a4812b007c0088d9d000a00340ea8131012a1efc6008eed243a082a04ac1311b3a04ec90e84f31b3a1c2c3b594f5012a1d7209dc1d502624dec9858011003e030c385813b04164a84aac814c8277075400f813126f64c2c00882f9041504c600f8d9d0e1640dc0ff805b0ba604040de921d00561efc1d89126812b02540de401fa6f600149974011849a0036008800d0be617dca248a52802300440068d9d2342040400f94f482031dac00440118022016c006805d04a2030c38581be80b73b5c24281d480230034061870b009e06fc128400d801a043400683a3000a0c8a006cfe5001a080c38582c90022429c06185d503b500469bd8005042a0d32006c00d0e7a1d0416585ab0b523f942fb9037020200442e994f511f207fa008c0ef1cca55f2006c76b001a3f94061870b14a617542e98e2501b236749bd80050ed61c442f381bb02de087c6b1821d03aa0da40dc873f00b64234523923908e206240c1969f097604c42bb801110de20fc80f8ea31de904c6b43969f0976058c1828577026221bc41f901f029104c62c2823d203e04ec09883ed0422210202dc76b06d24dec02d876b06d214540c68be080b7174c061870b0ed61e8405b801d290a0d0c02d421f8702146210ec445133e3f9452985d31b3a00143858d63037a087491c81d0843b3f94385844514a6174c0de8d9d000a358c4cf820b89265a7caff87ed08920d12101c73d2d2507fe35e94f483ef0e040dc400d801a0aca0f8c00d0439071e0068894838b00341a841bf801a3bc20dec00d0ad106e60069104834f00343b741a1801a4f0a0cec00d0791062e0068908830f0034b094181801a40f20bfc00d140d05f6006898082cf0034a7c4165801a597a0aac00d18a10536006968e826f00348e5412b801a56ca08dc00d1ff5044e00689788223003450940f5801a0b1205fc00d07b502f600683f8816b00a43e440a3887613cca9e40978b4a010204ac00d218a3f441fe922506da28ba048c00d197d020e2ae81d4809b15940ea40418082028c026404197d6010469381c529a630e417981c48083020c1068040810702543a28097053602442f380828143191c0ea4091809a0244050953b03aa02f405a8c22817b2b8404b8095072a33f451094c28143025c04a80a119fe068461140a1812e092405040b58aca2b82050cae1026e0cec57080950086153c6164097812e0284048c095012230da050c0950122308c2a48c2c813315ac0ea4097812e2e2c04a809716c60e541948ae11f7a202c7e78b82812f0034026876b0566010204ac04d1a620f049b8409195c20e5440283c5105620340b9906881071bcc1e08d310e4a020c33f908901ca340c64b8561153d020e5b18b8302562a0a038c311226501360268045187234bcb3d88bd1062013464c807117aa31ca038c0411872013464c8d2f017e34c41208bea809b03346974041808230e2021c3950efd010602181c517d601040724043838a01346078bbb06522c7c02087252daa322a020c0410cfe2e42020c043008201c43b58d2e80e301040388061110d01c60268c99008634bc02085e7009a30e4639838f1a261c2403881a71a5a1c344d88d311df2533c868407198720e3c0a18bea80db23ac39286ef116a22cc45e888f237220c4864948c8083349c026804119161524648404180822cfc61c8beb00da1ffcb0a8cfc80db)) (q (ReplayFast.packedGroup 6 0x24e049810081535b4c090408787a63a4200ac0151a1d00a61c1802880fb2c5412c8b4680c7120c8d181d480af2fbc63a8e1b1231011624a81d4805b25cc0a4402986660dea00fc3810495004e00f801280470dc4a65401f80ae008c699801f005200b437786512a3a22d445e87ff106203340b8804500c6010403e93b3111d01f6011802d00fa31e49c98c570622072203ec01f0ca200a401692db27ae091465094b3296207242d8830126c5018e02b802d0ca2547445991b9116e008c377817b244633c467695a7190d01161c485ad01660d9c022946d04a2017402c80d319510116342860b2a2a0a4411784328053015c0118d33018219fc18f402380ae00a4011831d049a007c03e83e3030d008e016801f00461c4432c8029008a09340b3818707c259ca011d63904c6476401140458e220114014c2930d0a007c0d9802d0e22599c32c831500c6547445d87e500525ba4043894101760b92043c24505260a6c1808317057a09f413f9517079a093c88a40298e2200b4b33951d117a1964342801f0706075c1a780a912020a8460991932c623c2a00fd4c5005a007c68f8c310c9602fc505401fa916021c0148385005a53143428c89003e069c2e682e5048a013c2a684b7048e309a014c029297103164cf87ef033102fe8b38b38816b53c496d815c810f015c0168087016a2d649de8bf2816b021c328802d2a3a22d43ff82850ca200b49f68c45277a2d9a043c651005a547445a87ff17ee4f94096833a80db0c241888b74807f0c445ae402d805a00fc0b3402d9912021c02b802d1c92085c547402d8b52522c28a94a7010e015c17b8683007e180c388802d0ce601b41a980b522d24a444ab40b5817e0c72036c057042e00a4a85806d189100b6a458515010e015c17b86830c06032c01f86890d2e02d424e87a71f5a313cb078d6b07ae00b406285b1077e1744077816d01fe3a2464a83a90c4a12ec69140c5816a522c3418515093a3eb42938415007e16a44e1859c816b021c02b803f0e2202d41db80f7063a3a341068355225502d630180cb0432081c40f4087807e1c4404380448123180c06580d901d20a549c240878d0632242d4817c807f1c44043803f01223a0414c40918c065b4c02b8087007e1ee424d8381291627dc7479343016900fe04385f10d2e180c1c0829301224a34a538057018a00a4624803f18390316b69860323425bb403182930be21ee4aaf83810d0a0374a8792cf0f42015411a80c51a0e058c2c7819d0c462a6206ec38106323bec1d381a906f1024603e8126810f0374043801f1911021e02b80dd070a1a1403e8091034e048c3288245010e1a141c281a7048a054c2db8c3f27da2fba0a9c24518624fb45f141239a12048c0cb8153073a52fa0a9c55318dd048e32888d911a1024602b8d33012219449d98c0a8123529c02086850c06054c048818b0b7e194438983a9116a1a2443a8122832f1944468418b8dde31bc59c96af0bb1024606e80911911054ea5380dd0d0a180c3778c05183a30c433e88eb0a560b5c4a28b15012230fa06ec057031603740a9819f1c92066ca5380410d0a180c19f86710502123c8f0863b0c861c4c45a881310ea16040d285bf032e30c20d2c8bd106231f46528bd5189106863428603051a573c34b82fe833f180cb1c92a10d2e0cfa0c5c0dd00ae1c4407b81370ee2053417b96d31b4503de0208e49005230146248b152c0e30c206ed6d32916180c0c587a71f7203dc06e419b8d12066c328880e8337329432893b3120d065e64991b518dd062e02b86ef0052542c6028c49183a19f40cb417b8dde4e4cb46417197ee2ef4ae08bb282cf1c447bc804482c70e043dc829302cd053630180cb01b203a41469384829329940ea41278d0a0b2c0bd82d082475874a9140d381a62544058825082271a1c26a9101099d00ee3438381052600ec96741018336067c05983890d0e25040d5812281ef07ac14885330065034e1488aa68193166402040c397f6319a054cc4517e632841208d3e81370e347758e488117194c0ea4089880e0752043c2ab189101ae2a581d48027557400980870299004e5a48bf51a1a04e4009806b01ed004e5fa8b4900d631ec0098d0d0272022402085292a8a4e0a044d55d0cf6021c65181a7070a46aa035cc4700d62e645fa91ab00263504392947280d72fd4a478d21010e328c0098d410e4a311c194808900d6007c04881a480d701043428293002635043818d3700d61a2433a848f1f3a17f4212406b8a564bf493c88d5032221d4476806a8113004c0b1408797ea021c1e08044810f004c6a080d30026350469087030152551440088d511ba1ffc41883c30602021c80e824529e2311a043c01301520f046a08c7b189a3484aa2870313d62002009c1012aba004c0438b4917ea030c0208d0d02721c9c9d3954f188d021e0448745024e31ea009d55d041a557406180410ece021c5a4801318f601840224087810e022c5a487690b5a0e1c0d0408b813631ec3a28113011601043b48012810f021c0a4809b810e2e645fa80c919de311c156809b02e1021e0c58a6b010d062e3b4874518f6062c69b808b012201045a4801380262fd20d2cb49274e5b5468640139a1a004c143418b8bce0a620b8c0891691058eaae81010152085c65140a9815235020a4c14918f5) (q (ReplayFast.packedGroup 6 0xef41ac80bf05aa0be42da80d7288204ec7fe9041220e44a45cf815f178e08b40d787b482c3158454841418282002208cc0090232050600285e70e8a5654add4119801204645488555086e2a4208cc0050366020400485e70e8a05bc1db8c7106b204642da80d71ffa410483f8115242e06542a481410f8904660028745076e0e0c2f380bb03da448c3758176822f00140e64099800a0262078c0052732322a062c005192502060028081013305bc1a6803681032a440c4803680f33b440a9827b04e601e489f92ed21dd01ee002842680f33b4400990bd04ea09ac13c913f21de467432a946e80132fbc5d4800904321bc4392807100ca1d649354071800a2ef2032c0130ed616a49ea85fa80132ea402c8395000a002410c806b192500260098005006e0d343b58369047e083410c86f1192601940389017001214fc8834071800a2efc14e83e716a1002600990170a8643f427f80090886481487c85371f8501960c1803680b300145da8bac8093001464583951749011e34181ba808302cc2fd40378026001404080470caa0104858937b006e04b4024918d1a7e329418891330d0a368400083630c3211e48bc40378092004c002918d0102011c32a8041216200dc0c8868b17e632841248311172e44cc04a935718f2297c7ce91f70dd20b32024c013000a02049bd80470caa01048589631226609a4b168000808f462c0028041216209dc13c826d22663b14b1b80008083004c0408ff500264dec01b91fb013251a41268037131209441198237008246245b786851a5501068888001205e0a6c0b981e50a7e0cfc342955708661fac17e92ab1fda058201bc01301023fd401b918b008251a4000804704e244ca023c013000a02047fa8037008251a400087210dca462c9bd831d2c620abc984918d247a4c5c3098ab322c501060098081006e462c7fa90b104ee09b410b9132806f001401b90b100820c7403895e08083004c01b80811fea0104888826700020014858826906c656648994041800a0a6c01b90b101020104835822b008e0004032826906c644cc03d847f08f2515403c916f22f20bbc02483e922c607d43f58282808f004c002803701024dec7fa868501e20e048ec8263040e09948b18031205e03b456d93c52aed00dea2491a128da093402c81790066089c1198231222200dc002801301025124a3691a100b200cc118800100ca08cc8888227049a05e414d804126f641ac03d847f08f245bc8bc83e900f2011c0fa87eb050651da023c04726b23f7a03cc119022e40bc44d8fde806f004c002829b01024dec83581731d8a547c8999309057a4c5c7b4916301e600dc141935500ed0166040804120d601e402e805500b23b148b78f69036a3f7c0798cf88083049c0208099800a05cc57883f515da44cc3459631231901060098005018a049c04081730e1a54ec32a871d0472026439981c70dd6286c02041c782e608e481f80c482ef010409084fb0f7503160628127a6f6004a062c00502e61874a3b408180260014040870d0e3e1cc439a8127133e0314ad88013000a0204093870d0e3e1cc439a80c52162559418e8e1b038e44ca062c0c50499049e0098081240e3b140c591790c5a00040be916f26f20d8a040c1770102049c762408182ee10f400081c9010242c20e4c1770882036c9c84081810204241349132810305dcade808082ef45e40b8865b2315049e0be928722dd02660b981c9024d013602680991a0905ce0b781731fbe4bbc817817526b23b120b9c17702e63b142de902e8473001453e9470845f00141c08e8f29b502ae00281dd015508a6749818b218d06a6002824d025a077418e81a8844b19f460e421f802600141c087650e160a4c342872b127108761d28d04843300545eb8cf5184e00146458329072a24bc4118826800b00140094217a8de0002109c6f32ca60f9c58b42118dd6048208eca7704b20472088c01304ca044437394aa841f02fcb0f420b8706551c342802b0526297cb74850f06f1081e132826301d24e020ffd633019107ee68f8c2f0da634720e4c1c92b722baa0e4c5bf039107aeaa8911320a609520edc7472269075e7348ec1013a07562a18d1e83a30a7cb6d41c98b6a2b520e3c3a5135506fe5b280e5172905063d7814082b3048c4724127ad464622091c0e924ed037609380f681b31a0c07b860305c219dc3448281113d035e0fd812281ab152464940b18afa419a054d2cf04625362051c0a30a390296149930506620ccc8fb80d509fa0e041bc8685062a029405480dd01ae02c40ac40d7816e00745ce40a985264c1419991f701aa13f41c083790d0a02a4b2b91e301ee4f1a052c293260a0ccc1c0837901aa035c052965701b23a3a0ddc09701ee133a0dcc725010906d67b4906b036a3f7a0d4d0a5034f057474241a582ba3b020d1c30d10621fec8cd91b0833f56546388524833b1924622419ba00615f48184199888a143203bc44500ed065e22781d48317115c0ea417d88c607520bdc46703a905c622a81d482cf142c0ea416388c207520aec46903a9054e23681d4829315ec2f241278af614d2091c57b0bc101062cd80408243167c02041018b42010207bc49d008103760d4804081b3128402040d389320102066c595008103062c68040817f068c02040bb8b4e0102059c5a30081) (ReplayFast.packedGroup 6 0x694000917b09c217a4051830900a601348bb40538cda5b0c886915f03ce5282026c48f0952129c7b2916b1c7e070405880bb22ee12a42538f6522d650dc05681c102420fdc20f400f809a014c28e803702f6003c756808c81470c440fa408d809a014c28e803702f6003c0cb802122d644b490e86ad0615014e026899f024e014c08580a3032e02348d48036821743148e7408d933e065c0468171006e45cc8b8912d02161f7429e852505d213c41018428814744bc10e80a186220312029c1072dad01360518045809a00dc0298044809b59dc28e83030966131c10e804d1a3e028432d91851ed645f466b8ec8814708ac0b187330e6209540c58625014600dc17f815d1ec5062e11581630e6a1cc409383031dc20a7c01b94ff0bf2147426382d303163b041e5912e8317062c7638eab063314f4174431782121fbc4cf82d6862b19d433c87310dc2058a0e8c1d128090c3e17485b700090c2e0109174834b048c88f4053860e065c02981a4860f00840ae8ebe860b45fc3a3915e86070c0c760817d22d50c0e046818b1d7d01ee139807a85ff00dc0ae8eaa85fb0bf40ae81971d990bf6768818b2329065602c8bab03290876035821c85eb08f4b37429f82ba065c76040c381860a7c60f4057936a015a178c2f1011a05f475842f19d5e062c8a141fb839a0a8c50a81fa800b0014aaa419f800a067a009c005127100360068012807f001401f42ef800a59b2036c00500d9030e00280c28137001404d41b18362004a130c00504c1070e0e180128563001415842e9800a26aa173c00528950b9600295e285c70da400942e1800a0f520eec00503b90b7eb11801285b70014ac840b98172004a16bc00525110b4619a8012859f559400942cd800a559a165c00515250b1e0029356858b511c00942bf800a404215dc0051d390ae60029308856700149b4408f800a023a157c00506cd0ab600294668557001485c42a9800a52ca153c00518050a960028c708547001459942a1800a2b6a14fc00517f50a6600292608437001410d4297800a435202fc00500bd0a56002936e85230014724428d800a2aca144c0050c390a1e0029454850b0014af04283800a2ff213fc0052c6109eeb1e801284ef00149474275800a2af2139c0052b29097ea60801284b748fc00942578e46004a12ad2070025093e00288ca849747e400942478e36004a120c719002508fe3b28012847b1dac00942398e2e004a118c715002508ae3868012844700145864221800a302210bc005191507d60028c8483db00145db41e5800a321a0ecc0051641074e0028af8839b00141db41c9800a08820e3c005193906ee0028322836b001411141af800a2aba0cac0051781064e0028ca0830b19540094179800a30520bbc005182505d6002831c82e71c8400941638e3e004a0b0c00516a105060028b72827700145b84119800a3042079c0051949039e0028c9e81ab00145fc4099800a315a03cc0050699001e00380050f3600da028cea7175100d6002831d003b0934852400780260074028865501aa001c7fb803504a258cc073403581aa00dc01a938d1cad00d606a823101e63f0a003c0791fa6035408c8e57000e08c40e94007803a035408c8e5728da01e47e980f9091e026414d803704a24b5401a80551fde001c6c488c10f2e4b1403b826f02ea3f0c44c8f9e823303549c6803681e70f7c03cc013000a014401b87190e2e512c9ab84110026001406a801d00a21954a1c8fc301320aec15796312002468403c8e5708f251540278ff305de341c30c8ab31fd101e6002801301aa026415e80070576007415f946b01e6046403b816f1e1e56d403c41198026007402880d50caa50e47e18099055e3f2c14d87890fce555a06ac005002600740288fb50caa03547e981190746515472b826b28de3f0a08ccfd3000a004c00e80510caa58c48008119013234fc3428da11f8609ac30c8e5708f23fca08cc013000a007402893572612026414d86550e8a58c480086851b423f0c1358e5708f20424a2a8ff31cf20bbc30c8fcb1fd232841ca825481e355ac00940d580260c047da8099003a014432a803704ea09a472b8fc304ce4e3c1644099800a0c747e9824d1f6a001418895e080a3004c00e80512a7602647ff405181ae00147ff80511fa600dc06a834c81af367400940d5800a3ffc00e803726124d5ca37819d2b22470c7e18fe9030a0d047cf4099800a01447e980371e1e4c1c0c682ed1cae09cc7e1405184e209ec13b8fc31cae097c7da401d81323ffc06b8ff30316395c00e833d1fa601447e18ee101a901460288a330551035e00e928701323ffc3168fc3003a035c72b83f32a22513a06bc30b01b64fa200ec0371fde05f472b9201003a3f4c04c8fff1fde05f472b808d1fe6096c7e1804f01ab09a47da401d800a3fbc04c8fff02fa395c0468ff3118e00749ab922e8133035406b80991fa600149ab93e881af05c47f94099813203560b18fee81334cfc3559000812b00147464079800a0762011c193012900260048023009200142a494908047004c004802301322a445e180790caa03c42a48be280f300dc8ce818d00f1020600280d4804700dc1638009010204640a08023000a06441c68745076e02fcac08bd2804700140f98745004606441c685e70a9205840b783b718e2)))) (q (q (ReplayFast.packedGroup 6 0x4c143728163047a178c0eb826b02b60af416382b9001600040518067024e39e401393050dd61b9419881630e621ccc11e82d70bc609440b28fd913120ac408e40038146002c093800305720b1c13f810905b639e400885bd008e00f498286e50662058cb1f82d6808f00440018109008a0b1c051844308f20e44125804d05ad00f6000812705220096814962103aa457a008c7b7008a000c084931b00960ae4163828705820b0c0088025007a05cc02391eb0391011e0228003007a05cc23c812702124c6c02582b9058e0a1c16082c30022009416d80a304fe39e40058001053650a401b892b06f207ec2f481ea807b000c051812704fe0ae416381091cf204a2012c20d04b602da008c1270246052411e82cf0166527a001c0450016049c01282ad00c6120423f8011047a058c37286e10006096c2d4868701724d0c8fe85bd26b207bc26782b716de13ec12195eb0292034c0194003802208f42f3804500c6120401b847f08f2009414d8127007a590c10182c92b4217ec083800300a6011c2de80aa808f00dc022800b0002019c03488e5234e39340cc804710c101a6093828b0521014e1529694808f01a41cb839f044100f698d80ff0096083405b4011808a018c240803708fe11e4093809b008e014c01e848f00e603fc02580b7125602c400896a301760482008c48f020200440cd84a7013902c63db8073808a018c0238479090211fc01282770592014c2478e4d007a028c09380b1182e2adc03980eb07120722058d035013b150c6714047808a018c23f8481004a011c101809c808f011403191eb090211fc23c80250016000405187b70162030c80e8037024e0324b5180468193049c0e6806702b607ec2f482692269030e051812705322ada058c6870146049ca6c81630dc202c414b843281635364094816281370114031848108fe009409386e30dce058c39887330e6a536416980ff009602c426791eb0cda030c0648127039a019c0ac809a819304ac0a840c38dd60982058c025008a018c240847f08f2002c051901d00a6123c37181630e621b9c01b8127039a32c469580eb134607ec2f491712aa2129c60e4063804a002cb39402581460094125817304ae1cc439a86e101620e44b1f82330356018c88e941081630094125873502e61b84398804f009a02c41288233035612f4a0840b1814600940268f9b009e502c031c25700a6123c0b986e104961cc433b404d82e61b8412587310146018cb1f9633046619da012c04f008a11e4240847f234251b412882370466009439887330e6a08f411881f1009a0374267409b8162575a026d1a500a50096027804504a208cc23f848108f2041c94d8025041a013439e87410b524f1a026c0450902013c083929b08f211fc01285e704a208cc11a8227006e51b48d082ef0536049c07a95a10bf6590c04e87e9009a03bc0a482d501360d641c0923d1a0e03349418e4d234e066443192b9262a445c356910881370a6c09381cd013602ae064915e809b0bbc09380ed09f6140c1178e4d015500961288233046e00dca3691a105de0a6c093802501da03ac152822f02da013407a809d00a600f42478e4d018603267b0915d187a40a2026c12701da028c39e9592804b09441198237004a59fc02684bf282102c67ec80ad8a6e0862026c73d024e028c029848f196100960b186e304a208cc11a91a1048a049c07a809d00a6123c0128e4d019202b40e680c3225601348b240ad813a019c1c0923d1a0e06441c69581018a306c78c8bcc815707340619168813b1a1c26c40458146011404e80d1001d027604e865b04950116051865b04ae0112051c22b04aa06140b1823d01460b1c159809d006e0c1c9f4829e801702acb1c80ad016208ac0b1800b29b102c6131962d2a2902b615c82c7256902aeb1c83250456058c39887350eaa02a204ec2c7062d019e0558067024e02b4a378001013a34fa055c0b10156034632d82568157049c69c80ab00cd02c603381270456058c11e8d3901570acc0b3803680cf019c051c22b04aa06140b180a1847a003a033c1271a7e028405182f901da02ac093912b04c608ec018826700ce4c149e282072b520a82055c0a304c60bec093951503b9028e13280a1824e000404ec25918910236000809f013a186479d4067824e093409680aa80a7049c046806726460f4464080532305019e093800f015a00f404680a1006e03f426f80a300ce02c49b981a502b2461a058d1912306198c334866d0865019e093800f015a0284058800105b2019c0919191230619b4b61911322ca08b4068906d23f640c40f183091d0502c609380b102460bec8c840b1815a0992051c037024e023435680a1a26250cc89a408d807a003c05681270a7a347c0268deb2262023401b84f12a31023606285e917de338468e867d0c921a2c098404d807a14f4050403d801e44bc026803707a2320401e917700a7043c7fc403d815a049c1e894e922fe0234093932322f602b405183d129d245fc16e9145090211ec029952f1d8245ac07c803d0b7616e467240ad830a0952051c0a307a2049ca74917f05ba014c046c6ab22f9014e2738c81090211eca978ec122d603e42558f65020a00f40f090670382072201ec03d04021e24166816f00ed0136897800f024e03f435986ad22fa45fc0c28eed182e) (q (ReplayFast.packedGroup 6 0xe639282170cfe0c34a9286f3009237b2013c21715222a3454d8ad1004e29fa00ec0d7000a004400e85610072152456e40398de21c9401c8549072a422454040398a922a7200ec081002308ac123823d000a035c6828bef002206bc08c813b01ce19fc099401197de1bc4008801d136a06fa00ec67f262603944148aeb0ffe530a008cb650372310a002c22b048e08f406b80111a0a2fbc00286f1003a0f1c41487ff007253c419b8b650da219fca924039847a386a00ec1190276130c073401180020634008801d0002035c0c68043002212342028047007208649f08549018a0f1c41487ff10d24ff45f481b916ad00e600080d70456091c11e818d00860044245804708724edc0c4818302de00e2023c2e90a9201161888216807305d406b80390bd2011475b915b1bf630d45f482790d5e42ea022c5490bd230ac5c48bdd1bf601fa01cc0450b6e3adc8138fd50a9203ec01c8115027e1eb403b4045818a17a475b90271faa03ec01c80770f121eccad5815e803b05d410c854905d2456475a8279003900460ba822b048e08f406b8505021e004406f80e907a209349f0897d039a015c02281dd025a0a4484e4045808a0a9c5b6867f2cca2e32022c725008e49a2008c001031a010c1158247047a004421c9519008a58e43188ecf2679011e18785b72a4a0312022c24d02ea3252008c0d704561224008822b048e224405e87312c724a8400d8607083e12cc33b40438456091c11e8043295e0fbc27b84f3022218ea021c22b0002091c11e878702ea010c10c80830009010e021915902a63ad2021c15d02f63ae2020c1850c4a0a3c02d403f8a1207b201ec1d9162a1c141948395007a01f4a0f403d83b22c5484b803d16561a1c17095290d1256fc2f882812cea2c6a01ecb1503b219f40724023804600345d48bf72a0a56aa011c00d007a022409c87270046553cb0a867f0ffe20a4020803f00862e6a020c2bb24dd00fe3ff8829001a08f42d48181052249ba011c00d007a022409c86f1047a1c9c6248c1d0b520c448eb825d004619ec5b3811b180900f609c8529047a1b3c29c91c90cfa3074602867f00c22d9a01bd03f1dd60a4ca3681f3198500be03c8000804f19fc1294025899e055408940138e6a1cc4b1c80a905da4bb400940118c761a5480a400f861200fa005c5091745000e2a48a3b01890006022800104ae002c9f080030a2a2dfc321850500ce1c94012945680030114007800b000600043218481049a0044776814b004b003c051800b0a0a000c03387250d1601b46f390fb0cfe2e5a008c003008a0004126800b0902003c4e540018146002c093824b02e61cd43728011004a108c29e8027000200bc27a81170bf2069486d81f9007900be00780a30006031c0369134804f0044012853d0a86028c0938265040e048c818402582e61b9412587350146019c093802504ca476403a962d1e1a048c1828291232d00960138001004a09c48be4025801e028c012800a804f003c05180270015004600780a30016000c68f82e9226e0044013d12f00ea00961c88a988023003c05186150c220004b169138801f000c0ba400b8006002c1158255030a058c0ba80a08017002c001801102ea003a008c0d10017019c005802700220092013c003049a05d420782e92135004611e85b10b7e0102005c0370022002c012c003049a05d4033809521360066b3495ab05090046001817500ea00449e292852ce611e44e540118a0213fc09382a50006019c126815b2cd20a1470d83950bd24592005c003049a05d42f48e1b215a0c6484d40038016000c008801901d60b1c0b6946d13950066012801123f6000c00580a3024e00640b4816b005e049407482b9278a298c350804a8033009400880030016028c093804700320ae413f816d005e4f140138001215604d414640278022006415c946d02d9006602380250022000c00580a3024e272c01393c5009651b400c86a08097000409e808d0519011e012801123f6000c005838106ee1bac372812502da5a0c15c81651395009600891fb024e0a941399345039a255c91e40118006028c005812700220a949d480870002009c9e2808d03ae347c13795a88023028c0938011004a0afc09380a3002200940d2868503a209fc344800300160004033818f025e011c0fd89cb027a091402c82a10c7e235497e4047aa2e543c0e78296804b004409380a304fe000c0058001047a09ec0b186e51dd600940c7827b0006002c97989ca804b009442988cd1395009609382890279004600880a32c66009402f8314804b00440518025278a000c0058027a342272a012c0110006011407080db01d610d401281c9036a063c0a281472a2a00ca012c4ff09e60b1c11e825b077217ec39e85ab0436063c59881ca8023000c0058001014600940088047004e075a023c04701d6036c008800b014600f4001812709ea13ec02d804b2d46072410780bf01760842025c381047a01840b186e5260a0ddc026804b04bd01360058052808f004400580a3008a00f41c095470006049c023823d00c2058c372930506ee0a2c0f48b2701de016c02681490182097c029c2b51395013617a804b927a5a02023c0110016028c00080250006049c0eb93b7004f019c04f826f03b5004600580a3007a00040018067024e0ae4163810d1cf2) (ReplayFast.packedGroup 6 0x3c12280d7041a07dc16f86f704561b8c0e68291047a02d43fe91b9100250642d88d1f000228542df81fe801709340074009801e035c0048bef00160e340ca82df0dca08ac12691a1260a08cc00e963f0059002e0048bef05be08ac021804080130104004807100320082004c5e7002e0104005800905561d64007824d27c21c9406b945700361a24012400ba7c2010439285e7002e1d644478829007e24bc00540178082035c00b8195000a010a010c07106224f8439291cd0d4654a45d4401b81ae06540e6804d2281005e00791a1049a179c02080d70702005c0b38009033e0acc8f783131dd5005e007824d0702468406b8021002e024c002801a80430014007824d0076006e007824d01ae09fc0124017a48e005c027805d000a00b200bc2750066332c0148273054a255a007c0210046010400d800f008606743828329002e0cdc937826d1e11008601180410036003c39293e10622022c8e682e30d4654a40104023804608ac16f8217004f02040e34023803601040bb86d30325006e0078023003619240c9401b8082008c10b801b071a1c9406b822b05be0a440bb81c700fe0504001820b03b1008e0208395001e022c01182e30339008e0208395004308f461f8c270a9230c200dc04100e200661ca8ba8801f008406b829100420e34017800f05be1b94115801b260a0a741458019192a04340dd401b804200bc00782df045605d40118019192a098c00d8031083e00b2011c02f02ea0b7c1158041003232541688075004e08a41ca82848043003c16f86e10456035c01182ad004242fc08195f921e609a48a082c7057209fcb8982eb067d008601782df0456035c0438020804700bc16f822b02ea008600c96c71da9003e007804506521bcc01a80410e0a011c06b872500ae039449b888f1186203446a92c10d0a0124297921f068e1a2401180210dae1b1c140967d0131015e0228035001e011c02082af055233a417985b72d5d011601a8047008a0abc3ac404580ae4f84020800f0e0a487c345804480af00d402380d7071a082c0ca40358082003c0ba803500a60a140b083092151014e9f08725072a42245ac4035801e010401a867f136a0a9c95e82f2806b1bcc0078041126e0394928828529e1003e01a81752cd2003c8544035808200d408f80470e4a0abc11288a502ed002e0058bee808f011c0208c3f168234145f796150ffe20a449781c6808f0864023804100a6015c01ecb15007a3c6202bc041008e0764029c081027215244028c30808f011c026c31100e1011e9f080410e4a3c0c023804d05960a140428b58808f035c020872503da1d6402391cc809b035c0478195039a093c8a0404181ae2fdc00a80d70082001469f4049871a082c14840418092035c3248041009609140798311028652941c6829104162d2a025c2590c9238cc3f1827d062203ca020c0d703ba0102024c0d71891011ead68bd0808b00145f9404397e641140384041825a0b2a01cc5bf1a3d00d601a868b0e8a1a24622817717520a44602949924de0cac1ae8b66806b1a2c3928689188a05dc5d485f12cd22d9c613867f02ae2c541c1806f100e0c9c0d14025aa2a1a141c08293004a47da013c24d2cd208a2012c087259d008e2a280c4804340748fb8f9d05260b6c3748afa803b0174a054001852a000200cc18d0001004e1208000800f08e40004005800200640098005030a1e1c20b805b0c5a001c0118021003a3abc0ae9146804743e40ae8e9a804300040038005030a1e1c0098019082e01041378ed90d5a3b7a00ec17523ce0b9c1638e350341001e0028185002600840568006803300040028027003a008c2d48013048217ec2d8800d030a1e1c11581cd00321a1c01284fb037a0a4417e4019801a06140d480190069008e013801d0026001401c8219030a08ac041868717de31d45a081b7012e03dc012401d8046093c14c829700720e0400e40398002001400981850f0e00e40218efd1c35010e0c28035812a00d201cc001000a004c0c287870432061418480350106386a011c001005e00140c280130f0e090400685a90bf6018410a81a90b6200640118309006b09340ba81a70069008e392803904324f84011403995ee01940e940238b5200e433d82a71fb6008c07b4039a3ae055c0b0402780020014120802f030e00040028241026e061410682190106015a009c005030a043c009814f082e0a3c11590d10071004e000810f000a0614120822b002613cc0678027030206f2013c027000a19ec00986250c5a08ac0c280e2804f00040029413030a14143c38643004e0114126804302fa3a12022c001000a009c12681852826004c27985050c86010c9f4909e808722a41424027808a00140c280268073000400281850f0e504c1788045004f01ac1744013821e00140c282f7295e004c102802e80271a0c30180cb0456144440f814d01221002008c0bb0389001611582470e6a08f40028011049e0a6414b8013003b543c14994e11c49004e000801d002200bc06b81cd0456091c11e824f031a00140098bc4803b035c1158247047a007415140118456091c0028013005e001411582470e6a1cc4a2981fd0412004200ec2830a920a82008c22b0c064c62002c22b048e08f406b800505ca01eca168011003a009c01c855519f500e601c85551701))) (q (ReplayFast.packedGroup 5 0x64003800b041a00f2005c007001a006c00e8b4a800f004c00d801900121834003807d162a0ca40058b4b05c2050ca0a838d035a2c6a005c68b2c19001e00c8009000e004c34587450e4a0004321942f208a04c4148817f0449001e0048019000e30fc69c80d70c860c44a0a802118e9001e0098015003200240008007003a0b140088c1d0622002c1cc401180260b1400086430de60044393802106223c0ca0a8c64804300ac05382452a1e53c4180959a803b00640048c490096050c12280488037086400c8009003a006c51d821902720c447ca94a3105230143ff833b048a087a00ec0010c8606cc004860d00321c943a2868b285e41140988c55044a009413f803a803706cc00c80091892012c0a18245071a0a440528a5e8013006c00c801d00420024b29822280130074000864300324bc400e80210036006400482128043007400c824902ea1bcc10c81390676494412680951b52406a00fc06b0189007600d82190032025457e8141294a2d9a00dc019003a006cb298009803200040ba82490de600240bb401b803a003400d8efd16c9006e306801d01e205d400081410026096400686430622505400d867d1dfa2df40c38c74803b007400c8b9b2ca6312200ec019003a1bcc1f38b66803b1a2c00c832904b25834b2981408027004c000401980e2006411f800d01ae2fbc3218311003e2fcc00e8efd175250545d9821f048a46bc3f2882d1f29007e1718bc2803b006414d817501ae19fc03883110c8618340788051003736ec6df81c280330064000864300262fdc5d4870500e20e545eb831100860b8c0418bef00362eccb3a9533050227c200dc07100c23c8c3ac81de803301c45fb80531751005e0c28000801f545c057803a800b0004002865a80171c9c00840098c8606c41868f008003000400780d7049a51b400286850526009413f950f003e015498296c30a2d000600486f30082003c12287250036000439689191062201ca78926f01a9000600d80010012010400782450cfa39f400587fd002e1c141948f19237207940e380992be60362005c00b00360064004822502ee266c602401b81ae0a4200cc0d70522003c126800f048a002405a801700821c9437988070e5a1ffc41487fd2372035c0e680190e961a2435186a72282526cb4e40198e0a49bc0bb40178ffa46e402094190012003c12280170e961c14603896302f1005e3fe91b90082506439280090de6201c39687ff10521a9c1e1819280030024020800f048a035c16f822b0dee00042d580b3002e0a4405a87fd23722004a0c8038802f000400582df0dca00dc0074001801600bc11e80090082) (q (ReplayFast.packedGroup 2 0x1c002801729ca0052003c005002e347c2a485b705e6309a000c0030326085c0008185003d000e00480070006085c13d80268007002c00c8007042e076400780f3001a000c0e3400f800e0064005821703b204e4004870704b20dd4b0a838d24a218343798745126e0a4400782a8801705dc003c02f0036) (ReplayFast.packedGroup 1 0x1400b8003000e000469f800d1a6900060028007000200649f08003002e00143928d35188a0bcc1ca85b124de096c41895a519d9001e00080190006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37034 : (runProg 6 (evenMask 217) (s37034,get4 s37034 0) p37034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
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
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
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
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h50 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,Z7166,(R u1 Z3 1)⟩,⟨(R u80 Z788 80),Z4523,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1703 65),(R Z5423 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2522 57),(R Z6538 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z190 u84 84),Z3752,Z7390,(R Z190 u84 84)⟩,⟨Z1023,(R Z4775 u107 107),Z1023,Z1023⟩,⟨Z1863,Z5586,Z1863,Z1863⟩,⟨(R u62 Z2792 62),Z6793,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4016 u107 107),Z7618,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1182,(R Z4940 u90 90),Z1182,Z1182⟩,⟨(R u71 Z2022 71),(R Z5766 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3029 57),(R Z6891 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 Z577 80),(R (R (R Z4292 u50 50) u90 90) u114 114),(R Z7754 u28 28),(R u80 Z577 80)⟩,⟨(R u126 Z1535 126),(R (R Z5268 u106 106) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2316 u46 46),Z6150,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3335,Z7025,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3610,(R Z7238 u28 28),(R u65 Z25 65)⟩,⟨(R u80 Z808 80),(R Z4582 u106 106),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R (R Z5464 u91 91) u106 106) u107 107),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2643,Z6653,Z2643,Z2643⟩⟩,⟨⟨Z270,Z3827,Z7515,Z270⟩,⟨Z1082,(R Z4806 u91 91),Z1082,Z1082⟩,⟨(R u117 Z1914 117),(R (R Z5638 u50 50) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2876 u120 120),Z6813,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4068,Z7673,(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),(R (R Z4985 u50 50) u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2079 u120 120),(R (R (R Z5805 u50 50) u107 107) u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3121 u108 108),Z6916,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z632,(R Z4339 u91 91),Z7800,Z632⟩,⟨Z1574,(R (R Z5315 u90 90) u91 91),Z1574,Z1574⟩,⟨(R Z2347 u125 125),Z6271,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z7050,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7284,(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R Z4619 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),(R Z5492 u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2665,Z6731,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),Z3868,Z7539,(R u7 Z304 7)⟩,⟨Z1116,(R Z4849 u106 106),Z1116,Z1116⟩,⟨Z1960,(R Z5679 u107 107),Z1960,Z1960⟩,⟨(R u57 Z2936 57),(R Z6841 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z463,(R Z4192 u90 90),Z7703,Z463⟩,⟨Z1358,(R (R Z5036 u50 50) u114 114),Z1358,Z1358⟩,⟨(R u44 Z2197 44),(R (R Z5862 u50 50) u114 114),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u126 Z3209 126),(R Z6961 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4383 u106 106),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1606,(R Z5351 u90 90),Z1606,Z1606⟩,⟨Z2415,(R Z6409 u28 28),Z2415,Z2415⟩,⟨Z3441,Z7101,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,Z7348,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),Z4671,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 Z1832 44),(R (R Z5526 u50 50) u114 114),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u117 Z2746 117),Z6750,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z326 71),Z3975,(R Z7590 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R Z4877 u50 50) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),(R Z5718 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z6863,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z518,(R (R Z4231 u50 50) u114 114),(R Z7735 u28 28),Z518⟩,⟨(R Z1471 u30 30),(R (R Z5213 u91 91) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2255 44),Z6026,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3260 u125 125),(R Z6992 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),Z4443,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1651 80),(R (R Z5383 u90 90) u107 107),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2451,Z6471,Z2451,Z2451⟩,⟨Z3505,(R Z7134 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,Z7203,(R u1 Z13 1)⟩,⟨(R u80 Z795 80),Z4551,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1734,(R Z5432 u91 91),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6563 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3757,Z7490,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u53 53),Z4779,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1868 u108 108),Z5607,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2825,Z6797,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4026 u50 50) u114 114),(R Z7633 u28 28),(R u71 Z366 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z4950 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u56 Z2044 56),(R Z5773 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3034 57),Z6895,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4316 u91 91),(R Z7760 u28 28),(R u80 Z584 80)⟩,⟨(R u126 Z1546 126),(R Z5276 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2321,Z6178,Z2321,Z2321⟩,⟨Z3351,Z7034,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7248 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4590 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,(R (R Z5471 u91 91) u106 106),Z1782,Z1782⟩,⟨Z2647,Z6682,Z2647,Z2647⟩⟩,⟨⟨Z288,Z3832,Z7520,Z288⟩,⟨(R Z1098 u30 30),Z4821,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1928,Z5652,Z1928,Z1928⟩,⟨(R u56 Z2884 56),Z6823,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4084 u106 106),Z7679,(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z4996 u50 50) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z5818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6921,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z641,(R Z4344 u91 91),Z7824,Z641⟩,⟨Z1582,(R (R (R (R Z5321 u50 50) u90 90) u91 91) u114 114),Z1582,Z1582⟩,⟨(R u126 Z2388 126),Z6359,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,Z7063,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,Z7314,(R u1 Z45 1)⟩,⟨(R u20 Z875 20),(R (R Z4627 u50 50) u114 114),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u44 Z1820 44),(R (R (R Z5498 u50 50) u91 91) u114 114),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6736,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 Z308 7),Z3876,Z7552,(R u7 Z308 7)⟩,⟨Z1123,(R Z4861 u106 106),Z1123,Z1123⟩,⟨Z1966,(R (R Z5687 u50 50) u114 114),Z1966,Z1966⟩,⟨(R u57 Z2940 57),(R Z6846 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z487 u90 90),Z4200,Z7712,(R Z487 u90 90)⟩,⟨(R Z1365 u28 28),(R (R Z5045 u50 50) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2243 44),Z5966,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3232 u64 64),Z6969,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z684,Z4391,Z684,Z684⟩,⟨Z1633,(R (R (R Z5357 u50 50) u90 90) u114 114),Z1633,Z1633⟩,⟨Z2426,Z6422,Z2426,Z2426⟩,⟨Z3447,Z7112,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3708,(R Z7356 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z971 20),(R (R Z4687 u50 50) u114 114),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u44 Z1836 44),(R (R Z5542 u106 106) u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u117 Z2757 117),(R Z6754 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z330 71),Z3984,(R Z7595 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z4887,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R (R Z5732 u50 50) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6869,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4259 u90 90),(R Z7740 u28 28),(R (R Z543 u91 91) u107 107)⟩,⟨Z1476,(R Z5225 u106 106),Z1476,Z1476⟩,⟨(R u44 Z2259 44),(R Z6062 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u126 Z3294 126),(R Z6996 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4462,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1663 1),(R (R Z5389 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u44 Z2459 44),(R Z6494 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3519,Z7140,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,Z7216,(R u1 Z17 1)⟩,⟨(R u80 Z799 80),(R Z4559 u106 106),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1738 u50 50),(R Z5436 u91 91),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2619,Z6622,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3784,Z7495,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1056 117),(R (R (R Z4793 u50 50) u90 90) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1893,(R Z5617 u107 107),Z1893,Z1893⟩,⟨(R Z2851 u53 53),Z6801,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z370 71),Z4046,(R Z7647 u28 28),(R u71 Z370 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z4957 u91 91) u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2058,(R Z5782 u106 106),Z2058,Z2058⟩,⟨Z3071,Z6900,Z3071,Z3071⟩⟩,⟨⟨Z599,(R Z4327 u91 91),(R Z7767 u28 28),Z599⟩,⟨Z1556,(R (R Z5286 u50 50) u114 114),Z1556,Z1556⟩,⟨Z2332,Z6202,Z2332,Z2332⟩,⟨Z3359,Z7039,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,(R Z7254 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R Z4595 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R (R (R (R Z5475 u50 50) u91 91) u107 107) u114 114),Z1790,Z1790⟩,⟨Z2655,Z6713,Z2655,Z2655⟩⟩,⟨⟨Z292,Z3854,(R Z7526 u28 28),Z292⟩,⟨Z1105,(R (R Z4832 u50 50) u114 114),Z1105,Z1105⟩,⟨(R Z1948 u46 46),(R Z5665 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2891 56),Z6832,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z450,Z4091,(R Z7691 u28 28),Z450⟩,⟨(R u121 Z1279 121),(R (R (R Z5015 u50 50) u106 106) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),(R (R Z5827 u50 50) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),Z6926,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z651,(R Z4350 u91 91),Z651,Z651⟩,⟨Z1594,(R Z5332 u90 90),Z1594,Z1594⟩,⟨Z2401,Z6378,Z2401,Z2401⟩,⟨Z3420,Z7088,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,Z7332,(R u65 Z65 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4648,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1824,(R Z5511 u106 106),Z1824,Z1824⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6740,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 Z317 7),Z3880,Z7579,(R u7 Z317 7)⟩,⟨Z1127,(R Z4867 u106 106),Z1127,Z1127⟩,⟨Z1972,(R (R Z5696 u50 50) u114 114),Z1972,Z1972⟩,⟨(R u57 Z2944 57),Z6851,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4216 u106 106),Z7718,(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5195 u90 90),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u44 Z2247 44),(R Z5990 u28 28),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3246,Z6976,Z3246,Z3246⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4400 u50 50) u114 114),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1639,(R Z5372 u90 90),Z1639,Z1639⟩,⟨Z2431,Z6430,Z2431,Z2431⟩,⟨Z3454,Z7122,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3729,Z7364,Z141⟩,⟨(R u20 Z977 20),(R Z4736 u91 91),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1847,(R Z5558 u107 107),Z1847,Z1847⟩,⟨(R (R u117 Z2766 117) u125 125),Z6758,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z334,Z3995,Z7602,Z334⟩,⟨(R u71 Z1165 71),(R (R Z4893 u50 50) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),(R (R Z5742 u50 50) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6875,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z548,(R (R Z4275 u90 90) u106 106),(R Z7745 u28 28),Z548⟩,⟨Z1487,Z5240,Z1487,Z1487⟩,⟨(R u44 Z2263 44),Z6099,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R Z3315 u120 120),Z7004,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4478 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R Z5401 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2488,Z6502,Z2488,Z2488⟩,⟨Z3525,Z7152,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7224,(R u65 Z21 65)⟩,⟨(R u80 Z804 80),(R Z4564 u106 106),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1760 u106 106),(R (R (R Z5448 u50 50) u91 91) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2632,Z6641,Z2632,Z2632⟩⟩,⟨⟨Z247,Z3823,Z7506,Z247⟩,⟨Z1070,(R Z4800 u91 91),Z1070,Z1070⟩,⟨Z1902,(R (R Z5626 u50 50) u114 114),Z1902,Z1902⟩,⟨(R u117 Z2865 117),Z6809,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4060 u90 90),Z7654,(R u1 Z398 1)⟩,⟨Z1222,Z4967,Z1222,Z1222⟩,⟨Z2071,(R Z5797 u107 107),Z2071,Z2071⟩,⟨Z3115,(R Z6907 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z625,(R (R Z4332 u91 91) u106 106),Z7782,Z625⟩,⟨Z1564,(R (R Z5301 u50 50) u114 114),Z1564,Z1564⟩,⟨(R Z2342 u125 125),Z6226,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3376,(R Z7043 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,Z7259,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z4602 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,(R (R (R Z5482 u50 50) u91 91) u114 114),Z1797,Z1797⟩,⟨Z2661,Z6720,Z2661,Z2661⟩⟩,⟨⟨Z296,Z3861,Z7531,Z296⟩,⟨Z1112,Z4842,Z1112,Z1112⟩,⟨Z1954,(R Z5672 u107 107),Z1954,Z1954⟩,⟨(R (R u56 Z2902 56) u64 64),Z6837,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z459,Z4102,(R Z7696 u28 28),Z459⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5023 u50 50) u107 107) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),(R (R Z5842 u50 50) u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3205 126),Z6931,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4371,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1602 u91 91),(R (R Z5343 u90 90) u107 107),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2408,Z6398,Z2408,Z2408⟩,⟨Z3427,Z7096,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3674,Z7338,(R u65 Z69 65)⟩,⟨(R u20 Z926 20),Z4654,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1828,Z5516,Z1828,Z1828⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6745,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z3884,Z7585,(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z4871 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1976,(R Z5710 u106 106),Z1976,Z1976⟩,⟨(R u121 Z2949 121),Z6858,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z503,Z4223,Z7725,Z503⟩,⟨Z1447,(R (R (R Z5202 u50 50) u90 90) u114 114),Z1447,Z1447⟩,⟨(R u44 Z2251 44),Z6006,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3256,(R Z6982 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z703,(R Z4434 u107 107),Z703,Z703⟩,⟨(R u80 Z1644 80),(R (R Z5377 u90 90) u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2443,Z6450,Z2443,Z2443⟩,⟨Z3498,(R Z7128 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z182,Z3738,Z7383,Z182⟩,⟨(R u20 Z986 20),Z4749,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1854,(R (R Z5572 u50 50) u114 114),Z1854,Z1854⟩,⟨(R (R u117 Z2771 117) u125 125),Z6766,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4008,Z7607,(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z4924,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),(R (R Z5759 u106 106) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),Z6887,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R (R Z4280 u90 90) u107 107),(R Z7749 u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R Z1497 u125 125),Z5246,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2268 44),Z6126,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3323,Z7020,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z749 71),Z4510,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z5418 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2500 80),Z6522,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3533,Z7160,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R Z7178 u28 28),(R u1 Z5 1)⟩,⟨(R u80 Z790 80),Z4527,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u65 Z1704 65),(R Z5424 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6542 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z191 u84 84),Z3753,Z7391,(R Z191 u84 84)⟩,⟨Z1044,Z4776,Z1044,Z1044⟩,⟨(R Z1865 u108 108),(R (R Z5592 u50 50) u114 114),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6794,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4020,Z7620,(R u71 Z363 71)⟩,⟨(R u20 Z1183 20),(R (R Z4943 u90 90) u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2023 71),(R Z5767 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3030 57),Z6892,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4294 u90 90),(R Z7756 u28 28),(R u80 Z578 80)⟩,⟨(R u126 Z1536 126),(R Z5269 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2318 u46 46),Z6158,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3337,Z7026,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,Z7239,(R u65 Z26 65)⟩,⟨(R u80 Z809 80),(R Z4584 u106 106),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1765,(R (R Z5465 u91 91) u106 106),Z1765,Z1765⟩,⟨Z2644,Z6661,Z2644,Z2644⟩⟩,⟨⟨Z272,Z3828,Z7516,Z272⟩,⟨Z1088,(R (R (R Z4807 u50 50) u91 91) u114 114),Z1088,Z1088⟩,⟨Z1919,(R (R Z5641 u50 50) u114 114),Z1919,Z1919⟩,⟨(R u56 Z2879 56),Z6815,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4071,Z7675,(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4991,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2080 u120 120),(R (R (R Z5806 u50 50) u107 107) u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3123 u108 108),Z6918,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z635,(R Z4340 u91 91),Z7801,Z635⟩,⟨Z1577,(R (R Z5316 u90 90) u91 91),Z1577,Z1577⟩,⟨(R u126 Z2377 126),Z6286,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,Z7055,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,Z7308,(R u1 Z42 1)⟩,⟨Z859,(R Z4620 u107 107),Z859,Z859⟩,⟨(R Z1817 u107 107),(R Z5493 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2666,Z6732,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z305 7),Z3873,Z7547,(R u7 Z305 7)⟩,⟨Z1118,(R (R Z4853 u50 50) u114 114),Z1118,Z1118⟩,⟨Z1961,Z5680,Z1961,Z1961⟩,⟨(R u57 Z2937 57),(R Z6842 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z464,(R Z4195 u91 91),Z7705,Z464⟩,⟨Z1360,Z5037,Z1360,Z1360⟩,⟨(R u44 Z2198 44),Z5954,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6964,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u80 Z681 80),(R Z4384 u106 106),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5353 u90 90) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2420,(R Z6410 u28 28),Z2420,Z2420⟩,⟨Z3443,Z7102,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3690,Z7350,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z967 u84 84) u91 91),Z4672,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u44 Z1833 44),Z5530,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u117 Z2748 117),Z6751,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z327 71),Z3976,(R Z7591 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z4882,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),(R (R (R Z5719 u50 50) u107 107) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z6864,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z519,Z4247,(R Z7736 u28 28),Z519⟩,⟨(R Z1472 u30 30),(R Z5214 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2256 44),Z6030,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3261 u125 125),(R Z6993 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4446 u50 50) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1652 80),(R (R (R (R Z5384 u50 50) u90 90) u107 107) u114 114),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2452 u107 107),Z6482,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3509,(R Z7135 u28 28),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,Z7204,(R u1 Z14 1)⟩,⟨(R u80 Z796 80),(R (R Z4554 u106 106) u107 107),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1735 u50 50),(R (R Z5433 u91 91) u106 106),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6566 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3759,(R Z7491 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R (R Z4784 u90 90) u91 91),Z1051,Z1051⟩,⟨(R Z1869 u108 108),(R (R (R Z5611 u50 50) u106 106) u114 114),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2830 56),Z6798,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4030,Z7637,(R u71 Z367 71)⟩,⟨Z1196,(R Z4952 u91 91),Z1196,Z1196⟩,⟨(R u56 Z2047 56),(R (R (R Z5774 u50 50) u106 106) u114 114),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3045 121),Z6896,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z586,(R Z4318 u91 91),(R Z7761 u28 28),Z586⟩,⟨(R Z1547 u90 90),(R Z5277 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2323,Z6182,Z2323,Z2323⟩,⟨Z3352,Z7035,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R Z7250 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z4591 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R (R Z5472 u91 91) u106 106),Z1787,Z1787⟩,⟨Z2648,Z6686,Z2648,Z2648⟩⟩,⟨⟨Z289,Z3833,(R Z7522 u28 28),Z289⟩,⟨(R Z1100 u30 30),Z4825,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1931,(R Z5653 u106 106),Z1931,Z1931⟩,⟨(R u56 Z2885 56),(R Z6829 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4086 u107 107),(R Z7688 u28 28),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5006 u50 50) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z5822,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3181 62),(R Z6922 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z646,(R (R (R Z4346 u50 50) u91 91) u114 114),Z7825,Z646⟩,⟨Z1583,(R (R Z5326 u90 90) u91 91),Z1583,Z1583⟩,⟨(R u126 Z2390 126),(R Z6362 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,Z7082,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,Z7320,(R u65 Z62 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4628 u50 50) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1821,(R Z5502 u91 91),Z1821,Z1821⟩,⟨(R u20 Z2675 20),Z6737,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z309 7),Z3877,(R Z7568 u28 28),(R u7 Z309 7)⟩,⟨Z1124,(R (R (R Z4862 u50 50) u106 106) u114 114),Z1124,Z1124⟩,⟨Z1968,Z5691,Z1968,Z1968⟩,⟨(R u57 Z2941 57),(R Z6847 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z488 u106 106),Z4203,Z7713,(R Z488 u106 106)⟩,⟨Z1439,(R (R Z5046 u50 50) u114 114),Z1439,Z1439⟩,⟨(R u44 Z2244 44),Z5974,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3233 u64 64),Z6970,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z686,Z4394,Z686,Z686⟩,⟨(R u80 Z1635 80),(R Z5361 u90 90),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2427,Z6425,Z2427,Z2427⟩,⟨Z3449,Z7113,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3713,(R Z7357 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z973 20),(R (R Z4688 u50 50) u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1837,(R (R (R Z5545 u50 50) u106 106) u114 114),Z1837,Z1837⟩,⟨(R u117 Z2758 117),Z6755,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z3988 u90 90),(R Z7596 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z4888,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),Z5736,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6871,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4260 u90 90),(R Z7741 u28 28),(R (R Z544 u91 91) u107 107)⟩,⟨Z1479,(R Z5226 u107 107),Z1479,Z1479⟩,⟨(R u44 Z2260 44),Z6079,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u126 Z3302 126),(R Z6999 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4466,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5391 u50 50) u90 90) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6495 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3521,Z7145,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R Z7217 u28 28),(R u1 Z18 1)⟩,⟨(R u80 Z800 80),(R Z4560 u106 106),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1739,(R (R (R Z5437 u50 50) u91 91) u114 114),Z1739,Z1739⟩,⟨Z2620,Z6626,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3787,Z7496,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1058 117),(R Z4794 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1894 u53 53),(R (R (R Z5619 u50 50) u107 107) u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2862 117),Z6804,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z387,Z4048,(R Z7649 u28 28),Z387⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z4959 u91 91),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2061,(R (R (R Z5790 u50 50) u107 107) u114 114),Z2061,Z2061⟩,⟨(R (R Z3093 u28 28) u64 64),Z6903,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z609,(R Z4328 u91 91),(R Z7768 u28 28),Z609⟩,⟨Z1557,(R (R Z5292 u50 50) u114 114),Z1557,Z1557⟩,⟨Z2334,Z6206,Z2334,Z2334⟩,⟨Z3372,Z7040,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R Z7255 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R Z4596 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R (R Z5476 u91 91) u107 107),Z1791,Z1791⟩,⟨Z2656,Z6717,Z2656,Z2656⟩⟩,⟨⟨Z293,Z3858,(R Z7528 u28 28),Z293⟩,⟨Z1108,Z4837,Z1108,Z1108⟩,⟨Z1951,(R (R (R Z5666 u50 50) u106 106) u114 114),Z1951,Z1951⟩,⟨(R u56 Z2897 56),Z6833,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z452,Z4095,(R Z7692 u28 28),Z452⟩,⟨(R u121 Z1280 121),(R Z5016 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z5831,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3202 126),Z6927,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z652,(R Z4364 u91 91),Z652,Z652⟩,⟨Z1595,(R (R (R Z5334 u50 50) u90 90) u114 114),Z1595,Z1595⟩,⟨Z2402,Z6382,Z2402,Z2402⟩,⟨Z3422,Z7089,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R Z7333 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z4650 u50 50) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1825,(R Z5512 u107 107),Z1825,Z1825⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6741,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z318 71),Z3881,Z7581,(R u71 Z318 71)⟩,⟨Z1128,(R Z4868 u107 107),Z1128,Z1128⟩,⟨Z1973,(R (R Z5697 u50 50) u114 114),Z1973,Z1973⟩,⟨(R u57 Z2946 57),Z6853,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4218 u107 107),Z7720,(R (R Z492 u90 90) u106 106)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5196 u90 90),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2248 44),Z5994,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3247,Z6979,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z691 80),Z4419,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u80 Z1640 80),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2435,Z6431,Z2435,Z2435⟩,⟨Z3455,Z7123,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3733,Z7365,(R u20 Z158 20)⟩,⟨(R u20 Z980 20),(R Z4742 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1848,(R (R Z5560 u50 50) u114 114),Z1848,Z1848⟩,⟨(R (R u117 Z2767 117) u125 125),Z6759,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z3996,Z7603,(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z4897,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),(R (R Z5754 u106 106) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6876,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4276 u90 90) u106 106),(R Z7746 u28 28),(R u44 Z550 44)⟩,⟨Z1490,(R (R Z5241 u50 50) u114 114),Z1490,Z1490⟩,⟨(R u44 Z2264 44),Z6102,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3317,Z7006,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z745 71),Z4483,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5403 u50 50) u90 90) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u80 Z2489 80),Z6506,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3527,Z7153,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z7227,(R u65 Z22 65)⟩,⟨(R u80 Z805 80),(R (R (R Z4566 u50 50) u106 106) u114 114),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1761 u114 114),(R (R Z5455 u91 91) u107 107),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2635,Z6642,Z2635,Z2635⟩⟩,⟨⟨Z267,Z3824,(R Z7512 u28 28),Z267⟩,⟨Z1076,(R (R Z4803 u91 91) u106 106),Z1076,Z1076⟩,⟨(R u117 Z1903 117),Z5630,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2866 117),Z6810,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4063 u91 91),Z7657,(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),(R (R Z4973 u50 50) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2074,(R Z5800 u107 107),Z2074,Z2074⟩,⟨(R Z3118 u108 108),Z6908,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z628,(R (R Z4334 u91 91) u107 107),Z7785,Z628⟩,⟨Z1565,(R (R Z5302 u50 50) u114 114),Z1565,Z1565⟩,⟨(R Z2344 u125 125),Z6245,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3378,Z7044,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,Z7262,(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R Z4614 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),(R Z5486 u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2662,(R Z6721 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z297,Z3862,Z7533,Z297⟩,⟨Z1113,(R (R Z4843 u50 50) u114 114),Z1113,Z1113⟩,⟨Z1956,(R Z5673 u107 107),Z1956,Z1956⟩,⟨(R (R u56 Z2903 56) u64 64),Z6838,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z460,Z4119,Z7698,Z460⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5024 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2191 44),Z5846,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u126 Z3206 126),Z6950,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4375,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1603,(R Z5344 u90 90),Z1603,Z1603⟩,⟨Z2411,Z6405,Z2411,Z2411⟩,⟨Z3428,(R Z7097 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,Z7340,(R u65 Z70 65)⟩,⟨Z943,Z4666,Z943,Z943⟩,⟨(R u44 Z1829 44),Z5519,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6746,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z3885,Z7586,(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z4874 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R (R (R Z5711 u50 50) u106 106) u114 114),Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z6860,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z514,Z4224,Z7730,Z514⟩,⟨Z1461,(R Z5207 u90 90),Z1461,Z1461⟩,⟨(R u44 Z2252 44),Z6010,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3257,Z6986,Z3257,Z3257⟩⟩,⟨⟨Z705,(R Z4435 u107 107),Z705,Z705⟩,⟨(R u80 Z1646 80),(R (R Z5380 u90 90) u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2448 u107 107),Z6462,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3500,(R Z7130 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z185,Z3739,Z7385,Z185⟩,⟨(R u20 Z989 20),(R Z4768 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1856,(R (R Z5575 u50 50) u114 114),Z1856,Z1856⟩,⟨Z2772,Z6767,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z341 7),(R Z4010 u106 106),Z7612,(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R Z4927 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),(R (R Z5760 u106 106) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z6888,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4283 u90 90),(R Z7751 u28 28),(R u80 Z573 80)⟩,⟨(R Z1498 u125 125),(R (R Z5252 u50 50) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2295,(R Z6130 u28 28),Z2295,Z2295⟩,⟨Z3326,Z7021,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z751 71),(R Z4515 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5420 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u108 108),Z6523,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3534,Z7162,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3569,Z7182,(R u1 Z7 1)⟩,⟨(R u80 Z791 80),(R (R Z4531 u50 50) u114 114),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1712,(R (R (R Z5425 u50 50) u91 91) u114 114),Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R Z6550 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z192 u84 84),Z3754,Z7396,(R Z192 u84 84)⟩,⟨(R Z1046 u53 53),Z4777,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1866 u108 108),Z5601,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6795,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4022,Z7621,(R u71 Z364 71)⟩,⟨(R u20 Z1187 20),(R (R (R Z4946 u50 50) u90 90) u114 114),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2030,(R (R (R Z5768 u50 50) u106 106) u114 114),Z2030,Z2030⟩,⟨(R u57 Z3031 57),Z6893,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z580,(R Z4311 u90 90),(R Z7757 u28 28),Z580⟩,⟨(R u126 Z1541 126),(R (R (R Z5271 u50 50) u106 106) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2319 u46 46),Z6162,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3339,Z7028,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,Z7242,(R u65 Z27 65)⟩,⟨(R u80 Z810 80),(R Z4586 u106 106),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1766,(R (R Z5466 u91 91) u106 106),Z1766,Z1766⟩,⟨Z2645,Z6666,Z2645,Z2645⟩⟩,⟨⟨Z285,Z3829,Z7517,Z285⟩,⟨Z1095,(R Z4812 u91 91),Z1095,Z1095⟩,⟨Z1924,(R (R Z5642 u50 50) u114 114),Z1924,Z1924⟩,⟨(R u56 Z2881 56),Z6816,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4079,Z7676,(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4992 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),(R Z5810 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6919,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z637,(R Z4342 u91 91),Z7810,Z637⟩,⟨Z1579,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1579,Z1579⟩,⟨(R u126 Z2382 126),Z6350,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,Z7057,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,Z7309,(R u1 Z43 1)⟩,⟨Z864,Z4623,Z864,Z864⟩,⟨Z1818,(R (R (R Z5494 u50 50) u91 91) u114 114),Z1818,Z1818⟩,⟨(R u56 Z2671 56),Z6734,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z306 7),Z3874,Z7549,(R u7 Z306 7)⟩,⟨Z1119,Z4857,Z1119,Z1119⟩,⟨Z1962,(R (R Z5681 u50 50) u114 114),Z1962,Z1962⟩,⟨(R u57 Z2938 57),(R Z6843 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z467,(R Z4196 u91 91),Z7706,Z467⟩,⟨(R Z1363 u28 28),Z5040,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2202,Z5958,Z2202,Z2202⟩,⟨Z3211,Z6965,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z682 80),(R Z4386 u107 107),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5354 u90 90) u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2422,(R Z6411 u28 28),Z2422,Z2422⟩,⟨Z3445,Z7104,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3691,(R Z7354 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4674 u50 50) u114 114),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1834,(R (R Z5536 u50 50) u114 114),Z1834,Z1834⟩,⟨(R u117 Z2749 117),Z6752,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z328 71),Z3982,(R Z7592 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z4883 u50 50) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R Z5724 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z6866,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4251,(R Z7738 u28 28),(R Z540 u91 91)⟩,⟨Z1473,(R Z5215 u91 91),Z1473,Z1473⟩,⟨(R u44 Z2257 44),Z6050,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u126 Z3291 126),(R Z6994 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4447 u50 50) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1654,(R (R Z5385 u90 90) u107 107),Z1654,Z1654⟩,⟨(R Z2453 u107 107),Z6490,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3512,(R Z7136 u28 28),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z7207,(R u1 Z15 1)⟩,⟨(R u80 Z797 80),(R (R Z4555 u106 106) u107 107),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1736 u50 50),(R (R Z5434 u91 91) u107 107),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2613,Z6602,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,Z7493,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z4789 u90 90) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1870 u108 108),(R Z5615 u106 106),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2832 56),Z6799,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4042,(R Z7645 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u56 Z1197 56),(R Z4953 u91 91),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2052,(R (R (R Z5777 u50 50) u106 106) u114 114),Z2052,Z2052⟩,⟨(R u121 Z3046 121),Z6898,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z589 80),(R Z4319 u91 91),(R Z7762 u28 28),(R u80 Z589 80)⟩,⟨Z1553,(R (R (R Z5279 u50 50) u107 107) u114 114),Z1553,Z1553⟩,⟨Z2325,Z6190,Z2325,Z2325⟩,⟨Z3353,Z7036,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R Z7251 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z4592 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R (R Z5473 u91 91) u107 107),Z1788,Z1788⟩,⟨Z2649,Z6702,Z2649,Z2649⟩⟩,⟨⟨Z290,Z3835,(R Z7524 u28 28),Z290⟩,⟨(R Z1102 u30 30),Z4827,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1937,(R (R Z5657 u50 50) u114 114),Z1937,Z1937⟩,⟨(R u56 Z2888 56),Z6830,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z436,(R Z4087 u107 107),(R Z7689 u28 28),Z436⟩,⟨(R u57 Z1244 57),(R (R Z5012 u106 106) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2100 57),(R (R Z5823 u50 50) u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6923,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z647,(R (R (R Z4347 u50 50) u91 91) u114 114),Z7846,Z647⟩,⟨Z1588,(R Z5327 u90 90),Z1588,Z1588⟩,⟨(R u126 Z2394 126),Z6370,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3413,Z7084,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R Z7322 u28 28),(R u65 Z63 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4646,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1822,(R Z5508 u91 91),Z1822,Z1822⟩,⟨(R u20 Z2676 20),(R Z6738 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z315 7),Z3878,Z7572,(R u7 Z315 7)⟩,⟨Z1125,(R Z4863 u106 106),Z1125,Z1125⟩,⟨Z1969,Z5692,Z1969,Z1969⟩,⟨(R u57 Z2942 57),Z6849,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4211,Z7715,(R (R Z489 u90 90) u106 106)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5193 u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2245 44),Z5978,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3234 u64 64),Z6973,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z687,Z4396,Z687,Z687⟩,⟨Z1637,(R (R Z5364 u90 90) u107 107),Z1637,Z1637⟩,⟨Z2429,Z6426,Z2429,Z2429⟩,⟨Z3451,(R Z7118 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3715,(R Z7359 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z974 20),(R (R Z4691 u50 50) u114 114),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u44 Z1838 44),(R Z5550 u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u117 Z2761 117),Z6756,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z3990 u91 91),Z7599,(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z4889 u50 50) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),(R (R Z5738 u50 50) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6872,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4263 u90 90),(R Z7742 u28 28),(R (R Z545 u91 91) u107 107)⟩,⟨Z1484,(R (R Z5229 u50 50) u114 114),Z1484,Z1484⟩,⟨(R u44 Z2261 44),Z6097,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u126 Z3303 126),Z7002,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4467,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1672 1),(R Z5395 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,Z6497,Z2482,Z2482⟩,⟨Z3522,Z7146,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,Z7221,(R u65 Z19 65)⟩,⟨(R u80 Z802 80),(R Z4562 u106 106),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1751,(R Z5438 u91 91),Z1751,Z1751⟩,⟨Z2623,Z6633,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3789,Z7499,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1064 117),(R Z4797 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1897 u53 53),(R Z5624 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2863 117),Z6807,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4055,(R Z7650 u28 28),(R u1 Z389 1)⟩,⟨(R u56 Z1202 56),(R (R (R Z4960 u50 50) u91 91) u114 114),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2067,(R Z5791 u107 107),Z2067,Z2067⟩,⟨Z3102,Z6905,Z3102,Z3102⟩⟩,⟨⟨Z620,(R (R Z4330 u91 91) u106 106),Z7777,Z620⟩,⟨Z1560,Z5297,Z1560,Z1560⟩,⟨Z2336,Z6210,Z2336,Z2336⟩,⟨Z3373,Z7041,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R Z7256 u28 28),Z35⟩,⟨(R u65 Z845 65),(R (R (R Z4598 u50 50) u107 107) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1792,(R (R Z5480 u91 91) u107 107),Z1792,Z1792⟩,⟨Z2658,Z6718,Z2658,Z2658⟩⟩,⟨⟨Z294,Z3859,(R Z7529 u28 28),Z294⟩,⟨Z1109,(R Z4839 u106 106),Z1109,Z1109⟩,⟨Z1952,(R Z5670 u106 106),Z1952,Z1952⟩,⟨(R (R u56 Z2899 56) u64 64),Z6834,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4099 u50 50) u114 114),(R Z7694 u28 28),Z453⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5019 u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5838 u50 50) u114 114),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3203 126),Z6929,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z657,(R Z4366 u91 91),Z657,Z657⟩,⟨(R Z1600 u91 91),(R Z5339 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2404,Z6390,Z2404,Z2404⟩,⟨Z3424,Z7090,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,Z7336,(R u65 Z67 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4651 u50 50) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u44 Z1826 44),Z5514,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2700,Z6742,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z319 71),Z3882,Z7582,(R u71 Z319 71)⟩,⟨Z1129,(R Z4869 u107 107),Z1129,Z1129⟩,⟨Z1974,Z5700,Z1974,Z1974⟩,⟨(R u57 Z2947 57),Z6854,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,(R Z4219 u107 107),Z7721,Z493⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5198 u90 90) u106 106),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u44 Z2249 44),Z5998,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3254,Z6980,Z3254,Z3254⟩⟩,⟨⟨(R u80 Z692 80),Z4427,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1642 80),(R (R Z5375 u90 90) u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2437,Z6442,Z2437,Z2437⟩,⟨Z3456,Z7125,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3735,Z7372,(R u20 Z161 20)⟩,⟨(R u20 Z982 20),(R (R Z4745 u50 50) u114 114),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1850,(R (R Z5566 u50 50) u114 114),Z1850,Z1850⟩,⟨(R (R u117 Z2769 117) u125 125),Z6761,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z3999,Z7605,(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z4921 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),(R (R (R (R Z5755 u50 50) u106 106) u107 107) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6884,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4278 u90 90) u107 107),(R Z7747 u28 28),(R u44 Z555 44)⟩,⟨(R Z1495 u125 125),Z5242,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2266 44),Z6114,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3319,Z7016,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z746 71),Z4486,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5406 u50 50) u90 90) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2490 80),Z6510,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3528,Z7155,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3606,Z7232,(R u65 Z23 65)⟩,⟨(R u80 Z806 80),(R (R (R Z4567 u50 50) u106 106) u114 114),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R (R Z5458 u50 50) u91 91) u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2640,Z6646,Z2640,Z2640⟩⟩,⟨⟨Z268,Z3825,Z7513,Z268⟩,⟨Z1077,(R (R Z4804 u91 91) u107 107),Z1077,Z1077⟩,⟨(R u117 Z1905 117),(R (R Z5632 u50 50) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2868,Z6811,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z418 65),(R Z4064 u91 91),Z7661,(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4981 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),(R Z5801 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3119,Z6911,Z3119,Z3119⟩⟩,⟨⟨Z629,(R (R Z4335 u91 91) u107 107),Z7789,Z629⟩,⟨Z1566,(R (R Z5313 u90 90) u91 91),Z1566,Z1566⟩,⟨(R Z2345 u125 125),Z6247,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3380,Z7047,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z7278,(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R Z4616 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R Z5487 u91 91),Z1814,Z1814⟩,⟨Z2663,Z6724,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z302 7),Z3864,Z7534,(R u7 Z302 7)⟩,⟨Z1114,Z4847,Z1114,Z1114⟩,⟨Z1957,(R (R (R Z5674 u50 50) u107 107) u114 114),Z1957,Z1957⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6839 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z461,Z4120,Z7699,Z461⟩,⟨Z1353,(R Z5027 u107 107),Z1353,Z1353⟩,⟨(R u44 Z2194 44),(R (R Z5855 u50 50) u114 114),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3207 126),Z6953,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4379,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1604 u91 91),(R (R (R Z5346 u50 50) u90 90) u114 114),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2412,Z6406,Z2412,Z2412⟩,⟨Z3430,Z7098,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,Z7342,(R u65 Z71 65)⟩,⟨Z956,Z4668,Z956,Z956⟩,⟨Z1830,(R Z5522 u106 106),Z1830,Z1830⟩,⟨(R (R Z2716 u84 84) u114 114),Z6747,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z324 71),Z3886,(R Z7588 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z4875 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R Z5712 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z6861,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z515,Z4227,(R Z7733 u28 28),Z515⟩,⟨(R Z1469 u30 30),(R Z5209 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2253 44),Z6018,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3258 u125 125),Z6987,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z716 7),Z4439,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1649 80),(R (R Z5381 u90 90) u106 106),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2449 u107 107),Z6466,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3501,(R Z7131 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3741,Z7386,(R Z188 u84 84)⟩,⟨(R (R u20 Z992 20) u28 28),Z4771,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1857,(R (R Z5576 u50 50) u114 114),Z1857,Z1857⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6768,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4012 u106 106),Z7613,(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R (R Z4931 u50 50) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),(R (R (R Z5762 u50 50) u106 106) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z6889,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z574,(R Z4284 u90 90),(R Z7752 u28 28),Z574⟩,⟨(R Z1499 u125 125),Z5261,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2310,Z6142,Z2310,Z2310⟩,⟨Z3328,Z7022,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z785 80),(R Z4516 u106 106),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u65 Z1700 65),(R (R Z5421 u91 91) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z6526,Z2507,Z2507⟩,⟨Z3563,Z7164,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3570,Z7202,(R u1 Z12 1)⟩,⟨(R u80 Z794 80),(R (R Z4532 u50 50) u114 114),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1723,(R Z5426 u91 91),Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R Z6562 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z194,Z3756,Z7489,Z194⟩,⟨(R Z1047 u53 53),(R (R Z4778 u50 50) u114 114),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1867,(R (R Z5602 u50 50) u114 114),Z1867,Z1867⟩,⟨(R u126 Z2818 126),(R Z6796 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4024,Z7624,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u20 Z1193 20),(R Z4947 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u56 Z2033 56),(R Z5772 u106 106),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z3033 57),Z6894,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4315 u91 91),(R Z7758 u28 28),(R u80 Z583 80)⟩,⟨(R u126 Z1542 126),(R Z5272 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2320 u46 46),Z6166,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3341,Z7030,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,Z7245,(R u65 Z28 65)⟩,⟨Z811,(R Z4587 u106 106),Z811,Z811⟩,⟨Z1777,(R (R (R (R Z5467 u50 50) u91 91) u106 106) u114 114),Z1777,Z1777⟩,⟨Z2646,Z6677,Z2646,Z2646⟩⟩,⟨⟨Z287,Z3830,Z7519,Z287⟩,⟨(R Z1097 u30 30),Z4813,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1925,Z5646,Z1925,Z1925⟩,⟨(R u56 Z2882 56),Z6818,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4083 u106 106),Z7677,(R u65 Z428 65)⟩,⟨Z1235,(R Z4993 u107 107),Z1235,Z1235⟩,⟨(R Z2082 u120 120),(R (R Z5817 u50 50) u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6920,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z638,(R Z4343 u91 91),Z7822,Z638⟩,⟨Z1581,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1581,Z1581⟩,⟨(R u126 Z2384 126),Z6358,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,Z7062,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R Z7310 u28 28),(R u1 Z44 1)⟩,⟨(R u20 Z866 20),Z4624,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1819,(R (R (R Z5497 u50 50) u91 91) u114 114),Z1819,Z1819⟩,⟨(R u56 Z2672 56),Z6735,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z307 7),Z3875,Z7550,(R u7 Z307 7)⟩,⟨Z1121,(R (R Z4859 u106 106) u107 107),Z1121,Z1121⟩,⟨Z1963,Z5686,Z1963,Z1963⟩,⟨(R u57 Z2939 57),(R Z6845 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z477,Z4199,Z7707,Z477⟩,⟨(R Z1364 u28 28),(R (R Z5042 u50 50) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2207,Z5962,Z2207,Z2207⟩,⟨Z3231,Z6968,Z3231,Z3231⟩⟩,⟨⟨Z683,(R Z4387 u107 107),Z683,Z683⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5356 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2423,Z6418,Z2423,Z2423⟩,⟨Z3446,Z7105,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,(R Z7355 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u91 91),(R (R Z4675 u50 50) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u44 Z1835 44),Z5541,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u117 Z2755 117),Z6753,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z329 71),Z3983,(R Z7594 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z4884,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),(R (R Z5726 u50 50) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6867,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4255 u90 90) u91 91),(R Z7739 u28 28),(R Z541 u107 107)⟩,⟨Z1475,(R (R (R Z5216 u50 50) u91 91) u114 114),Z1475,Z1475⟩,⟨(R u44 Z2258 44),Z6058,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u126 Z3293 126),(R Z6995 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4450,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R (R Z5388 u90 90) u107 107),Z1659,Z1659⟩,⟨Z2454,(R Z6493 u28 28),Z2454,Z2454⟩,⟨Z3517,Z7139,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,Z7209,(R u1 Z16 1)⟩,⟨(R u80 Z798 80),(R (R Z4556 u106 106) u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1737 u50 50),(R Z5435 u91 91),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2617,Z6610,Z2617,Z2617⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,Z7494,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R (R Z4790 u90 90) u107 107),Z1054,Z1054⟩,⟨Z1871,(R Z5616 u106 106),Z1871,Z1871⟩,⟨(R u56 Z2833 56),Z6800,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4044,(R Z7646 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u20 Z1199 20),(R (R Z4956 u91 91) u106 106),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2057,(R (R (R Z5778 u50 50) u106 106) u114 114),Z2057,Z2057⟩,⟨(R u121 Z3055 121),Z6899,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4322 u91 91),(R Z7766 u28 28),(R Z596 u108 108)⟩,⟨Z1554,(R Z5280 u107 107),Z1554,Z1554⟩,⟨Z2330,(R Z6194 u28 28),Z2330,Z2330⟩,⟨Z3355,Z7037,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R Z7252 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z828 1),(R Z4594 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1789,(R (R Z5474 u91 91) u107 107),Z1789,Z1789⟩,⟨Z2651,Z6710,Z2651,Z2651⟩⟩,⟨⟨Z291,Z3837,(R Z7525 u28 28),Z291⟩,⟨Z1103,Z4831,Z1103,Z1103⟩,⟨Z1943,(R (R Z5663 u106 106) u107 107),Z1943,Z1943⟩,⟨(R u56 Z2890 56),Z6831,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z440,(R Z4088 u107 107),(R Z7690 u28 28),Z440⟩,⟨(R u57 Z1248 57),(R Z5014 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2102 57),(R (R Z5826 u50 50) u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3200 126),Z6925,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z649,(R (R (R Z4348 u50 50) u91 91) u114 114),Z649,Z649⟩,⟨Z1589,(R (R Z5331 u90 90) u107 107),Z1589,Z1589⟩,⟨(R Z2396 u106 106),Z6374,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3415,Z7086,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,Z7326,(R u65 Z64 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4647,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u44 Z1823 44),Z5510,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2683 56),Z6739,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z316 7),Z3879,(R Z7578 u28 28),(R u7 Z316 7)⟩,⟨Z1126,(R Z4866 u106 106),Z1126,Z1126⟩,⟨Z1971,(R (R Z5693 u50 50) u114 114),Z1971,Z1971⟩,⟨(R u57 Z2943 57),Z6850,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4215 u106 106),Z7717,(R (R Z490 u90 90) u106 106)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5194 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2246 44),Z5986,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3245,Z6975,Z3245,Z3245⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4399 u50 50) u114 114),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1638 80),(R (R (R Z5367 u50 50) u90 90) u114 114),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2430,Z6427,Z2430,Z2430⟩,⟨Z3452,Z7119,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3725,(R Z7360 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z976 20),Z4734,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1845,(R (R (R Z5553 u50 50) u107 107) u114 114),Z1845,Z1845⟩,⟨(R u117 Z2764 117),Z6757,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3992 u91 91),Z7600,(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R (R Z4892 u50 50) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),(R (R Z5741 u50 50) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6873,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z546,(R Z4271 u90 90),(R Z7743 u28 28),Z546⟩,⟨Z1485,(R Z5238 u107 107),Z1485,Z1485⟩,⟨(R u44 Z2262 44),Z6098,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u126 Z3306 126),Z7003,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4474 u106 106),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1674 1),(R (R (R Z5397 u50 50) u90 90) u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u80 Z2484 80),Z6498,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3524,Z7147,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,Z7222,(R u65 Z20 65)⟩,⟨(R u80 Z803 80),(R Z4563 u106 106),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5441 u91 91),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2630,Z6634,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3818,Z7503,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1067 117),(R Z4799 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),Z5625,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2864 117),(R Z6808 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4059 u90 90),(R Z7651 u28 28),(R u1 Z392 1)⟩,⟨Z1210,(R Z4965 u91 91),Z1210,Z1210⟩,⟨Z2069,(R (R (R Z5796 u50 50) u107 107) u114 114),Z2069,Z2069⟩,⟨Z3106,Z6906,Z3106,Z3106⟩⟩,⟨⟨Z621,(R (R Z4331 u91 91) u106 106),Z7779,Z621⟩,⟨Z1563,(R (R Z5298 u50 50) u114 114),Z1563,Z1563⟩,⟨Z2339,Z6222,Z2339,Z2339⟩,⟨Z3375,Z7042,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,Z7258,(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4600 u50 50) u107 107) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1794,(R Z5481 u91 91),Z1794,Z1794⟩,⟨Z2660,Z6719,Z2660,Z2660⟩⟩,⟨⟨Z295,Z3860,(R Z7530 u28 28),Z295⟩,⟨Z1110,(R Z4840 u107 107),Z1110,Z1110⟩,⟨Z1953,(R Z5671 u106 106),Z1953,Z1953⟩,⟨(R (R u56 Z2900 56) u64 64),Z6836,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4100 u50 50) u114 114),(R Z7695 u28 28),Z456⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5022 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2151 44),(R (R Z5841 u50 50) u114 114),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3204 126),Z6930,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4367 u91 91),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1601 u91 91),(R Z5341 u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2407,Z6394,Z2407,Z2407⟩,⟨Z3425,Z7092,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,Z7337,(R u65 Z68 65)⟩,⟨Z917,(R (R Z4652 u50 50) u114 114),Z917,Z917⟩,⟨(R u44 Z1827 44),(R (R Z5515 u50 50) u114 114),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6743,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z3883,Z7583,(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z4870 u50 50) u107 107) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1975,(R Z5709 u106 106),Z1975,Z1975⟩,⟨(R u57 Z2948 57),Z6856,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z500,(R Z4220 u107 107),Z7722,Z500⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5199 u90 90) u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2250 44),Z6002,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3255,Z6981,Z3255,Z3255⟩⟩,⟨⟨(R u80 Z693 80),(R Z4431 u106 106),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1643,(R (R (R (R Z5376 u50 50) u90 90) u106 106) u114 114),Z1643,Z1643⟩,⟨Z2441,Z6446,Z2441,Z2441⟩,⟨Z3458,Z7126,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z163,Z3737,Z7377,Z163⟩,⟨(R u20 Z983 20),Z4746,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1851,Z5571,Z1851,Z1851⟩,⟨(R (R u117 Z2770 117) u125 125),Z6762,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4002,Z7606,(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z4922 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),(R (R Z5756 u106 106) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,Z6885,Z3018,Z3018⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4279 u90 90) u107 107),(R Z7748 u28 28),(R u44 Z561 44)⟩,⟨(R Z1496 u125 125),Z5245,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2267 44),Z6118,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3321,Z7019,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4490 u50 50) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5407 u50 50) u90 90) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2495 80),Z6514,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3531,Z7158,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3608,Z7235,(R u65 Z24 65)⟩,⟨(R u80 Z807 80),(R Z4570 u106 106),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5463 u91 91),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2642,Z6650,Z2642,Z2642⟩⟩,⟨⟨Z269,Z3826,Z7514,Z269⟩,⟨Z1079,(R Z4805 u91 91),Z1079,Z1079⟩,⟨(R u117 Z1911 117),Z5637,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2869,Z6812,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z421 65),Z4067,Z7667,(R u65 Z421 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4983,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2078,(R (R (R Z5802 u50 50) u107 107) u114 114),Z2078,Z2078⟩,⟨(R Z3120 u108 108),Z6914,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z631,(R (R Z4336 u91 91) u107 107),Z7798,Z631⟩,⟨Z1572,(R (R Z5314 u90 90) u91 91),Z1572,Z1572⟩,⟨(R Z2346 u125 125),Z6270,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,Z7048,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z7280,(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z4618 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),(R (R (R Z5488 u50 50) u91 91) u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2664,Z6725,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z303 7),Z3866,Z7537,(R u7 Z303 7)⟩,⟨Z1115,Z4848,Z1115,Z1115⟩,⟨Z1959,(R Z5678 u107 107),Z1959,Z1959⟩,⟨(R u57 Z2935 57),(R Z6840 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z462,(R Z4191 u90 90),Z7700,Z462⟩,⟨Z1355,(R (R Z5030 u50 50) u114 114),Z1355,Z1355⟩,⟨(R u44 Z2196 44),(R (R Z5856 u50 50) u114 114),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3208 126),Z6959,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4382 u106 106),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1605 u91 91),(R Z5347 u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2413,Z6407,Z2413,Z2413⟩,⟨Z3437,Z7099,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3679,Z7347,Z88⟩,⟨(R (R Z964 u84 84) u91 91),Z4670,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1831,Z5525,Z1831,Z1831⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6748,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3939 u107 107),(R Z7589 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z4876,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R Z5715 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z6862,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z517,Z4228,(R Z7734 u28 28),Z517⟩,⟨(R Z1470 u30 30),(R (R Z5212 u91 91) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2254 44),Z6022,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3259 u125 125),Z6989,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z4442,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,(R (R Z5382 u90 90) u107 107),Z1650,Z1650⟩,⟨(R Z2450 u107 107),Z6470,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3503,(R Z7132 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z189,Z3750,Z7389,Z189⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4774 u106 106),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1860,Z5580,Z1860,Z1860⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6773,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4014 u107 107),Z7615,(R u71 Z361 71)⟩,⟨Z1177,(R (R Z4937 u90 90) u91 91),Z1177,Z1177⟩,⟨(R u71 Z2021 71),(R Z5763 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z6890,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z575,(R (R (R Z4291 u50 50) u90 90) u114 114),(R Z7753 u28 28),Z575⟩,⟨(R u126 Z1530 126),(R (R Z5262 u50 50) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2313,Z6146,Z2313,Z2313⟩,⟨Z3333,Z7024,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z787 80),(R Z4519 u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1701 65),(R (R Z5422 u91 91) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2521 57),Z6530,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3564,Z7165,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37034 ok37034)
