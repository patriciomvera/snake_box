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
private def s37815 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162431) (lf 828753600296828940) (lf 57349)) (node (lf 10671595673) (lf 981894675969933323) (lf 127557308973136) (lf 10671595673)) (node (lf 6644392003) (lf 9150593961442522431532) (lf 6644392003) (lf 6644392003)) (node (lf 15504007363) (lf 9371981940512506298464) (lf 15504007363) (lf 15504007363))) (node (node (lf 900799099506311300) (lf 3285391) (lf 8191102047635353419796) (lf 900799099506311300)) (node (lf 3288637449) (lf 702645108243398680) (lf 3288637449) (lf 3288637449)) (node (lf 1044949476249731208) (lf 1035951066443415604) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735087) (lf 1103489671851704356) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187981) (lf 1143997877564981272) (lf 7674638252865355120666) (lf 1187981)) (node (lf 12819226791) (lf 1143997876692221976) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 9150449853951027707962) (lf 16040845519) (lf 16040845519)) (node (lf 1007707) (lf 6124949611188743929864) (lf 1007707) (lf 1007707))) (node (node (lf 10268893333) (lf 126450682724363) (lf 1044939578295173158) (lf 10268893333)) (node (lf 102816351084699) (lf 981870486714220572) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696389844703002698) (lf 109956934828104) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244303) (lf 8781442887394336833544) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3260743) (lf 882806691430170636) (lf 1204359)) (node (lf 864778000343957648) (lf 119856096297044) (lf 1044946177378304068) (lf 864778000343957648)) (node (lf 97926090784102505085681668) (lf 900822184887795764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777123) (lf 1103486371437723656) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 8191246162823429537812) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 83566508015640) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 900825483422728246) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007735) (lf 134705745018918) (lf 1007735) (lf 1007735))) (node (node (lf 14161191059) (lf 1008892084880637963) (lf 7010510435711887654948) (lf 14161191059)) (node (lf 106114751766673) (lf 774704901438930972) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 1116994970223018042) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 14093884496544902529118) (lf 8191020976244990836744) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 102815008792731) (lf 9328836662) (lf 7453340383171314171946) (lf 102815008792731)) (node (lf 69823350956087) (lf 864785690750517292) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305051) (lf 9150593976835685220424) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 1044942874816839688) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 8781559983183671934988) (lf 2483134469)) (node (lf 15235080355) (lf 123154631229526) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 1116998268757737524) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394278) (lf 1103512759985618956) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 139271) (lf 3441023) (lf 8191120063133374562326) (lf 139271)) (node (lf 130303739125901) (lf 83568655515672) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301381) (lf 112155823800374) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023635) (lf 1103490772168654896) (lf 2023635) (lf 2023635))) (node (node (lf 83418980732527781374738436) (lf 94567328809004) (lf 1044931881579446308) (lf 83418980732527781374738436)) (node (lf 102266595197074) (lf 1144000075715215388) (lf 102266595197074) (lf 102266595197074)) (node (lf 6376054807) (lf 8043681241621995257920) (lf 6376054807) (lf 6376054807)) (node (lf 17249067257) (lf 6272586614173472079880) (lf 17249067257) (lf 17249067257))) (node (node (lf 156132597514252) (lf 102263641767994) (lf 7305793455477668479024) (lf 156132597514252)) (node (lf 1144019871287689390) (lf 1144008871808253996) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 105784551419033653416149022) (lf 9150593979034708475980) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 7010429357724455305228) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3277151) (lf 7674539170375017906196) (lf 73735)) (node (lf 11074289796) (lf 1144034161448697946) (lf 11074289796) (lf 11074289796)) (node (lf 5436416009) (lf 1144026463994478644) (lf 5436416009) (lf 5436416009)) (node (lf 16040878251) (lf 134702523662358) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695883) (lf 837753102903230488) (lf 6272631660065350516762) (lf 1695883)) (node (lf 3288719399) (lf 8265006119719660945432) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 139646433148982) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 134705745264708) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 102263909990452) (lf 828755801064947750) (lf 84022336846697872777953286)) (node (lf 136352328261784) (lf 9150422815860589019164) (lf 136352328261784) (lf 136352328261784)) (node (lf 8120967253) (lf 1144019866924793920) (lf 8120967253) (lf 8120967253)) (node (lf 3514795) (lf 828753600028393480) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 105558753935371) (lf 891820490707484740) (lf 2080595991)) (node (lf 141300197744817) (lf 8043681230626878980140) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338129) (lf 1144040757645852756) (lf 6510338129) (lf 6510338129)) (node (lf 3391797) (lf 8781325796003048243212) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 7010528436916257636364) (lf 286731)) (node (lf 15100797081) (lf 1144024265844047944) (lf 130857454469230) (lf 15100797081)) (node (lf 15235326147) (lf 102258474139700) (lf 15235326147) (lf 15235326147)) (node (lf 23891558468) (lf 16443179131) (lf 23891558468) (lf 23891558468))) (node (node (lf 106507) (lf 3408241) (lf 1044931880505704468) (lf 106507)) (node (lf 1400875) (lf 8486204919017992585240) (lf 1400875) (lf 1400875)) (node (lf 12175202411205714526218) (lf 1144040757645852724) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911023) (lf 1103503965503078436) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456905) (lf 85771235541020) (lf 936849887898239002) (lf 11879456905)) (node (lf 1450033) (lf 1116976278525362200) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 8043681238323460374586) (lf 6510223433) (lf 6510223433)) (node (lf 2105581) (lf 7305541231908302716936) (lf 2105581) (lf 2105581))) (node (node (lf 12416393367) (lf 139646432870411) (lf 8191246172719034187814) (lf 12416393367)) (node (lf 846779546229620890) (lf 1144000075715477532) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350219) (lf 1117002666804412488) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178773) (lf 936849886690279432) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3195211) (lf 127555697999884) (lf 1335435)) (node (lf 1335331) (lf 126452897726548) (lf 1071984267817238596) (lf 1335331)) (node (lf 918844288368394372) (lf 981886979388424244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777095) (lf 1103496267042521096) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293082253) (lf 3187075) (lf 6125057705276382412822) (lf 95118293082253)) (node (lf 26941055082509) (lf 918817891967991832) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920104516) (lf 981890277923356726) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1007715) (lf 101166479269930) (lf 1007715) (lf 1007715))) (node (node (lf 12013756563) (lf 1116978478823964700) (lf 7674593222366639472676) (lf 12013756563)) (node (lf 864788446912544912) (lf 8486276978811053899804) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 1116994970223034426) (lf 5839167571) (lf 5839167571)) (node (lf 141304358887647) (lf 6051207670890045292552) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 120409073885339) (lf 123151745204235) (lf 8191291210914331230250) (lf 120409073885339)) (node (lf 69823216705591) (lf 94563771777068) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304989) (lf 112155958083660) (lf 15101304989) (lf 15101304989)) (node (lf 3293467) (lf 8191246156226359771144) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630814725) (lf 3178841) (lf 8781650055176219508748) (lf 4630814725)) (node (lf 1351717) (lf 136347495612427) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 109956934729780) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870067985174806694) (lf 1103473178103300116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253963) (lf 123154362793995) (lf 8191147084731138834454) (lf 253963)) (node (lf 103915728511117) (lf 1143997876691976216) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 1117004865827602486) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 134705745100848) (lf 1728691) (lf 1728691))) (node (node (lf 86321931657349) (lf 981879282806915083) (lf 936849888569327652) (lf 86321931657349)) (node (lf 169328347742228) (lf 85767544553500) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641372183) (lf 918839882871832640) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018049) (lf 6125057697579801018376) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361549) (lf 102260353220619) (lf 1044943977012838448) (lf 10537361549)) (node (lf 1144019321196232862) (lf 9150422824656682041388) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202833862875) (lf 123151745466452) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 7674512144379207122956) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3514795) (lf 7231862348601457147924) (lf 1122439)) (node (lf 3691307043) (lf 1117015860944044043) (lf 3691307043) (lf 3691307043)) (node (lf 128107132035271) (lf 126450682986548) (lf 128107132035271) (lf 128107132035271)) (node (lf 130857723248810) (lf 1103503964563554326) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1433759) (lf 83568521052171) (lf 6272640667264605274138) (lf 1433759)) (node (lf 4228243499) (lf 900803494129762328) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1035951066443415606) (lf 6375989319) (lf 6375989319)) (node (lf 17114783975) (lf 1103503967784779846) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546408279781031942) (lf 112155286732811) (lf 7674638259462424887334) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 8043645193033766928412) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120868889) (lf 9150593972437638709312) (lf 8120868889) (lf 8120868889)) (node (lf 3211529) (lf 7674593206973476683784) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 981890277923356683) (lf 127556503666756) (lf 6375596055)) (node (lf 12953559217) (lf 9150503889449974857772) (lf 12953559217) (lf 12953559217)) (node (lf 141302345490641) (lf 1035951066443415638) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522869) (lf 6493947545257412608012) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548899) (lf 3522881) (lf 1044928581433901068) (lf 548899)) (node (lf 15100780697) (lf 1035940071326973963) (lf 7674737351848366751806) (lf 15100780697)) (node (lf 14161633475) (lf 5637586996) (lf 14161633475) (lf 14161633475)) (node (lf 23891312676) (lf 1103463281693196296) (lf 23891312676) (lf 23891312676))) (node (node (lf 1155211) (lf 3506545) (lf 999900282278887444) (lf 1155211)) (node (lf 102816082665643) (lf 774702702415675416) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 918836583665713206) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773452463) (lf 1103478676869480486) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027202705) (lf 900805696709787676) (lf 7674728324857902694426) (lf 14027202705)) (node (lf 4362477613) (lf 9371927857734559154200) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573321) (lf 9371846811632964010042) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007261) (lf 6124985639985762959368) (lf 2007261) (lf 2007261))) (node (node (lf 101715094446217) (lf 105557411676171) (lf 1071984265803972646) (lf 101715094446217)) (node (lf 12685107357) (lf 1116978477548617756) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 1035937872303800392) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326229) (lf 7305766411889671651336) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3375437) (lf 7674701295563557027852) (lf 1597603)) (node (lf 2886000675) (lf 136348770959444) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1144016568389681204) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1103463281961631756) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479093893) (lf 3416479) (lf 1044925283570057238) (lf 112710479093893)) (node (lf 1351106279510458380) (lf 1008889885857579032) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082885) (lf 1144019866924613686) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 909820591472197674) (lf 811059) (lf 811059))) (node (node (lf 46732801122323) (lf 94567328546860) (lf 1044928583044513828) (lf 46732801122323)) (node (lf 3691421747) (lf 864776894657495068) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 8486511182484352008250) (lf 6107586579) (lf 6107586579)) (node (lf 140204310388927) (lf 828744803935240200) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120409073868947) (lf 136348770959414) (lf 909828291610361904) (lf 120409073868947)) (node (lf 106115691405487) (lf 1116987273641361452) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701915) (lf 1117004865827668044) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440925) (lf 1044949471886704648) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 6124994653782087483412) (lf 13221568645)) (node (lf 3557138469) (lf 139647305891926) (lf 3557138469) (lf 3557138469)) (node (lf 4899528773) (lf 1117002666804314164) (lf 4899528773) (lf 4899528773)) (node (lf 15638249672) (lf 1103490770289606676) (lf 15638249672) (lf 15638249672))) (node (node (lf 81605370723245044590002182) (lf 774702707851493400) (lf 936849887629803542) (lf 81605370723245044590002182)) (node (lf 6936768500368374268044) (lf 837753099346460696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 123151745450038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523817079) (lf 134703463465030) (lf 8523817079) (lf 8523817079))) (node (node (lf 83572884127876) (lf 1035922479140667403) (lf 7231979450987862016036) (lf 83572884127876)) (node (lf 11437512784544503578662) (lf 1116978477548355612) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839167513) (lf 105558888316992) (lf 5839167513) (lf 5839167513)) (node (lf 3195139) (lf 7010501413119470108680) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 1035930175722176523) (lf 1044949474571059248) (lf 121506572230797)) (node (lf 175926223028272) (lf 8043645201829859950636) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202699612319) (lf 1008926169741606996) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309867) (lf 6051207673089068548108) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3457381) (lf 1044925283435839508) (lf 1122313)) (node (lf 95668720124038) (lf 1144037459983581280) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912455598217) (lf 123151745466420) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941709) (lf 101165405528090) (lf 1941709) (lf 1941709))) (node (node (lf 1187857) (lf 981868290710913048) (lf 828755800259641370) (lf 1187857)) (node (lf 7449600047) (lf 9371846792941266337816) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 1144040757645852726) (lf 14027448519) (lf 14027448519)) (node (lf 136905775456441) (lf 134705745313866) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86871620378758) (lf 9060401204) (lf 882806693175001126) (lf 86871620378758)) (node (lf 11585104751532957843482) (lf 900805693018800156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8120770585) (lf 9372062987713613070400) (lf 8120770585) (lf 8120770585)) (node (lf 3178765) (lf 828759097586614280) (lf 3178765) (lf 3178765))) (node (node (lf 1564831) (lf 1035933474257109003) (lf 999907981276201030) (lf 1564831)) (node (lf 17248559281) (lf 1035922479140995116) (lf 17248559281) (lf 17248559281)) (node (lf 17248821457) (lf 1144040757645852758) (lf 17248821457) (lf 17248821457)) (node (lf 3473719) (lf 7453178237092054122508) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 7674638245168773726220) (lf 1204357)) (node (lf 12953264273) (lf 9060401236) (lf 7674737355146901635140) (lf 12953264273)) (node (lf 5167980613) (lf 126450682740788) (lf 5167980613) (lf 5167980613)) (node (lf 61029808136231) (lf 1103472077786349576) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 3424627) (lf 7305793440084505690132) (lf 1155085)) (node (lf 12550774955) (lf 774702704563159064) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 1008908577555300406) (lf 14698537163) (lf 14698537163)) (node (lf 24696963120) (lf 1103489671985922086) (lf 24696963120) (lf 24696963120))) (node (node (lf 1812127763) (lf 85770967367708) (lf 8781650062872800903194) (lf 1812127763)) (node (lf 532529) (lf 9150620972045170425880) (lf 532529) (lf 532529)) (node (lf 123709085524113) (lf 9371864826031473524794) (lf 123709085524113) (lf 123709085524113)) (node (lf 1810621) (lf 7010429355525432049672) (lf 1810621) (lf 1810621))) (node (node (lf 50031738724379) (lf 5637586955) (lf 936849888971980842) (lf 50031738724379)) (node (lf 1564735) (lf 9371981903129110954012) (lf 1564735) (lf 1564735)) (node (lf 999920078253867162) (lf 8486484168583169130568) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 7305793433487435923464) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 1044943974596919308) (lf 1409359877)) (node (lf 12013838499) (lf 119852807929867) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 105558888153140) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 1103478675124649996) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7526974222789667537028) (lf 3539325) (lf 7305658333195195957270) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 837753097467379736) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 981894675969933366) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007267) (lf 101166881923120) (lf 2007267) (lf 2007267))) (node (node (lf 46731190509573) (lf 837764098019508268) (lf 7305703376888051138596) (lf 46731190509573)) (node (lf 3691405347) (lf 981870486713958428) (lf 3691405347) (lf 3691405347)) (node (lf 5704818709) (lf 9371981919621785370682) (lf 5704818709) (lf 5704818709)) (node (lf 1153061708850118846) (lf 7674521149379438624776) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 8043618172539877081226) (lf 864793387331960843) (lf 1071957878195994672) (lf 8043618172539877081226)) (node (lf 140200686117023) (lf 94563771793452) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364451415) (lf 1117004865827684428) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 6124985642184786214924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 7010438369321756573716) (lf 11074183301)) (node (lf 3557138469) (lf 1117012562409111563) (lf 3557138469) (lf 3557138469)) (node (lf 4899528713) (lf 981896874993221684) (lf 4899528713) (lf 4899528713)) (node (lf 16040960203) (lf 1103512760522489876) (lf 16040960203) (lf 16040960203))) (node (node (lf 1433745) (lf 83572212269080) (lf 7305766419586253045782) (lf 1433745)) (node (lf 8707709974640019669132) (lf 9371783742546483036184) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 119852807929910) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 134706147819630) (lf 8523800679) (lf 8523800679))) (node (node (lf 47830836387863) (lf 9060139060) (lf 7674737337554715590692) (lf 47830836387863)) (node (lf 12886417560) (lf 837755298235498524) (lf 12886417560) (lf 12886417560)) (node (lf 8120885321) (lf 1144019866924777536) (lf 8120885321) (lf 8120885321)) (node (lf 3318163) (lf 7674584199774221926408) (lf 3318163) (lf 3318163))) (node (node (lf 12684861581) (lf 900825487650652224) (lf 936853188446388286) (lf 12684861581)) (node (lf 12953575613) (lf 9371810775139363586092) (lf 12953575613) (lf 12953575613)) (node (lf 9371954918371161129118) (lf 1035951066443415636) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3457325) (lf 828744804203675660) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110511187370117) (lf 3408231) (lf 7231871355800711905300) (lf 110511187370117)) (node (lf 1035923583015338118) (lf 1144040757645852683) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 1008926169741606964) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523735143) (lf 1103478676735262756) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473609) (lf 1035911486239457304) (lf 8191120065332397817882) (lf 3288473609)) (node (lf 16040468655) (lf 981868287690965016) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 864793388808405050) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410315284664) (lf 134706148212846) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910037) (lf 119856096297012) (lf 999900283486847014) (lf 1677910037)) (node (lf 103916399648923) (lf 8486403079600620503068) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900407449786056728) (lf 8265060189303468556360) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3293453) (lf 7453277314084833198088) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 1144019866924613643) (lf 999910180299456586) (lf 14966579355)) (node (lf 5570601027) (lf 1116987273641639980) (lf 5570601027) (lf 5570601027)) (node (lf 811075) (lf 9150621008329054142554) (lf 811075) (lf 811075)) (node (lf 3440955) (lf 8781343810401557757964) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3309887) (lf 7453232280287582666764) (lf 155653)) (node (lf 12953313437) (lf 981894679258415176) (lf 1071971072872398928) (lf 12953313437)) (node (lf 13356277955) (lf 9371954890327439704108) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 9372063005305799114848) (lf 15504007331) (lf 15504007331))) (node (node (lf 900803497552822404) (lf 3309935) (lf 1044926382947483668) (lf 900803497552822404)) (node (lf 162730942447652) (lf 702645108377616408) (lf 162730942447652) (lf 162730942447652)) (node (lf 1663051) (lf 1117015860944044084) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 1103490771363348516) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456909) (lf 774704900767711243) (lf 8191147086930162090010) (lf 11879456909)) (node (lf 16040452263) (lf 981868287690981400) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 7527172404258653405242) (lf 1712209) (lf 1712209)) (node (lf 1007675) (lf 6272523563778688778248) (lf 1007675) (lf 1007675))) (node (node (lf 84122774184073) (lf 136347495333895) (lf 7305793449980110340134) (lf 84122774184073)) (node (lf 855787295844221098) (lf 1008892084881096732) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12765696389844703002650) (lf 981894675970031688) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260687) (lf 855785093397463048) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3293511) (lf 891813890684928012) (lf 1335431)) (node (lf 1008893188419813520) (lf 123154362794068) (lf 8191291225207982391364) (lf 1008893188419813520)) (node (lf 112713432342661) (lf 918836583665713204) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608643271) (lf 1103489669972656136) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 7674755343157132083220) (lf 81000834017453136196747268)) (node (lf 26941055131685) (lf 837753097467363352) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 918839882200645686) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 127554489901094) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 1035913685262712860) (lf 7231871364596804927524) (lf 10403111059)) (node (lf 864788446912544912) (lf 7084324429206577840156) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322158224) (lf 1144016568389894202) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 14093884496544902529086) (lf 1044916486537379848) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120407194837147) (lf 119852807667723) (lf 8191210146121038413866) (lf 120407194837147)) (node (lf 69823350956063) (lf 900814488306352172) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853197) (lf 9371954905720602493000) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 8781532959386884407304) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 8191291194421656813580) (lf 4630618117)) (node (lf 12013887651) (lf 126452897726550) (lf 12013887651) (lf 12013887651)) (node (lf 927851487757353094) (lf 1144019866924613684) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8781695141208057757862) (lf 1071933685383413772) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 253969) (lf 3473791) (lf 828759098526138390) (lf 253969)) (node (lf 103915728511141) (lf 1008889885857595416) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 112155958018102) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023603) (lf 1103492971191943216) (lf 2023603) (lf 2023603))) (node (node (lf 83418980840616371656237074) (lf 94567060389932) (lf 8781442902787499622436) (lf 83418980840616371656237074)) (node (lf 169328347856932) (lf 837755296490635292) (lf 169328347856932) (lf 169328347856932)) (node (lf 7986667591) (lf 8265042170506912530496) (lf 7986667591) (lf 7986667591)) (node (lf 17249067233) (lf 6493947543058389352456) (lf 17249067233) (lf 17249067233))) (node (node (lf 1279038238836817932) (lf 102260219002891) (lf 7674728336952530599984) (lf 1279038238836817932)) (node (lf 1144019871287689374) (lf 7379535393577343860780) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 105785658228184424395685918) (lf 9150621000632472748108) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3408169) (lf 7231790286609372577804) (lf 3408169) (lf 3408169)))) (node (node (node (lf 188423) (lf 3318163) (lf 6125057704176870785044) (lf 188423)) (node (lf 94569074278532) (lf 1035951068658057312) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614661) (lf 5772050484) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040681643) (lf 101165137092630) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302663) (lf 864774695634010123) (lf 6493992588950267789338) (lf 1302663)) (node (lf 4228259887) (lf 9150449835259330035736) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1008926169741606966) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 1103512763743715396) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 105562176487476) (lf 828759099599880230) (lf 84023517438318590189256710)) (node (lf 136352328261784) (lf 9371783744745506291740) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510256153) (lf 8265123235300205346880) (lf 6510256153) (lf 6510256153)) (node (lf 3547567) (lf 7231871349203642138632) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 105562176667712) (lf 909834889216999492) (lf 4228112411)) (node (lf 17248559295) (lf 8486403088396713525292) (lf 17248559295) (lf 17248559295)) (node (lf 193520556818512) (lf 1144050653250650196) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424565) (lf 6051225687487578062860) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 7305676342096147333132) (lf 548875)) (node (lf 15101075615) (lf 112155958018059) (lf 7305793463174249873470) (lf 15101075615)) (node (lf 13624729795) (lf 105557411676212) (lf 13624729795) (lf 13624729795)) (node (lf 23891558436) (lf 134703328747588) (lf 23891558436) (lf 23891558436))) (node (node (lf 221195) (lf 3441009) (lf 855785094202769428) (lf 221195)) (node (lf 90067113590792198824411146) (lf 9150287705672744402968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 1144050653250650164) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718415) (lf 134705745002532) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940553) (lf 837755296490422283) (lf 999900282681540634) (lf 14026940553)) (node (lf 3288719405) (lf 1143997876692238360) (lf 3288719405) (lf 3288719405)) (node (lf 101553310987325458780586000) (lf 8265042167208377647162) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105565) (lf 5534689829625983565832) (lf 2105565) (lf 2105565))) (node (node (lf 101715094462601) (lf 102258474139659) (lf 1044943976341749798) (lf 101715094462601)) (node (lf 855786745484361882) (lf 981870486714236956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610379350171) (lf 1144024264971288648) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195157) (lf 999900281473581064) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3244363) (lf 7231979437793722482700) (lf 1597579)) (node (lf 2617548835) (lf 126450682986507) (lf 8781560015069509140550) (lf 2617548835)) (node (lf 109964384813188) (lf 1008908577555300404) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407277777063) (lf 1103503963624030216) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112710479126669) (lf 3219847) (lf 6272631657866327261206) (lf 112710479126669)) (node (lf 11068262641749675245580) (lf 83568521281560) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495239061920104460) (lf 1008911876090232886) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1007699) (lf 1103489672254357546) (lf 1007699) (lf 1007699))) (node (node (lf 14161240211) (lf 1144000075715018763) (lf 8191102056431446442020) (lf 14161240211)) (node (lf 105564995960976) (lf 9150359765465805717532) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107603027) (lf 1144016568389910586) (lf 6107603027) (lf 6107603027)) (node (lf 141304358887615) (lf 6124994647185017716744) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102815008776339) (lf 123154631229494) (lf 855785096081817648) (lf 102815008776339)) (node (lf 69823216672799) (lf 981879282806980652) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832738461) (lf 981896874993287244) (lf 14832738461) (lf 14832738461)) (node (lf 3326235) (lf 1044943974328483848) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9463472261) (lf 3227993) (lf 1071984264059142156) (lf 9463472261)) (node (lf 3557072931) (lf 136348770959446) (lf 3557072931) (lf 3557072931)) (node (lf 1035941177349128326) (lf 981894675969933364) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835915977) (lf 1103475377126588436) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 385035) (lf 126452897726475) (lf 8781442895090918227990) (lf 385035)) (node (lf 130304007577741) (lf 7084387477402337886232) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 1144026463994478646) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108019663920054450) (lf 127555160989744) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 702645114753925252) (lf 981879286095626284) (lf 999900283352629284) (lf 702645114753925252)) (node (lf 34638307680279) (lf 85767678771228) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510272597) (lf 8265060184905422045248) (lf 6510272597) (lf 6510272597)) (node (lf 17248821441) (lf 6272631650169745866760) (lf 17248821441) (lf 17248821441))) (node (node (lf 12684861595) (lf 981886979388424203) (lf 8781541988576371720240) (lf 12684861595)) (node (lf 1581121) (lf 7379562415175108132908) (lf 1581121) (lf 1581121)) (node (lf 140202833862863) (lf 126450683002964) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 8191020978444014092300) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3375461) (lf 7305649324896429572116) (lf 1237127)) (node (lf 6912663591) (lf 1117015862219309152) (lf 6912663591) (lf 6912663591)) (node (lf 114912455614601) (lf 136347495596084) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857723052202) (lf 134705744887830) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1695903) (lf 83572212531224) (lf 828753601236353050) (lf 1695903)) (node (lf 7449468971) (lf 8043681219631762702360) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1117015860944044086) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 134705745281094) (lf 2039929) (lf 2039929))) (node (node (lf 711652314142883974) (lf 9060384820) (lf 8191147093527231856678) (lf 711652314142883974)) (node (lf 32439015923739) (lf 9150449837458353291292) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120967241) (lf 9371954901322555981888) (lf 8120967241) (lf 8120967241)) (node (lf 3227913) (lf 8191102041038283653128) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 1008911878707740736) (lf 1071964475802632260) (lf 6375858207)) (node (lf 12953526449) (lf 94563772039212) (lf 12953526449) (lf 12953526449)) (node (lf 15101321425) (lf 1117015860944044118) (lf 15101321425) (lf 15101321425)) (node (lf 3359031) (lf 828747003226963980) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 8781415867995595816972) (lf 77978150488493595035746308)) (node (lf 12953297041) (lf 1117004865827602443) (lf 8191246185913173721150) (lf 12953297041)) (node (lf 15235375299) (lf 5771804724) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 666607519896076296) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3539313) (lf 127555698065428) (lf 1269899)) (node (lf 11745468587) (lf 7084324427007554584600) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 102260219002934) (lf 13758980291) (lf 13758980291)) (node (lf 1144045712428351662) (lf 792724802137096230) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1204243) (lf 918820090991050763) (lf 1044942876024799258) (lf 1204243)) (node (lf 401453) (lf 8486511163792654336024) (lf 401453) (lf 401453)) (node (lf 123709085556937) (lf 918836584202731578) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007229) (lf 6272559592575707807752) (lf 2007229) (lf 2007229))) (node (node (lf 12416393353) (lf 109960223064118) (lf 828759099868315690) (lf 12416393353)) (node (lf 12953559213) (lf 9150566931048665137180) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 1117002666804428872) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 7674701293364533772296) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 8191210129628363997196) (lf 7158066364012550996100)) (node (lf 3422904355) (lf 139647037456468) (lf 3422904355) (lf 3422904355)) (node (lf 98530627489893313900199942) (lf 900825483422728244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 1103472078054785036) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552835717) (lf 3441021) (lf 6494001593950499291158) (lf 112711552835717)) (node (lf 1351104630041640972) (lf 1035911484024455192) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121510062301387) (lf 918844280247222326) (lf 121510062301387) (lf 121510062301387)) (node (lf 679987) (lf 1103503965905731626) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 94561624227851) (lf 828759099465662500) (lf 29139004497941)) (node (lf 3959857203) (lf 900805692213329948) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 9150593969139103825978) (lf 14698569923) (lf 14698569923)) (node (lf 140204310257855) (lf 7010438362724686807048) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6862900449933387776138) (lf 139647037456438) (lf 936849889374634032) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 1144008871808237612) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701911) (lf 1144026463994544204) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473693) (lf 5534689831825006821388) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 6272568606372032331796) (lf 10000375941)) (node (lf 368677) (lf 1008926169741606923) (lf 368677) (lf 368677)) (node (lf 40136939708425) (lf 1144024264971190324) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093896) (lf 1103496267847827476) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187979) (lf 774702701744422923) (lf 999900282413105174) (lf 1187979)) (node (lf 8707709976289488486564) (lf 8264979098121896673304) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 126450682986550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147495) (lf 134704134553680) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 1116987273641295883) (lf 1044939578160955428) (lf 85771907383428)) (node (lf 11437512784544503578646) (lf 1144000075715231772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510272585) (lf 1008911876090396736) (lf 6510272585) (lf 6510272585)) (node (lf 3227907) (lf 7231862342004387381256) (lf 3227907) (lf 3227907))) (node (node (lf 10537312397) (lf 1116994970222805003) (lf 1044957171152568368) (lf 10537312397)) (node (lf 21475369008) (lf 8265006130714777223212) (lf 21475369008) (lf 21475369008)) (node (lf 1144037465621479630) (lf 1035947767908483156) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3375405) (lf 6124994649384040972300) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1677860873) (lf 3506533) (lf 6494001592850987663380) (lf 1677860873)) (node (lf 1035923583015338118) (lf 1117019159478976519) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595131529) (lf 126450683002932) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941677) (lf 909811795379175450) (lf 1941677) (lf 1941677))) (node (node (lf 1140957193) (lf 981868290979348504) (lf 7305676349792728727578) (lf 1140957193)) (node (lf 11879702699) (lf 918817892505059352) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 1144050653250650166) (lf 14966989007) (lf 14966989007)) (node (lf 141303956185273) (lf 134705745363024) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86871553228934) (lf 5771788299) (lf 891813892429758502) (lf 86871553228934)) (node (lf 11585104749883086422042) (lf 900805693153017884) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12691900407449786155080) (lf 918844280784126024) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3195149) (lf 7010555456314998652936) (lf 3195149) (lf 3195149))) (node (node (lf 1826975) (lf 1116998269764829248) (lf 127556637884486) (lf 1826975)) (node (lf 9445602264933595545776) (lf 1116987273641623596) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564942032) (lf 1144050653250650198) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522871) (lf 7674539165976971395084) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 8191147079233580695564) (lf 1335429)) (node (lf 15100747921) (lf 5772050443) (lf 8191246189211708604484) (lf 15100747921)) (node (lf 5704851525) (lf 136347495350324) (lf 5704851525) (lf 5704851525)) (node (lf 13208400242012121219142) (lf 1103473177297993736) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 42334217805837) (lf 3252619) (lf 7453367392674450538516) (lf 42334217805837)) (node (lf 12550791339) (lf 8264916047727113371672) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 1035930175722176566) (lf 14698504387) (lf 14698504387)) (node (lf 202317522141232) (lf 1103490771497566246) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10134659219) (lf 85767678558219) (lf 6272640672762163413028) (lf 10134659219)) (node (lf 401425) (lf 9371981900930087698456) (lf 401425) (lf 401425)) (node (lf 1008921229322191048) (lf 102260353433658) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153055660864929980) (lf 7231790284410349322248) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 85231410240267290920763402) (lf 9328820278) (lf 999900283755282474) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 9372062967922403770396) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253801626) (lf 9150566955237920948296) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 7453367386077380771848) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3539277) (lf 8781541968785162420236) (lf 2483101701)) (node (lf 15235063971) (lf 119856096297046) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 981890277923356724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 134702523580428) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7674593214670058078230) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 864774695634255896) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1008916274136809526) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 1103486374122078256) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 864785690750451723) (lf 7453277329477995986980) (lf 46732801187861)) (node (lf 3691405331) (lf 1008892084880834588) (lf 3691405331) (lf 3691405331)) (node (lf 1531270608053633044) (lf 9372062984415078187066) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153061708849987774) (lf 8191029983444245594120) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1286173) (lf 900822184887795723) (lf 7305766433879904206896) (lf 1286173)) (node (lf 140200551866543) (lf 981879282806997036) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451407) (lf 1144026463994560588) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211559) (lf 6272559594774731063308) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3162463) (lf 8191029990041315360788) (lf 13221666949)) (node (lf 94569074278532) (lf 1117012563684425818) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416069) (lf 1008918473160097844) (lf 5436416069) (lf 5436416069)) (node (lf 16040960171) (lf 1103472078725873686) (lf 16040960171) (lf 16040960171))) (node (node (lf 1695889) (lf 83571943850008) (lf 8191210135125922136086) (lf 1695889)) (node (lf 8707709976289488437388) (lf 7379562404179991855128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 123151745466422) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 134705745215550) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447000599) (lf 3624304651) (lf 1044943976207532068) (lf 47832447000599)) (node (lf 16644571321) (lf 837755298369716252) (lf 16644571321) (lf 16644571321)) (node (lf 5839069209) (lf 981890277923536960) (lf 5839069209) (lf 5839069209)) (node (lf 3350935) (lf 8191093033839028895752) (lf 3350935) (lf 3350935))) (node (node (lf 14832345229) (lf 900825487919087680) (lf 999903583229689918) (lf 14832345229)) (node (lf 106115691389105) (lf 7527172396562072010796) (lf 106115691389105) (lf 106115691389105)) (node (lf 1144037465621381278) (lf 1117015860944044116) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3506477) (lf 7010438364923710062604) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110511187435657) (lf 3424615) (lf 7305658332095684329492) (lf 110511187435657)) (node (lf 3288653861) (lf 1144050653250650123) (lf 3288653861) (lf 3288653861)) (node (lf 8560226109437932765320) (lf 1035947767908483124) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927759) (lf 792723702625468452) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957257) (lf 1116976279532273688) (lf 8781415875692177211418) (lf 5435957257)) (node (lf 11745452199) (lf 1008889885857841176) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 8043645209526441345082) (lf 16040714443) (lf 16040714443)) (node (lf 1121531563521933496) (lf 130857453969518) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1677910025) (lf 123154362794036) (lf 127555698212902) (lf 1677910025)) (node (lf 105015911276715) (lf 9371846795140289593372) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900407449651839000) (lf 8486421118188385828936) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3326221) (lf 7674638242969750470664) (lf 3326221) (lf 3326221))) (node (node (lf 12819095703) (lf 109960223162440) (lf 127556906319946) (lf 12819095703)) (node (lf 5033746499) (lf 1144008871808516140) (lf 5033746499) (lf 5033746499)) (node (lf 811043) (lf 9371981937213971415130) (lf 811043) (lf 811043)) (node (lf 3473723) (lf 7010501415318493364236) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 8191102043237306908684) (lf 548869)) (node (lf 15100797085) (lf 1008916276754251848) (lf 127558248497246) (lf 15100797085)) (node (lf 13624713411) (lf 9150620983040286703660) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 9372063008604333998182) (lf 1859779) (lf 1859779))) (node (node (lf 900803498022609030) (lf 3342703) (lf 828759098391920660) (lf 900803498022609030)) (node (lf 162730271342600) (lf 7379400274593406222360) (lf 162730271342600) (lf 162730271342600)) (node (lf 50033081294923) (lf 1144037459110920244) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114718439) (lf 1103492970386636836) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 85765396856843) (lf 882806692369694746) (lf 14026940557)) (node (lf 16040583343) (lf 1008889885857857560) (lf 16040583343) (lf 16040583343)) (node (lf 5436448841) (lf 900822185693216826) (lf 5436448841) (lf 5436448841)) (node (lf 3113082) (lf 6493884492663606050824) (lf 3113082) (lf 3113082))) (node (node (lf 101715094462613) (lf 136347495333899) (lf 7674728331454972461094) (lf 101715094462613)) (node (lf 855787295844221082) (lf 1035913683047972892) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12765696389844702937114) (lf 1008916274136907848) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293455) (lf 882806691161735176) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3342663) (lf 909828289194442764) (lf 1597575)) (node (lf 1008911880251736208) (lf 123151745449995) (lf 1044949475913236548) (lf 1008911880251736208)) (node (lf 112163609419970) (lf 102260219002932) (lf 112163609419970) (lf 112163609419970)) (node (lf 128108608643239) (lf 1103490769484300296) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 86321394720901) (lf 3473785) (lf 8191291198819703324692) (lf 86321394720901)) (node (lf 26941055131661) (lf 864774695634239512) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 105558753935414) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 1103512761730449446) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 1035913683047514123) (lf 7305658340891777351716) (lf 12013723795)) (node (lf 105564995961004) (lf 774704903452196892) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229187940496) (lf 1008908577555529786) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 14093884496544902398014) (lf 8781316786604770230280) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 102814874558611) (lf 119856096297014) (lf 1044942877098541098) (lf 102814874558611)) (node (lf 34638576148527) (lf 918828887084269612) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853149) (lf 9150620998433449492552) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 7453376393276635529224) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 8781587004781436207116) (lf 2483200005)) (node (lf 15235113123) (lf 126450683002891) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 918844280247222324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 1103464382010146836) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647185) (lf 3539327) (lf 7010555464011580047382) (lf 647185)) (node (lf 97318390243469) (lf 1035911484024471576) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1008918473160097846) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 1103496269726875696) (lf 1859795) (lf 1859795))) (node (node (lf 83418980840614172431630340) (lf 94563771711499) (lf 855785095276511268) (lf 83418980840614172431630340)) (node (lf 169328347856916) (lf 864776894657511452) (lf 169328347856916) (lf 169328347856916)) (node (lf 5839052823) (lf 9150485886046581620800) (lf 5839052823) (lf 5839052823)) (node (lf 17249067201) (lf 7231817306008113594376) (lf 17249067201) (lf 17249067201))) (node (node (lf 156132597465100) (lf 102263910203450) (lf 7674737344151785357360) (lf 156132597465100)) (node (lf 9371810785588751483038) (lf 837764094328520748) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 105785658223678075989245982) (lf 9372062994310682837068) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457321) (lf 7305577262904345001996) (lf 3457321) (lf 3457321)))) (node (node (node (lf 319495) (lf 3342687) (lf 6493992585651732906004) (lf 319495)) (node (lf 11544076420) (lf 1035951066443415563) (lf 11544076420) (lf 11544076420)) (node (lf 128106595147973) (lf 119852807913524) (lf 128106595147973) (lf 128106595147973)) (node (lf 15235375275) (lf 1103489670912180246) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433735) (lf 900803497418096664) (lf 828752501724708890) (lf 1433735)) (node (lf 7449485359) (lf 9371810764144247308312) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1117012562409111606) (lf 6375989323) (lf 6375989323)) (node (lf 17114800375) (lf 1071964471708991556) (lf 17114800375) (lf 17114800375))) (node (node (lf 84023517546404981246148614) (lf 105557411659787) (lf 7305703377987562766374) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 7379562406379015110684) (lf 1531963) (lf 1531963)) (node (lf 8120868937) (lf 8486484164185122619456) (lf 8120868937) (lf 8120868937)) (node (lf 3383707) (lf 7305658325498614562824) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 105558888153099) (lf 936856486981271620) (lf 6375596059)) (node (lf 106115557171377) (lf 9371846803936382615596) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025212113) (lf 1035947767908483158) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473717) (lf 6125012663782550487052) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 7453250294686092181516) (lf 286739)) (node (lf 10537345169) (lf 981896874993221643) (lf 7674728344649111994430) (lf 10537345169)) (node (lf 14161600707) (lf 109955995058228) (lf 14161600707) (lf 14161600707)) (node (lf 195719646969892) (lf 16443572347) (lf 195719646969892) (lf 195719646969892))) (node (node (lf 352267) (lf 3457393) (lf 891813891221798932) (lf 352267)) (node (lf 10994466657705893576714) (lf 9371648634557661675544) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416455883) (lf 864793387331960886) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718383) (lf 127554355683364) (lf 17114718383) (lf 17114718383))) (node (node (lf 1450129) (lf 837755301926486044) (lf 127555698114586) (lf 1450129)) (node (lf 4362477615) (lf 8265123213309972791320) (lf 4362477615) (lf 4362477615)) (node (lf 114912858317001) (lf 8486403096093294919738) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105533) (lf 5682263782215928414216) (lf 2105533) (lf 2105533))) (node (node (lf 10268876937) (lf 102263909990454) (lf 7674755353052736733222) (lf 10268876937)) (node (lf 12953559227) (lf 1008892084881113116) (lf 12953559227) (lf 12953559227)) (node (lf 121510733373595) (lf 981894675970048072) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227925) (lf 127555697967112) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3293515) (lf 7305766414088694906892) (lf 1335443)) (node (lf 2885984291) (lf 136348502523988) (lf 8191291226307494019142) (lf 2885984291)) (node (lf 112163408068740) (lf 1035930175722176564) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805324288199) (lf 134705744773128) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552868493) (lf 3375485) (lf 6493992586751244533782) (lf 112711552868493)) (node (lf 1351106279510458404) (lf 83568655499288) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495237412451287052) (lf 1035933474257109046) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1007667) (lf 1103490771766001706) (lf 1007667) (lf 1007667))) (node (node (lf 7748434236364146507923) (lf 1144000076588236828) (lf 1044926384021225508) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 9371720694350722990108) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107619411) (lf 9150566947541339553850) (lf 6107619411) (lf 6107619411)) (node (lf 141304358756543) (lf 6272568599774962565128) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 120407194820755) (lf 126452897726518) (lf 882806693846089776) (lf 120407194820755)) (node (lf 96111964126363120197550110) (lf 1008900880973856812) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 1008918473160163404) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 7674755336560062316552) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3277145) (lf 5682272796012252938260) (lf 10000343173)) (node (lf 303139) (lf 139647037456470) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 1008916274136809524) (lf 1646665) (lf 1646665)) (node (lf 136355080093896) (lf 1103478675661520916) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647199) (lf 702645106632753163) (lf 855785094336987158) (lf 647199)) (node (lf 103915460010125) (lf 7379535382582227583000) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 5772050486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2040053) (lf 1103512762401538096) (lf 2040053) (lf 2040053))) (node (node (lf 702645114753925252) (lf 1008900883591462956) (lf 127555698196516) (lf 702645114753925252)) (node (lf 30239992635415) (lf 981870486713974812) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167561) (lf 9150503900445091135552) (lf 5839167561) (lf 5839167561)) (node (lf 1157564758855778496) (lf 6493992579054663139336) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 86322065875085) (lf 1008908580172857402) (lf 7674755358550294872112) (lf 86322065875085)) (node (lf 175926223028272) (lf 864785692092792876) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862815) (lf 136347495612500) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244331) (lf 1044916486805815308) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3391845) (lf 7674584206371291693076) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 1144037459715145824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 139646433132596) (lf 128106595147913) (lf 128106595147913)) (node (lf 129757540335786) (lf 765696607303057434) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695919) (lf 83571944112152) (lf 7453232287984164061210) (lf 1695919)) (node (lf 4228243495) (lf 8265042148516679974936) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 1144037459110920246) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 127556637384774) (lf 25233924214) (lf 25233924214))) (node (node (lf 711652314142883974) (lf 5637570571) (lf 1044931881713664038) (lf 711652314142883974)) (node (lf 11585104751532957909034) (lf 9371810766343270563868) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510157849) (lf 9150620994035402981440) (lf 6510157849) (lf 6510157849)) (node (lf 3260681) (lf 1044926382142177288) (lf 3260681) (lf 3260681))) (node (node (lf 1302683) (lf 1008911876090232843) (lf 909835988728627270) (lf 1302683)) (node (lf 141300197695665) (lf 981879282807242796) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821471) (lf 1144037459110920278) (lf 17248821471) (lf 17248821471)) (node (lf 3408183) (lf 7010456379322219577356) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 828759097855049740) (lf 1106053)) (node (lf 15100780689) (lf 1117004867103031372) (lf 1044949475510583358) (lf 15100780689)) (node (lf 1613893) (lf 119852807667764) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 1103464381204840456) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1400971) (lf 3359091) (lf 1071957876316946452) (lf 1400971)) (node (lf 102815948431523) (lf 7379472332187444281368) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698520779) (lf 102260353220662) (lf 14698520779) (lf 14698520779)) (node (lf 7449747505) (lf 134702523793446) (lf 7449747505) (lf 7449747505))) (node (node (lf 1543675923) (lf 85767544340491) (lf 8191291202118238208026) (lf 1543675923)) (node (lf 4362477613) (lf 9150593950447406153752) (lf 4362477613) (lf 4362477613)) (node (lf 114912724066449) (lf 8043699252721969889338) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941725) (lf 6493920521460625080328) (lf 1941725) (lf 1941725))) (node (node (lf 828746454143238280) (lf 112159514787894) (lf 1044931881982099498) (lf 828746454143238280)) (node (lf 12953559197) (lf 9150593952646429409308) (lf 12953559197) (lf 12953559197)) (node (lf 120410684874907) (lf 1144024264971305032) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 8191210127429340741640) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3440973) (lf 7453376395475658784780) (lf 1089541)) (node (lf 11208532131) (lf 139646433132555) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 918839882200645684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 1103473177566429196) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552966797) (lf 3473789) (lf 828753600967917590) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 1116976278525083672) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130306155323595) (lf 109956800512054) (lf 130306155323595) (lf 130306155323595)) (node (lf 13651140118577370775602) (lf 1103512761998884906) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 46731190542357) (lf 94567328563244) (lf 7010555471708161441828) (lf 46731190542357)) (node (lf 3557187619) (lf 85767544537116) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 9371954898024021098554) (lf 14698569875) (lf 14698569875)) (node (lf 140203773386943) (lf 7231799291609604079624) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8043492070650799079562) (lf 139646432886795) (lf 999900284157935664) (lf 8043492070650799079562)) (node (lf 140200686117051) (lf 864785690750533676) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690001951) (lf 1008918473160179788) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490077) (lf 5682263784414951669772) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 6493929535256949604372) (lf 11074117765)) (node (lf 434213) (lf 1008926172627337306) (lf 434213) (lf 434213)) (node (lf 5436416071) (lf 112155823800372) (lf 5436416071) (lf 5436416071)) (node (lf 16644907208) (lf 1103503964429336596) (lf 16644907208) (lf 16644907208))) (node (node (lf 1187975) (lf 774702708119928856) (lf 127555698081814) (lf 1187975)) (node (lf 8707655931444491223180) (lf 8486340027006813945880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 136347495596086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147479) (lf 16443572408) (lf 8121147479) (lf 8121147479))) (node (node (lf 85772108734596) (lf 1116987274916986924) (lf 7305793448880598712356) (lf 85772108734596)) (node (lf 11437512780695877238806) (lf 7084387479601361141788) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120967255) (lf 1035933474257272896) (lf 8120967255) (lf 8120967255)) (node (lf 3260675) (lf 7305649318299359805448) (lf 3260675) (lf 3260675))) (node (node (lf 12684861589) (lf 1116994971498381370) (lf 882809992917844030) (lf 12684861589)) (node (lf 106115691421881) (lf 8486367059599694495788) (lf 106115691421881) (lf 106115691421881)) (node (lf 1008928926708908190) (lf 1117012562409111636) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391789) (lf 6272568601973985820684) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4899151881) (lf 3539301) (lf 828753600833699860) (lf 4899151881)) (node (lf 126455045701766) (lf 1117019159478976523) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107132035209) (lf 136347495612468) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906480301) (lf 134705744920602) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 1008889888475185176) (lf 7453250302382673575962) (lf 3288473613)) (node (lf 11879702695) (lf 9150503878454858579992) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 7527136375461634375738) (lf 16040730831) (lf 16040730831)) (node (lf 1153058410315284712) (lf 1103512764549021776) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1253401) (lf 9328836660) (lf 909828290939273254) (lf 1253401)) (node (lf 105016045559979) (lf 8043681221830785957916) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691792315561036808216) (lf 918844280918343752) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3244301) (lf 7231916385199915925512) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 1116998268757737483) (lf 1071965575314260038) (lf 10671579287)) (node (lf 4765294659) (lf 1144008871808499756) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 8486511200076538052698) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 8191048000041778364428) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1044931879968833548) (lf 1597573)) (node (lf 15101075609) (lf 9328836692) (lf 1044943978355015748) (lf 15101075609)) (node (lf 5704884293) (lf 139646432886836) (lf 5704884293) (lf 5704884293)) (node (lf 13208400242012121219110) (lf 1103478674856214536) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 7674728321559367811092) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 8486276976612030644248) (lf 12550758563) (lf 12550758563)) (node (lf 8043708269824413548682) (lf 1116994970222805046) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317522141232) (lf 1103492970520854566) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10403094675) (lf 85771235803164) (lf 6494001601647080685604) (lf 10403094675)) (node (lf 4362477585) (lf 9372062965723380514840) (lf 4362477585) (lf 4362477585)) (node (lf 8265082710607389065360) (lf 981886979388637242) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2089087) (lf 7305577260705321746440) (lf 2089087) (lf 2089087))) (node (node (lf 85232590831888008332066826) (lf 9060401206) (lf 127555698245674) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 94561624293420) (lf 69823350956091) (lf 69823350956091)) (node (lf 990912328639266970) (lf 9371927884122838220872) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 7674728314962298044424) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 8191264172823892541452) (lf 4630585349)) (node (lf 11476983971) (lf 123154362794070) (lf 11476983971) (lf 11476983971)) (node (lf 113812943986883) (lf 1008911876090232884) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143297191) (lf 882782501033508876) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 8191102048734865047574) (lf 7527046286980976582794)) (node (lf 130303739125925) (lf 918817891968008216) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849485) (lf 1117002666804314166) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007219) (lf 1103489672657010736) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122309) (lf 918828887084204043) (lf 7674638258362913259556) (lf 46732801122309)) (node (lf 12550824099) (lf 1035913683047710748) (lf 12550824099) (lf 12550824099)) (node (lf 5839151175) (lf 900825484228100160) (lf 5839151175) (lf 5839151175)) (node (lf 1153061708313116862) (lf 1044917586049024008) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 15944730714125) (lf 900822189384204346) (lf 7453340386469849055280) (lf 15944730714125)) (node (lf 140200551866527) (lf 1008900880973873196) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364418591) (lf 9150566957436944203852) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227943) (lf 6493920523659648335884) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3211615) (lf 6125012668180596998164) (lf 13221798021)) (node (lf 11544076450) (lf 1144034161180262490) (lf 11544076450) (lf 11544076450)) (node (lf 44535120437257) (lf 1035940071326974004) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906463915) (lf 1103473178237517846) (lf 15906463915) (lf 15906463915))) (node (node (lf 1302667) (lf 83572212285464) (lf 8781541974282720559126) (lf 1302667)) (node (lf 1433647) (lf 7527136356769936703512) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 126450683002934) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 1103496271069052996) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832446984211) (lf 9328574516) (lf 7674755351953225105444) (lf 47832446984211)) (node (lf 136352328261784) (lf 8043618171436002656284) (lf 136352328261784) (lf 136352328261784)) (node (lf 8120885273) (lf 1008911876090413120) (lf 8120885273) (lf 8120885273)) (node (lf 3449251) (lf 1044925282630533128) (lf 3449251) (lf 3449251))) (node (node (lf 8117414155484147122316) (lf 918839882200645643) (lf 127556101013566) (lf 8117414155484147122316)) (node (lf 12953575609) (lf 900814489111822380) (lf 12953575609) (lf 12953575609)) (node (lf 1144036915530023070) (lf 1144037459110920276) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522861) (lf 7453160222693544607756) (lf 3522861) (lf 3522861)))) (node (node (node (lf 684626317392527492) (lf 3457383) (lf 7453232284685629177876) (lf 684626317392527492)) (node (lf 2617548809) (lf 1144050654123114616) (lf 2617548809) (lf 2617548809)) (node (lf 1044945627757707400) (lf 1117012562409111604) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927727) (lf 134702523777060) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 1116976279800709144) (lf 828759098794573850) (lf 5436219409)) (node (lf 12819226795) (lf 1035911484024717336) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 8265006138411358617658) (lf 14966972615) (lf 14966972615)) (node (lf 1153058410180968632) (lf 5460866824533992112136) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1677893641) (lf 123154631229492) (lf 1071957877524906022) (lf 1677893641)) (node (lf 105015911276699) (lf 9150503880653881835548) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 9150503904843137646664) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 8191147077034557440008) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 109960223178824) (lf 1071967774337515594) (lf 14966579351)) (node (lf 5570617411) (lf 9150566939844758159404) (lf 5570617411) (lf 5570617411)) (node (lf 6913024035) (lf 9372063002007264231514) (lf 6913024035) (lf 6913024035)) (node (lf 3506491) (lf 1044925282898968588) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155659) (lf 3375425) (lf 1044926382410612748) (lf 155659)) (node (lf 12953313433) (lf 1144024265575612488) (lf 1071978769453793374) (lf 12953313433)) (node (lf 14161584323) (lf 9372062976718496792620) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 134701583917098) (lf 1859747) (lf 1859747))) (node (node (lf 1138699) (lf 3375473) (lf 7010555462912068419604) (lf 1138699)) (node (lf 162730942431240) (lf 702645110525100056) (lf 162730942431240) (lf 162730942431240)) (node (lf 99739700883462732043010058) (lf 1117019159478976564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 1103496268921569316) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187977) (lf 85771235524636) (lf 891813891624452122) (lf 1187977)) (node (lf 8781505959783715651750) (lf 1035911484024733720) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223437) (lf 900822185827434554) (lf 6510223437) (lf 6510223437)) (node (lf 2105589) (lf 828739306377019400) (lf 2105589) (lf 2105589))) (node (node (lf 10268893321) (lf 136348770959412) (lf 7674737338654227218470) (lf 10268893321)) (node (lf 855787295844155546) (lf 1116978477548601372) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12765696388194831515674) (lf 1035937872303784008) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326223) (lf 891813890416492552) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3162443) (lf 936849886958714892) (lf 1204363)) (node (lf 1008911880251703440) (lf 123154631229524) (lf 1044957172494745668) (lf 1008911880251703440)) (node (lf 918844288368394372) (lf 102260353220660) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805726957799) (lf 1103492968507588616) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95117487743109) (lf 3539321) (lf 828747003898052630) (lf 95117487743109)) (node (lf 24741897609229) (lf 900803493190074392) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 105558888153142) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 1103478677137915946) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1116978477548142603) (lf 7453232293481722200100) (lf 14161207443)) (node (lf 97318457409680) (lf 8043555121041219354652) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728595) (lf 1035930175722405946) (lf 1728595) (lf 1728595)) (node (lf 14093884496544365527102) (lf 5682272789415183171592) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120407060603027) (lf 123154362794038) (lf 7674755355251759988778) (lf 120407060603027)) (node (lf 34638576148511) (lf 94563637559340) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305037) (lf 9372062992111659581512) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 7674737322161552801800) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 1044957168736649228) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 136348502523990) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035937878814244998) (lf 109956800512052) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266164902) (lf 1103472078591655956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 90119) (lf 9060401163) (lf 7674638250666331865110) (lf 90119)) (node (lf 130304007577765) (lf 1116976278525100056) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 1035940071326974006) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 1103503966308384816) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657363) (lf 94567328825388) (lf 891813892295540772) (lf 86321931657363)) (node (lf 1387137825643986964) (lf 900805692213346332) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 47834326425623) (lf 9371846814931498893376) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018081) (lf 7674539163777948139528) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361557) (lf 102263641784378) (lf 8191246178216592326704) (lf 10537361557)) (node (lf 1144019871287591070) (lf 837764094462738476) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123710025195727) (lf 119852807929940) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 7453151215494289850380) (lf 3522857) (lf 3522857)))) (node (node (node (lf 581639) (lf 3408225) (lf 7010501419716539875348) (lf 581639)) (node (lf 1368103) (lf 1117015861950873696) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 123151745450036) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857723248842) (lf 1103490770423824406) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1695879) (lf 83571944095768) (lf 7453223280784909303834) (lf 1695879)) (node (lf 3154468903) (lf 900803493995544600) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1144034160575987766) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 1103496271203270726) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279848181766) (lf 109960223064116) (lf 7453277330577507614758) (lf 84023517546408279848181766)) (node (lf 34638576115739) (lf 864776895999770652) (lf 34638576115739) (lf 34638576115739)) (node (lf 5704851481) (lf 9150566950839874437184) (lf 5704851481) (lf 5704851481)) (node (lf 3178761) (lf 7453232278088559411208) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 981890280943468608) (lf 999906881764573252) (lf 4228112407)) (node (lf 12953559225) (lf 918828887755554860) (lf 12953559225) (lf 12953559225)) (node (lf 15101321437) (lf 1117012562409111638) (lf 15101321437) (lf 15101321437)) (node (lf 3506485) (lf 6272586616372495335436) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548883) (lf 3506497) (lf 8191120057635816423436) (lf 548883)) (node (lf 12953297049) (lf 1008918473160097803) (lf 1044942878440718398) (lf 12953297049)) (node (lf 15235342531) (lf 112155286749236) (lf 15235342531) (lf 15235342531)) (node (lf 195719646969892) (lf 1103458883646619656) (lf 195719646969892) (lf 195719646969892))) (node (node (lf 614411) (lf 3482023) (lf 936849887495585812) (lf 614411)) (node (lf 10994520702000933650442) (lf 774702702281457688) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893214411) (lf 900822184887795766) (lf 13893214411) (lf 13893214411)) (node (lf 140203773452495) (lf 1103512761596231716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1712273) (lf 864776894657298443) (lf 7674701303260138422298) (lf 1712273)) (node (lf 4362477615) (lf 9150566928849641881624) (lf 4362477615) (lf 4362477615)) (node (lf 123709085573325) (lf 9150485882748046737466) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007277) (lf 6051198663690790535176) (lf 2007277) (lf 2007277))) (node (node (lf 12416393365) (lf 105562176487478) (lf 8191291208715307974694) (lf 12416393365)) (node (lf 12685107373) (lf 1035913683047989276) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 1008916274136924232) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 1071957875511640072) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3342667) (lf 7453340366678639755276) (lf 1597587)) (node (lf 6644080675) (lf 136347495596043) (lf 1044949476047454278) (lf 6644080675)) (node (lf 112163609419908) (lf 1116994970222805044) (lf 112163609419908) (lf 112163609419908)) (node (lf 135805324288167) (lf 1103512759717183496) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95118293049477) (lf 3391869) (lf 7231862349700968775702) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 981868287690702872) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495239061920055308) (lf 1116998268757737526) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811091) (lf 1103492970789290026) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 94561490010123) (lf 7010528450110397169700) (lf 1220629)) (node (lf 1466419) (lf 85765531271196) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 9371927876426256826426) (lf 6107586627) (lf 6107586627)) (node (lf 140204310388959) (lf 6493929528659879837704) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120409073901723) (lf 136347495350283) (lf 891813893100847152) (lf 120409073901723)) (node (lf 96114251527134608856825886) (lf 1035922479140732972) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690034775) (lf 1035940071327039564) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391773) (lf 8191291192222633558024) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 6051207677487115059220) (lf 11074084997)) (node (lf 3557072931) (lf 139646433148939) (lf 3557072931) (lf 3557072931)) (node (lf 44535120453701) (lf 1035937872303685684) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644907238) (lf 134702523645972) (lf 16644907238) (lf 16644907238))) (node (node (lf 647215) (lf 702645114081869848) (lf 891813891356016662) (lf 647215)) (node (lf 130303739076749) (lf 837753099212242968) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 119852807913526) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023543) (lf 134703329247300) (lf 2023543) (lf 2023543))) (node (node (lf 85772108734610) (lf 1008900880973791243) (lf 1071957877390688292) (lf 85772108734610)) (node (lf 34638307581975) (lf 1035913683047727132) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120885333) (lf 9371864829330008408128) (lf 8120885333) (lf 8120885333)) (node (lf 3162371) (lf 828752500516749320) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 1008908580441292858) (lf 8191291214212866113584) (lf 103914386186381)) (node (lf 21475369022) (lf 864785692227010604) (lf 21475369022) (lf 21475369022)) (node (lf 140202699612367) (lf 139646433149012) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260715) (lf 8781316788803793485836) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 3424613) (lf 8191093040436098662420) (lf 1630343)) (node (lf 127005338427555) (lf 1144037459110920203) (lf 127005338427555) (lf 127005338427555)) (node (lf 128107132035269) (lf 119852807929908) (lf 128107132035269) (lf 128107132035269)) (node (lf 130857051963562) (lf 134702523695130) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7600842271574581133446) (lf 83572212547608) (lf 6494019610548032061466) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 9150485864056349065240) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1117019159478976566) (lf 14027448523) (lf 14027448523)) (node (lf 141303956300009) (lf 1103512763877933126) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 83573018345606) (lf 9328820276) (lf 855785095410728998) (lf 83573018345606)) (node (lf 11585104751532957909018) (lf 7527172387765978988572) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120967193) (lf 9371981922920320254016) (lf 8120967193) (lf 8120967193)) (node (lf 3326217) (lf 6494019600652427411464) (lf 3326217) (lf 3326217))) (node (node (lf 1302679) (lf 1035933476472012864) (lf 936857586492899398) (lf 1302679)) (node (lf 17248559289) (lf 1008900880974118956) (lf 17248559289) (lf 17248559289)) (node (lf 15101305041) (lf 1117019159478976598) (lf 15101305041) (lf 15101305041)) (node (lf 3424567) (lf 7305604284502109274124) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 7453277316283856453644) (lf 1138821)) (node (lf 15101075613) (lf 1144026463994478603) (lf 1071984267414585406) (lf 15101075613)) (node (lf 5704818755) (lf 123151745204276) (lf 5704818755) (lf 5704818755)) (node (lf 65428391780423) (lf 1103466580228128776) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1663115) (lf 3391859) (lf 7674701299961603538964) (lf 1663115)) (node (lf 11611234467) (lf 774702704428941336) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 981886979388424246) (lf 13893198019) (lf 13893198019)) (node (lf 24696963152) (lf 101166210834470) (lf 24696963152) (lf 24696963152))) (node (node (lf 1812111379) (lf 85771235786780) (lf 1044949473094664218) (lf 1812111379)) (node (lf 4362477585) (lf 9371954879332323426328) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556881) (lf 9150503897146556252218) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941693) (lf 828743704423596040) (lf 1941693) (lf 1941693))) (node (node (lf 1269787) (lf 9060384822) (lf 891813892698193962) (lf 1269787)) (node (lf 12684992669) (lf 9150620974244193681436) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867210) (lf 8265123239698251857992) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 1044939576281907208) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3457357) (lf 8191246158425383026700) (lf 872488965)) (node (lf 11476967587) (lf 119855827861590) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 105558753935412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127008828350631) (lf 1103475376589717516) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 3506557) (lf 7231871356900223533078) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 1143997876691959832) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 109956934729782) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 134702523875376) (lf 2023669) (lf 2023669))) (node (node (lf 46732801155093) (lf 837764092583575563) (lf 7231916400593078714404) (lf 46732801155093)) (node (lf 3959873587) (lf 85767678754844) (lf 3959873587) (lf 3959873587)) (node (lf 119860928987282) (lf 9150620990736868098106) (lf 119860928987282) (lf 119860928987282)) (node (lf 1153061708850118878) (lf 7305586267904576503816) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 8043618172539944263818) (lf 139647305891894) (lf 127555698294832) (lf 8043618172539944263818)) (node (lf 140200686117039) (lf 94563637575724) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701855) (lf 1035940071327055948) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522845) (lf 6051198665889813790732) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 828744804740546580) (lf 13221601413)) (node (lf 303109) (lf 1035947767908483083) (lf 303109) (lf 303109)) (node (lf 44535120453641) (lf 112155958018100) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960227) (lf 134705744871444) (lf 16040960227) (lf 16040960227))) (node (node (lf 1302673) (lf 83571943833624) (lf 1071957876451164182) (lf 1302673)) (node (lf 8707709976289488486540) (lf 9150422813661565763608) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 139646433132598) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147447) (lf 15570763899) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1144008871808172043) (lf 7674728330355460833316) (lf 1237015)) (node (lf 136902151184537) (lf 7379535384781250838556) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510272537) (lf 1116998268757901376) (lf 6510272537) (lf 6510272537)) (node (lf 3293443) (lf 7453223270889304653832) (lf 3293443) (lf 3293443))) (node (node (lf 14832345237) (lf 1144016568389681163) (lf 891817192172601406) (lf 14832345237)) (node (lf 106115691421873) (lf 9150449846254446313516) (lf 106115691421873) (lf 106115691421873)) (node (lf 1144037465621479582) (lf 1144034160575987796) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3440941) (lf 6493929530858903093260) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760533807327459983364) (lf 3359079) (lf 7010510426915794632724) (lf 79791760533807327459983364)) (node (lf 126455515504774) (lf 1117019160754192486) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044949476249747652) (lf 139646433148980) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 1103473179177041956) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 1008889888743620632) (lf 7674611231267590848538) (lf 5435957261)) (node (lf 12819243183) (lf 83568655761432) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 864793388674187322) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812360888) (lf 134705745477726) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13745439023113) (lf 119852807651339) (lf 936849888703545382) (lf 13745439023113)) (node (lf 105016045559963) (lf 8265042150715703230492) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900401952093700120) (lf 8043699260418551283784) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3260685) (lf 7305703361494888349704) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 1144019867529101376) (lf 936859785516154954) (lf 12819095707)) (node (lf 5033730115) (lf 1035922479141011500) (lf 5033730115) (lf 5033730115)) (node (lf 843875) (lf 9150593986731289870426) (lf 843875) (lf 843875)) (node (lf 3391803) (lf 1044919785340747788) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 855785093665898508) (lf 1138823)) (node (lf 15101075601) (lf 119852807913483) (lf 7674755369545411149892) (lf 15101075601)) (node (lf 5704818693) (lf 864793387331960884) (lf 5704818693) (lf 5704818693)) (node (lf 13208400238163494748198) (lf 134702523547656) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 7674737328758622568468) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 9150359763266782461976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 1144016568389681206) (lf 1679437) (lf 1679437)) (node (lf 24696717360) (lf 1103496269055787046) (lf 24696717360) (lf 24696717360))) (node (node (lf 12013707411) (lf 981870486713761803) (lf 828753601907441700) (lf 12013707411)) (node (lf 106114751783085) (lf 774704901304713244) (lf 106114751783085) (lf 106114751783085)) (node (lf 941365585509941392) (lf 1008908577555513402) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 69826438225983) (lf 7674512142180183867400) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897410068490) (lf 5771804683) (lf 1071957877793341482) (lf 85232590957989897410068490)) (node (lf 35738356211743) (lf 837764092583641132) (lf 35738356211743) (lf 35738356211743)) (node (lf 999919527894007962) (lf 8486511190180933402696) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490073) (lf 8191237149027105013768) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1044946173620207628) (lf 1409392645)) (node (lf 12013854883) (lf 123151745466379) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 1035933474257109044) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394310) (lf 909804098797781004) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 139275) (lf 3408255) (lf 6494019608349008805910) (lf 139275)) (node (lf 103915460059277) (lf 83568521297944) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886871693) (lf 1144024264971190326) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023651) (lf 882802292242808880) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 94563637493771) (lf 8191147092427720228900) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 1116978477548339228) (lf 12550824083) (lf 12550824083)) (node (lf 6376054855) (lf 900825484362317888) (lf 6376054855) (lf 6376054855)) (node (lf 1148553160883421374) (lf 6125012661583527231496) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 156132597514260) (lf 918836583665713163) (lf 1044939578966261808) (lf 156132597514260)) (node (lf 864796144299262110) (lf 1116987273641377836) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105785658228184424664186958) (lf 8486511192379956658252) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3260711) (lf 828743704692031500) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3244383) (lf 6493947549655459119124) (lf 1105927)) (node (lf 94569074278532) (lf 1144034160575987723) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899512329) (lf 1117004865827602484) (lf 4899512329) (lf 4899512329)) (node (lf 16040878283) (lf 1103478675795738646) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433739) (lf 837753097467133963) (lf 8191291199919214952470) (lf 1433739)) (node (lf 3288719403) (lf 8043645190834743672856) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 136347495612470) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 936856482887630916) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447049751) (lf 102258474123275) (lf 1071984265669754916) (lf 47832447049751)) (node (lf 16644513944) (lf 8264979100320919928860) (lf 16644513944) (lf 16644513944)) (node (lf 6510256201) (lf 1035933474257289280) (lf 6510256201) (lf 6510256201)) (node (lf 3482023) (lf 6494001586253917896712) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 105562176651328) (lf 1071961177267748926) (lf 1302559)) (node (lf 12953575601) (lf 900814489246040108) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 1117019159478976596) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 8191029985643268849676) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7379382255801213173892) (lf 3162479) (lf 7674593213570546450452) (lf 7379382255801213173892)) (node (lf 3288653833) (lf 6346382606463792283672) (lf 3288653833) (lf 3288653833)) (node (lf 1044949476249747592) (lf 1144034160575987764) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8523735119) (lf 101166076616740) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731940489) (lf 1143997877296545816) (lf 7453277323980437848090) (lf 9731940489)) (node (lf 16040452267) (lf 1116976278525345816) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 8486367067296275890234) (lf 16040714439) (lf 16040714439)) (node (lf 1040507) (lf 6051162634893771505672) (lf 1040507) (lf 1040507))) (node (node (lf 1261021641035644936) (lf 126452897726516) (lf 8191210143922015158310) (lf 1261021641035644936)) (node (lf 105015911211163) (lf 85767679016988) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 9371864833728054919240) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 1044931879700398088) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 981894675969933319) (lf 999913478834339920) (lf 14966841503)) (node (lf 6644359235) (lf 8486511174787770613804) (lf 6644359235) (lf 6644359235)) (node (lf 1892579) (lf 9150621011627589025888) (lf 1892579) (lf 1892579)) (node (lf 3522875) (lf 6272640659568023879692) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p37815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2074414c8ab10514ee604a82f301dd4ede38f85c4a64703449918162a76b040c9d9c06d05ea03ba9d8c45d0a154eb60f1808b27594ebe06d80ed064d4eb608c834f268109de0368276a75700dc05053a981b60caa9d3c76b0f994e9626d806107f6115c21a47878f0e03429d1c0d701d20c9a9d0c36724954e7e3b588408efb1df406848979162225c35a539d81d20caa9cdc2a106454e663cb87a4a627004c06893130ea11f4643187d0a72f03b4291539580d607f40b6538f83c6022c9c75393846e0b5a9a3c11b268d05be035816ea72307bc0b64825900a20929c7c3ad0336200c43187a8a6634cc4068538d82ea0d7a9c5c05505764e2611b825a8eff1dfc068538782060c8a9c2c06101e6027403b93838ed61dd2145c36905154e0629685af0b054d76036935ca6ff0bdc1e2537381d24dca9bec08d05154dee18883d2a6f304341f59368a6ef0e741e65375917e1fde45887f68f9f22043e7537381ae0caa9b8c10d06554dbe42188050ef5110e03784f10806110a9b6c05902a11de63e888630ef14dae086936985ea0caa99ac09102060b1499a53679142202a9b2c6ed26c71c1444f88b1115d4d863f287c5911e1f129afc06b023605ba9aec2f526194d6e36886eca6b322fc428c8b110a14d5e234851ea5ef0c641e647f5a5ee1fd2450c8a311411e163c280d0a6ab0ccc1a247258db616cc392535386660d0a9a8c33707520dba3c5c78b11561da29a7c107030e01f29a6c4f501dd4d2e28085d8a69307dc1e4532f81fe4cba9a3c06b03f605aa9a2c28d0f97034498987ca8f9322a43e453438462186413647bd91361ef23b5c89b0ed54d0603180d1264605a299fc8bd0fe94cf61a1933ba5fe1bb295bc04d256d1dce4558772a4971ad4382924b11294ce63b28724a66f48ec43547598d6a1d64435533580aa02da3ddc7bb266722ac3e553318efa22a43b8532f8122012c05b532d809601340ee475b904a03443ad87868f031e04068532b81a210d43c0881f9136207a3e0c7c110c6208a994c3fb0a9210ea940c04f25014c9e04b932589de03ba990d32101a11e5e44d8796a6471e5c44d8780a6431e0c95981608f2722a43c9531f86024c760368270a63722043d3531983c205823dcc8a90f714c5e034807c8f4722ac3d1531589f2177240dc8a910354c4e455877e836f024c0db47bf823605aa3ccc79911021efa988c8ab0f151d6645e889484cb1d643e0425d84ba006c13241b98126048c0dc530f80da0c04986c23504e1020e0348082911b1a643afc75f11194c2e0378403088d4c2600e803104b5498e028926291771c8c3b2c8bb0eca22b64568704a60f0424193523d812606e23f9c6d124790f0e27e85f287830f0c07483c08ec71d8c3f952eda5da1fd2982c23f04821b2a981c0ab09ad4c060cc81bea5ff227c3f0c8b10fc11d76450875d10160f3297ec3090799219e07685da8bc71c142f18867115d4bee9518032a5f31b7439252f78eca201c1e752f5900e1fae45e87eaa5e70c6492a48679162219a978c6ff0e491f8e3f183cf0eba202a977c8bb25db22f43ef52eb868a4a9638292a50fc54ba60ad83529133226435a484591462112427c84f117a1eb23cfc6e50e711d863b0879ea5cf215c43487fca5cb22f442752e3909e22f444e52e18b061ad442988a311314b7e3d892dd91461f8a96dc3950e354b6617e829e8a6314ac298842100262054454874ea5af19c42d184950999149637f87210d2e22ec45e88868a37146c06d8524a5ab1d0437b52d38dba0e841a852d1847208dc1c452cf89fa4a42966c3b507094b2e034810900f9499e20592668dfb1d1c37e52c9829600b413052c7871e0e22962c0d701b61752961d29f0df520064548800a5831d1495fc3930e354af606d80eb04454aee22a8faaa57301bc22152b780d2041c0c6807e80030014001800109ba11542a2843302c64ad641092b391021e62958c445255f188c31686caa55b07f40b952ab81c2039c01952a98c224a9e382886f254b228c45952a3847208ec36552a180de13dc221529f8dca174a94ec18f02954a6e03786f50dce112a94cc10703de061c11052978a0203ba94ac5a709a54a4e2799290a0b7416c2a290a0a52307cc2ea528f8e921bf2946c6e70df54a2e0178152a513041c0f7818704454a1e0838069032601f242dc8a910b505360c0811b02994a162d384d6a50703540718224a50301a423a8080a4ff1b3437e527d8d9a1b9437c527b8bd649e62798522a4ef0cac93ac0e9044949ce0348109010149c60348473010149be08683eb065549b6285881b115220f2935c6e50dd21932934c2f90d25499e04b84f7093917c62f885ef0e3549962f485e50e35496e0f9822104461d2c2f3871a8baf025c202925a8ba7175c07585d2a4af13c492b526380d2042c2388080a4c307cc2f584f30bb1497e03484f108d6111292ec069021611c403f525b896213bc24e525989e211ac221525788d6148a92ac705079a22bc4588808a4a716ac1cb871aa4a316ac38d524f8b024936382884f249722f44565249847a0a7a923c6ed0c16491644f886d916221b2921c2ad24831c143ec888f116948fe288851901dd48f63768723113a48ee45e88baa47304ac0da5237862a1a7a91ac703066e0e6c1b64279847a0bec13c5233862a0ab2918c26b0505) (ReplayFast.packedGroup 6 0xf9438d5483806e1174253948180ee51fe9c1809e830b01640c2547d8ce219b297ad2f5079951ee3458736a8530424a14547980324c5aa3bc39703b950a60269428a8eb0b1412e547385f20c8a9f2c06b27c951c617b9370a8df17ac112546d83fe0efaa35c36905d21e843e4946b001a0a3aa35c36903c6066a994c2c9265151a61ed946785ee0caaa32c3b301dd4f5617b81ff27a94a5e0ff9296a8c71a4ca30c5ff0cd9517e1fa8432a8bb19cc16c545b82da00bc95c5459881210aaa26c5012899515e0088432a8ab13f42255297860a4a5aa29c4fd089151462ff8644a89f13f495c544d8e6a50b2a25c7a103391de601b80f30ef15126199836ca88f129c04f544581b2035c1df544383260d62a20c03104c150fe27892b8a87b0d0c3f08809079950ee23292b8a87318a4225543782c64acc3aa532982024ca2167c1f1031205c2166c2cf059a1c6aa1ac33706de50ce99f88aca863100c95c54158ce25052a17c54902d150b61828692a85714e40a0542983224c5aa13c16327320672a12c4030895508e1b283bea843184c225541f88061112a0ec04f262d506e1fa8434a83313c42255417898e02ea16ac67305a50b4616a871705a1505612d823b0cd9504e201846508555046338871aa81f1cd418283c6a80b4a9c30753d983f605c29ebc02d02a54ef6201842aa76f19cc16b4779813a1de414644098812101c36553b183ca1df2395c3050e560f1a9d6c74124f94eae1a893918fd61f7a9c2c7650e414d460839343831a013498b5339907222ca998c11b02d9061608d818502a14ca629194050a3d4a2e00e928aa5f3022499845318dfe4ce2297c52f0a614ac603792b08eb7138c3ad428b811a0a2a964c0fb27614b0e04793bca57713b49db52ad85da4eb294dc067268549de2729328917b02249c247f38dfe1fca45cc6cd253522de36692c2916b016496448b1821a49da457c06f27b122ae03793d6915302249d548a38e064d4244dc05904b5226637f92f8911f118495d488580d64ab203bc06100ed161638085848b031c042c0419b8116066a050c0890141028e04480a2851b0234146419d811606720cfc08b033d10de0338436886b019c21a409d81120272244c08f091110ce03384328877019c21d443980ce10e2136c06504d905a6031816882c7018c0b1416580c605920b3c06302cd05860318160890f023c243409f8112027a441c50709510a3e046828e8917023c24547218dfe1c821b6c70306d9161e38085868b071c042c143738e060dca1b8c70306e10dbe381836e8e471bfc39147278dfe1c9a03ec06b00f922060c4939090ff228c44c487b914621ea3f7c8a30fdd21be451886e90d322c44574833916220ca3eac8b10fa91ebe45887ae8ea7226c3a9484b9136212a3c6c89b0f191df6454877c8e9f22a43a74827915221fa409c8a9104d204640988108fff204c3ff47e990261fa23eec8130fb91f1e40987c68f6f204c3db485790d2215a423c869108d20e643488388f6b21a43da487d911e21f241bc88f106d21c644788708d6b22f435a4877917a21da402c805110921964028864908720144214819900a2062431c863110521864408860909b2204426475191561d4240bc8ab102d1c1645c8704916722dc38248af915e1c1244ac8b50e091d5e45987048d6b225435a40138eae004a3aac75500251d4e3a980128ea31d44009474f8e9e004a1d6c36903c60ba41d653198232018c98c540d81fe012c98b53c189e24f029c0c70127011c9637f8724a5b3025496c52d58d9a4b5237ec6cd0df94a36366928ca51f1b34947525980de496292bc10b24ad49ee087927a893b025c24e40bb812202ea13ac06d04e909ce0368272853f025414f5249812a492237ac6cd0de91116037844482e701ac0b9407f80d201fa042c069010902e604880b8816f024405b40bd812202f20b6c06b02d9020603480808def1b3437b46fb8d9a1bea37cc6cd0df148e60499238836b024c0da41b3812606ca223c06f088d11260378448a68f06149a352a188164a82939c04f24e54a06085928084f301b413c540b8e861c6a9a7c06b00964d3a0b5c06b03de06240b547bf83de01ac0c087bea813181401954078fca1f6644787d8a80b131c2f854038cea0e4c169540183de05c60358170a7ff01ac0f7818702d54ff633a82d2a79b01ac0f7818727994fee33a84cca52717ac94947a781161e9a9fcc1d300a60552225c06f08954fde0f985dc8f4f067c3d3828ea7eb07cc2ed47cf871e0e1a3d3c7cf0f4d4fce087851e9007218c401482f900a20ba965c04f259501f6026807c8f4322a43d053f1811203d41548041013909c6036802d04e14fbe16c93ed82060caa9f5c02f08594fa604981f927a94f9e12a9246a61b01b4986539180da4e429f2c1ef01dd4f8e018842ca7c308d413053df81ae036c2ee47cb8f960a3a92ec05124b94f76034804f01011e0e27e864881a31e0c06853db809e4a1a9ecc46d01014f5e08884f101dd4f5608893d389e603ba9e8c02d004605ca998d33101412d565a183a116a94f3e0c3806b279b05b400c934e80fb060c03e53cb85f20caa3c7c8810f1d4f260469340a78f206c3b3475b80c2023c3ad93a49127224c9e2c81310220f4a9e1c7a310394f0603684690c6211229dfc49f0a3d4ef61fd848aa777)) (q (ReplayFast.packedGroup 6 0x566606e802702e5188631086caab2f22543af8696ab2b0e4cac9c091002e0254014826105b122364468894ab2322544388608ab1f29841d489a4ab1b037c069832aab17005c01482608d3722543af869aab131c0c434558786664baaac2c5b10b05560e01b8077270622a2ac0c0df01a60c9aabfc75f112955f643688690d52182aabdc2f52ae555e602b80baaaef090c12286caaaeb023416f8784aae708d413955718bb655be06b8520aadb044429054878806521aab5c4e707f6186421d55698c3210e2ab3c119264555960bd8166aac707dc1bf81b2aac31b64391555f821a55760f880ee8973169c25c871aaab70fac1925559821a555e0f980eeaaab13fc224555385e60c9aaa8c4f10a3d553e11b829eaa9b07c417b83df077d552e083941caa9314ac2c155478c22491692286ecaa8b54ac07780930711550e25184a11f85550618a9254aa7f1a643af88a4aa7b05ec7d9553ba6b2160aa9cc66f0ce21272a9bc3590df154d601b95338946027aa98c57f090d54be31e8272aa5b078408c819aa857011ca15552b812a0bf407755298ce219a2a93c5390ae91e2e22f853900ee1e2c0a055258bce076c1125523825248f2991c06326454e660f0819b2732058aa90c05d04c1547e02e8032aa3708b4153937caa0b1d0c39b54eb86420e4c33a80ad05ad538e16f822d05460a32703c1f514f3048c0b94a7583ee0dfc17e83be94af0dfc96c432d820602ea192c32d01b20c92522d2dd1015284633c869893e317dc30549d18cf245f24c0c61d12a321dc43549258bee1ad20aac7490e35053e0aa8019029d232e46587b501122544492808b29c525464a888cb919629e437f88b292a325447038a5692a3291453a85a513021b34508871b0e9227c44658a790dfe022c046895113a2539e1ce8a658e0a1ffc1b84951948a29d42d289810d9a284438d874913e2232c53c86ff0112023444a89510fb2539a4a8c1a9148a29d42d289810d9a284438d874714ca25440458089011a547ca65c2991fcd28ae17e83c69303022c04683911302274419983730ff61f64a7549518b4a291453a86cd119629e4045808d14221c6c3a4895113e207740d489d10feb0e743fa83709423532c04780890ce228aa4a8c5a5148a29d44658a79011602343a3874914ca27c4a908951016a2844a668831267e546c0d49504aa43291453a874913e2232c53c86ff2483022404682b1862a4904158551f8b4a0734a8dc8cb0116023c046951b092a19c42ce859b21ea1b1433382ff2a3b1404349551b919629e437f808f01122844a8cc507267212aaa8bc1050a4154563a4951386ae1be20e1c7b7038510be339871a884b109400e842eaa2322543af869eaa1f041405d550d880a109aa85c3310fd20d0aa84c847116528ae5088a2b2a0f1074256550593a2540e1ce8370aa03022404694c2a9ff1d2c2f94a459456153c52247f98ff24b749aa54fd85324b1aa74c5a329d153e62d294f8a9f71ed445954f983521662a7bc5b10b0953d63598372a9bb0bf41e254c5902e20fa703c85729b9232e465874314ca29142a58a2a919753145328e0714ae168446554f38e024932703c701249a381aa78c38f0e354d9e9b383cea9df085410280eea9d702240468395072e27c4a73c95129870c541584e07a98a2994a7394dd14ae232e2e48e070b36165c35d86c10d8a1cec39b81f7060a232c0478089011a1a2ca61865b297e4032a61c3990cda1c6c1ba89d10e06530a703ca2b298a29942e494eb0e761cdc33b86590cc6381aa6bc13b0385530e045808911661c143da87ff29ae530a703ce0711121a5ca76c5030be5381e1cc808b011a1fdc43483711c0e39b44e883770e3553ae3728a450a9e29d2a74c4950b2d5376045808f29b9539e045808f0b42537452b54e38386260409d8a2aa9bf4cfc3d654d3853219a2a67c7fd10ae1612a62d4cf29a6538c4e894df01120234a62838f0f6625444c087d929cb094415954e38e06022c046898129c322b4199933f06e5537e38d86cd1456158453a54dda98228aaa6dc2990705535e045808d07220dc44e854d3a9a6535c49254d3a98e1ecc3db883729a6295ca6cc7010e09535e045808f0b4a16ac5158a5714225304a6694d5906e2152a69d4cd0b462842a68c33306e5533ea6594cd0ce22842a66c08f01125322a65c83b0fba0224046867312a2094c15954c98a0e12aaa63c08b01120702a62c08b01120e44a61c1c1124953062958586a6930bf41bf9348a97f024408080eea97b168c2ce54bb80ae02e2a5cc05904c151be087946ea96f1dcc40e54b583e6043c9e954b380c6152493b92b502d152c63c98770a95f17fc33354ad807a114c21a93c700ed52ae22c845f238152a682086192069529e02580b8a94b024c2e585c901de00840da54a383ea048c0d954a18cea1352a4fc10924e30144938549d823a07b40e381b2a93703dc02184a7014152660d981b70256165aa4bc111064d50263039408a92b15f42ea549389e6176aa48c02f023e048422586338c6618e4365539da73a0882207c40f081a1b2a3e5c08d05d20da43e5548f85ee0f6ca4443f183b6523c1f4c3f107d21c6aa47c1d90be20cac19680ed016a1482a46c4f10889505e1659416a91714ac2c0548982220caaa43c46508894f5e9528346913701649eb889aa90b) (q (ReplayFast.packedGroup 6 0x540118260a237039c06a8522a1e31db441084570866001403b50ef8cc6199431f50e5871e0e12871c3f508a210ca870c4ff088943062ff866ea10f12ec83bc405093941ae08b81bd0339416617280f50f0116462c8923ca0a74c1498e504d87224942815c57f033d3fee0f0811902d13fae03181e90f093f8e20986ca9ea3164c9334f4185ce09b2754c12702e539c607f80809cc741ac2a2904e94e301b4139802901dd2986380833703324b82427c84f038129561c6871a94a31ba439b4a3b8e964afa518c47d2832120250ac04d010527563588346939f07c4a9549ab91121a7a4cdc49509a9265641c8872931b1c2c384848f09a5220e99c888292eb0e5c33a80b505ad255600c93ea9273094c18882b4926b0e841e7492d812e0254a30492987e62476184869892133d848b8845322e52356437888a8def1b9c3a486f68a4f149c1c98091012a562ca2e47a78eae4b741a145278a4e23544ea817f131a1b5cacc890907321bb436b80950126227c44e87eb10d21c043568ea91cc639c41a882e70462078408c87a69213149c0bf898d1272566406f80d300520c4c98e832711df430c8b1834f235523560bf874911dd149e0bf85270e962354477c6f901c2037c04b80950d7e1b9c372897491ab149c10b8909139e05fc4aa8929128e02440498a15013623544778a5a91ab285406f80dd012200ac00b85a111aa28c421683c914fa10741d4902a91df06647f54527939e23bc48483370e0628c448e8527012e0254338866d0bea17fc92586e114ed149e04b80930a4e14aca5e8a5a923b0384069852102fe273c4778a6b142a28c401580170a0e10b420e91e49203094c30848ef920224745208a1d0ac6083c477491d92022474496890102fe266c07080dd012628ec2ea89aa925b05fc4968935132924b6480817f125a2652510c5050d2d26c62fb924a925b1b9451d8a410b622942480c17f0e9224b448085ad144249f44d84a21812e024c2d2859a934b0b9c3be4901925a05fc3a4890924fa05fcacc80e101be03741e485db041e0254049910b23b60ea41b4890102b64302496c90902fe038406f80dd0126266c2ea89a50dca0f244d8910b23b60ea4ac78199125926c64d88a550b6629824d8c5af0b7229c24d5c199221526960bf8994934300a498e499b8e9205fc49a86f8932b1d2437c493581c2037404b80930d821b942ed859e921324244d5899b0a962682484c9cf136205fc4d28217121206644ca8934934b1d240bf8097012626942d0859d0d821be24e7c8dd1336153c4d049478b4e251a4cac0970122005c04a809321e23fac04d82a7132a50548724947812e024401580170ce2251a4e2c41d0c1126de0488027002e024c0a881dc92f316ac26949758d2619ba4a0c5d50e79238633b872291b3168446a417f82fe438446c88e112ea25024a3c4d509a6144c21549419282153c4a3497592de0c241f683db11ba1c0c9b288690d9e1b4444489b70d3219dc39c496f81220254ac582d092c3182c4aec8710fc9238646c88e11271252e198834491b305fc87088d9131a1b5c4b0825112630cc499e48f787521fca0e1c1c30e092366acc82a1002e00a41f5928711b223dc06f8029263a025404990e921de09fc7a048f3843a0d7a46cc3dd07d6037c014931d0542024400b825b126223641b4825311e524c6381895d122f0944486d2a526a5236615080170052096c04a825311b1241e44f87e126a523de47b825b1fc523de0488093054e0a8c7f448f39ff60a9489a48eb91421bb246ec6d70ec1235604b80930b92166a3b0c70326c905feacc80df01a6005c0148357262e4c740bf83eb07ba085c3b088d512c2238412d893104a6025446e48d586ae0e541ee821707d62352470c01700520984acd48dd9fc623641b491211ea209fc89a48d9a25e42ac1a7911a91ab02440138017012a00a4049815103ba1c542d282d704b6235451088f3129604dc128904f20c60d3c83348d591aa23844e28563139d235619888cf26aa0d0c46c813704a2235246cc2511281233e3f494d88ec323744d58563133505fe1ab876102fe23744cd855113411d863b088cf11b204ec47548cf826a04cc4b74761919e241c09b891682ff05fc0138357002e052cacc8095012623ac4e2896f066e0d143ef87eb143a1b8c0ad897906a505fe06f8029263a566447b890d066e241c1a287e70ec20d5c4678027002e052c0699317012a024c1ee817f02f6413247bc02706ae005c0a580df00524c7406993172b3223dc470896106620d143f3876107d60f740bf817b20a209fc82a417f82fe3c641a78f1091ef009c1ab80170296037c014931d2b3223dc4ba9076a09b25e482c4975866e02540498975068a1f7c843897902b60d3c51d819920b925e68298369209925d6049897912ea06640ad904ca10f0cdc3f5933f06de066451d86e325d141de19b809311b223cc1a281990fbe413482e933f069e0dba47bc02706ae005c0a580df00524c7406993172b32037404b809321c6166c47b85c90792568448083a920ee3c6413f83eb210d56862a88a510752567e82c817b1e31438e2d088f7a1c623dc2a88a40a1c7152c2b188ee949729ac518854b149543865258a310aa223f42a5821d14d53f8e048809501263f8c87082a521c55676107835eab37024404a83eb05a1) (ReplayFast.packedGroup 6 0x3cdc7128fa701ca017c0128015031e57d438d926f08523ddc24f84b9099619d407e82e11f4a3c2426d804105524be44688159128557de034844d08aa1144ae98f9cabeb063c010801503aa052aaf9c025002a169c21355f180de01a47c384551f113cee85092e90bd63ceaaf7cfab08a23e82af6c06f00d238942288e22abd709ec7bb55e98dca1bd2ad5cf550a8a3ca27bec6850e713cee22680e701ca0354037806900463e2c7d48f3b08aa11447d78f9f2972579cad587090e1a1d2ca4489e30a3e3df4262831505b6250aaf3c025002a13062608426ab5701a40378fa908a23e7c22a8faf1e7601b47b58e2b089a039c07180d5031e56ac11081d52bcb1c6caf1c4c30a3d578612a897aabbf09f48a452e9a5d20d3453385651445575e3538344a2d301bc0369169230d4946230922ea143575c03790a1213e4944aeec44d2ba5428603795d7214217acaedc44d2235575e22c95d6abb3115478f55d780d23c840358f0b25d211542a28f1f0bd628f2ae6c821103e4acc3c0800702c54ba62ef95cc9edb4ba47b655d58bee1822ae6c34d2b99191e3f083488c87191c35f8642aba7009400a842aaba31b4439055cf892a199aae6c56b0aa6291aae5c675016a135aae2c3dd044d56fe1fd8486aacf0784ab355af8fc20d0aad0c25526a5566612c8610a5ab1b9496a525180de494422b845d2131494603780691e3a113c78d5189a96e027a1a6c06f00da01ac9288749069a0d5cad091790df247c486986e72b990d361a6850300de01a48c486e725c211fc37895af2b3245aa8c4c7490dea4b848c495aea4a30d34281806f00d2005401192512b9611fc32582612b7e571412a80d501ca0cac037806b227242b4ae6c5452b4950f6198943cab9749441a680e501aa01bc0348015004609844b3845508c23d5413d832b1eed259e4ec896713265726198825506861f8440495a986320f4a928d5a924a142a62a290a8a95b0fd4a5655c184aa258a928c34d0dd6039406a806d00d601a400a802304c20cac928835902ea56e4ae08f2b1ebe1514ad655c1ab7213748b4806d00d603ecae090a90a8a15dc42690f0ab8301b40358281007642cc03b85450eda21342bb55b980de01b40348f652b3744941409164a2d301bc036806908aa11847b2434d869a42f4acd95b90e821bd47ca95c1002a008c13080e501aa01b419589df12d60c6488ec255223944a603680691ed244a41409168ab8f571c502854d1479571e2a5855f13f9570685e95b90e821bd47ca95a981ca035419595a9063227ac2a589e2ab530054011826100de01b40359165216644742a2825512e13e5600a802304c2039406a806f00d60cac7ca827d04fe44e4856913d0a8a56a27cac0d501ca0cac034801500460984ae08f4d1eb23e54ae2d5c304d60c644f755c38632263aae0c06904f63dec7ca82552b7f2564135897eab7b27c4addc95d068556e607380e30bb556de78781791e5156d613f817d20c9568e79781791e29566ead183572b3656baad9c06d00d601a4ad98f2b02fa4142ad9c06d00d205ec0bc8f109e9301b403580691e9156be037806d00d6005401182612b5e56cc46b82552152151489255b3802a008c130806d00d6155c4d3897b02b656c612a90a8ab5f0054011826100da01ac03488ed12e209547a4cf4902f642a2acdc749069a42f437a95a306ae4b848c4c64b23125692970d2e12b3628f42b689fcab37155c2ad8a04a5c323d4472855311d928a6514826b132d42f607380e32b353e5607380d50c96148a1a6c34d00d63e5486f92e12179569e40b8420a17b3cec035806d217a039413f948921914b86036806b1f2a42f41a68f3b2b461d241ab91890dce1bd432595a6a31345ac2ab917f934e09ac531516ba5c2236a7cac34d1e76568c0bd8f9506ae23d42a588e69f2b01bc1a68545245a3cec036806f2312039413f9489238d3cee037806b00d23cec2a28fa8869b568c07280e322d645fc1a695ab078e3e544ce55ab933a0f747ca434dab4645ac8bf806f00da0d341ab88ed133a01d413589fd14861b9c3259450869b01ac8b58a4d01ca038c4f1834d078e26741d090da869b278cad1916b22fe26744b8827f04fa0d3c1a6943ca2ff01ac52680e501c601b40348f6b217a05ec476835713c60f1c4ce83a122fd45ae03595a300da01a437287410e7656ac8c78f6b217a523c0bd916b11da0d5cad6c31913c556aead187410dca1cecad595ad01ca035413f827d065600540118261227d56b6035835707b623b413f817b219156ae37287410dea01a47d795a9a236192cad255a3ab42568aad3c06b00de039c06a852321be48b422c854513f9568e035806f00da47fc8f890d322f21514ad186e72b4b290c135899cab4701bc8f8806b21a6151407286f90e92278ca4483192369568607380e32b421d042ed55a181ce038cad0559981ce038c06a806b02ea56640bd90d3044e1d24ad0c6f92b371b942ed559982ea039c07180d500d2089c3a486f90dca176c7c5558f84da1e640b454d9804200540a84f9580d601a479d834f1f2951868f88619240d5176037806d0dce5142a0cc6790e4150561d0889927d70f3499ec81111894ba613d8f7ea5c309ac47c52bf81ca035419552a58b4a1c6a928c06d00d23d848b18281223d44d613f827d226544be13f91aea243)))) (q (q (ReplayFast.packedGroup 6 0x587644a87032c25586e38b8709112a1bfc38186732c26585c1da873d0e76196cb0cc6c30705585e044808d29ca255ab09c089011a539449b48cd855e582c38a87090be6043c10b821d2c26127c157814f0ce602f4b0a813702762332b0ac08f011202347dd865d1f8d584e0458089011a19cc49f825905661f6c3da821703822452b08d60b011e02240468673129e096415987db107212b420e8a24ac1f17244a4560d8d9e1b943768952ac175834339960aac1b0234044825905661f5c96e87dd06861ab4382560b8ce224f2b04c2550c150abe1578673062624ba448c83911210abe3398671055e24bc4b487d704a621bcb048610855f022404682aeac1310744b642af8ce624bc12982aeac0f0ed439c560584a627c2b01c2f504ed580612995ff850a27c4afec86d0f8557ee29c8144abf300b400c8260abef08d413a5539aa7219a2afac76700ed57ce1fa8436abe3041405e4f4184623d02af6c7430e75579e02c8152abcb1b7c36a86db1c094946084832a911f49444478fb0a4a3116492855e39bbe10746e155dd91aa1a622c8c12b0b21529e07f94a6abb7180c01955d987ee128424355d387920f1c1c68388a1c318a4870559b8256165491e4a7983ee29e225cd59b04fe12e2ae3c62b04ed56e633886050926199a6b4d4d91aa6153c6b454d98a9615546ab54c585320b4aa42c6790e4623043f7887b06a21ac430e49818bee27c433c8980a627015c05b52e988b6129c02180f709ba0fd497490e3103a207c40b88410842158c28552e988b6129c02180f70aa2155c21094c50a154b86045811903c24c4a94ec5510aae15746ed522d80a211cc03f521b844628ec1104f359e6a288e511855514313cd62b0854f147923d6198924a8bd323d42a588ec8007000c2f4845900d601a422684512ba63cd28e2c27b1e5145a63b8881309113e560e480b89233164c0da40038bd211642f4806d00d211542a2891924363da40018a3d0ad617a422a9169089a4b8452383571f29000e2f4845500d2246400181790a8a45a407288ed043a278c18c926f1ef5246600181790bd2151447695db042224642a28971027628628b4c00322d205e42f4806b00d211647985169a5d2113407380d50a4645a42f48003025e01ac03485eb032a3e2c29f88eca2d311642f4511b8962147a7d4c1e90a92058a2f4cfa9000601ac03785e9219e05dc034812f089a48b40ca911b0bd645a48f845e98bd23ea28c5c27f231517a68e291210bd147161f592be83b3076438d45e98bd201bc25c95b8a2d315044764fa980063ea450c806f00d214e4aee8f989f5301a4037844d1f523e9c22d95d31f31427e01f81bd028142663c687a49f534264034806f00d63cdc2f585411f514266034806f00d63cdc2a085530ab20d345334fa58552028278dc5c110ca1e72783c81d128720a424448d19f72231e13f8fbc8c3709fc1409062898309f4832442784fe41421f6c3ed29090f9633c861a83af19e41d0956082b31fa41a440258f3a21942e14003889a009400a800302b2075c260806f00d20f947c3845f23c10f9622c84511f09075e001844d004a00540eb85a70b52109c010801502a601bc03483e51e3a117c84c43e588b2114478d41d782b2000c22680e701aa14742d592e103ae0d5c94141d7889a571c4688a1882b3000c9748fa502b2038c06a81d7031e088a0acc021002a16a494e400382b20f9400192e91f4a231c783921b0b5a113429f8943031e4b82783c06f00d216b40358fa71e6e3eac2f08541147a250e2f986f3031e291c2b888ec918f01bc22c916908c209fc8e2400380061164001844d00de01b4463845f2ba6460a463c3e50006113403788c72ba652aa463c27f00050c7637692ff0689000e1f28159089a039c06a806f00da01ac034909f29b23dc47c38f611e62387c274853f08a20b840f48f851286576c28f84c51e0e127c01080150be207540a588c700be05d410e89e3062a0c7497c800326455366aed8159213e0f94afa844d01ce0354037806b00d2147caec8e251eee3cdc2a094d8abb3035422680e70a3e57d4034853f08a2574caf68f7529b350443a595aca13f0f940ac844d00de01ac0348f151e3a3c5c7088f0b0a92114478d89432b5a039c06a8523211b1d2c1f3871a87cb113407380e501aa01bc03483e51f4a423478e8e1108a23c6ca448943213e148a846c3e508b2423284fca3b064d42367d280e500de42341f594889f4b01bc7d2845908c2427a7d2c06f00d2576478e43e59f4a536497483e5257d5366389871701ca0fa4a444fa5889a039c06a806f00d23e9497495e31f0e387c2288f8529b2148aaf1d2e9089a039c06a806f0a461164768845f23c253664a185f0a5d301bcaf8922d88b211848f7521b80d2116422a8fb0a143117c90e4fa5831e5362214c549147905660ac845908513cee1a48f0992ba1842214d0a102b201bc011842922d21184a5c827d22b110a697490a102b217ac214494381ce0354af148d18ab2153451645e9861209fcadc44b984fa44e2214c429089a039c06a806f23e23ba422f8461243648b4af395f52bc910a622c806f085247c423085e923dd10a63a3874b06b5056697490a1089a01bc03480231e7657c4afb91691f4e116c7cc94b91eaa05643a592bf2bd50566034806f004652e47aa95f300d6) (q (ReplayFast.packedGroup 6 0x4d6ab82c25106855c0e27f92b8ad1314b4b44570190e25822b7fc3990e795bf6434880907a55bee33b8698adf3096495456c98da25be2b5bc7412d6d58961c696250e8a5b22a1ec31504b250f2b7cd35b2def491c44f86b12b5d56ee35395baadeb1ec43db92dd0e0a1ab41a256f392ba27c2b78c3a10e495bbe12c950aaddb180c36556eb8b7216c46f556e9a2ee09fc7c456e78d8e0e0ab72c3a124a95b8e96e96b28ebb1d7437656e184aa39f2b6fc3a128795b7618483d2adb714b46e656d990e25812b6bc25528795b562948de6a60716ac98156d390c6208ab68c05d08555b3e20e9508ad9b040405b56cb826a2adab64c3b52c315b1e2d98720ad8b0cc437086b4a5fb0e6497e56c392ba0d22b60c81126f55afe2a58d94ad7b153c2b28d8ead77165436556b981d20882b58c39103525ac2b5bc6e50e6d5ad612c96b386620d0a736c5a5072239b27f1c4111fc505660ac8704ad631664b57c6bb0e355ab612c809b0565542ea8587049327000c4c956ab80aa02e2b54c55516fd36a62aa8da8ad4f25741a3487390e621d43f488472d3e0d1ab52c30905a55a8e27785f29ad335a46ae56a18a9e31c2b4fc6b30a755a761248342ad3709544f846ab8fce1fa442387050d5614eab07d60f0a755a6623b805108fd5866b0c873aad2f14b4925569583da07c41c34b8d8a9e2e32b49c38303ee06d2b48d2a70c155a3e05982d6ad1b13bc291568b8dce1922b44c5b90b015a1e07583c6ad0b1a9497852e3a5c6161ab41c39302a95a063a0961c940f000c50349d980062762b3fc2fd2cfb07dc1e254d1832e5342b3dc02d247959e61988346acef14540775675826e0d12b39c6cd0e8e1c6ab38c3631cf959be36e83a10e4559b610080eeacd71d1439b56698e06561ab33c53b2ccb211c43952ffa6aa4bfc9ad5663a49a5302b30c6e90c9158e6b1c88c0acbf043c2915625876a5892b18c6ff2c61575e4348757113e4b74aeb86ecacbb17dcac85509aa1214eab2dc8890d2d506636c9418acb327c434c965784f61872b2ac6e70c7d594e61983a1181959463ef8342951b04ec09b8a8cac2f158cb0b564f8aaa15ac6c0564d8b7237a2b25c13b1296592652283d2ac8f007413056458d6e1c6ab21c32105b558963a2962482ab1b340aa564181d2089a976d4d125da4d4ab1fc6490c82192c95c563d8a2617ca492c6df124958ee3258640a12b017426b50918846135a845d08b212a1c7c848563991424d6ab1bc6792ac158d60f680eeac674b744a5563190d2227c9ad562f86325442b16c54b148d58ae179832aac53152c69f56278abe152c62456258cc61cf2b0ec6e50e75586e2af85610a96364ab0bc55f0a962ba2b0ac55515ed584e0f68224ac2308dc130560f8d660d12a70c70329c1070e09d81c2ac1b1b4436b8c1cac1715842a58c74abf7157c2b08c50abd3017421647cb83c61f2aaecc0472bf50f9636c83e4a1e303ec878505981124162ab8c4f32ae152ce0f494b2a94b07e4a52549189fe52423adc0fb0eb5531633994c4a13f045c84f4fa580823e92850c459214140ae0f2902a9337168c4cd556989d655a2a23c0f7288d55460889550aa4b07cca92555f85ee557a9ccc1192731520e07b948285170ba414552bb83d64aea94dc2eb253549de0339276917b00dc45e48b78dfa22da739c5a51ce5572e11f8274a8df136caec491983f22462a0bc5ab2b95503e17c926ea59b0c0ca97524983fe503a8d3c1f328dd44ee0829416915f042445748a981e622a27bcc38d259916460fc85909eaf1d04af44e71809639c23cfc7410f3d3ac617d92489ce706a42cd4e6d8352166436483889c7f022c04694d09077140441ac2ff01dd16162c28f5704fe44ea2c2c27b04fa3de2255c2af2c16023c044808d0ce6161438084ab1292287c12c841d056620ec25644ab855e12ac2c28e6d0e061bfc339960b093e023c0448593106a38fc474c101017920ee3ee883a906b582c0d48e73106a5334b084585a6720abc25585852c165334b088217055e582c25585850112023c25694cd2c220874339849f029e087c05e9615083a245409988e88b0b582c04780891d6219cc2c28705112a1f7441b95012c251616b058eb10b0a19ccb069611011e022437f87012c1e12b48d3841d1469469e2e491a6ac1f20ec41b87dd2c2e5404b07560da99a20ec3db87dd298e540448145858ce63ac4b05808f01121614a80960d112a20dcb09c4ad083a24fab06c7010e0639b44a481a92c2516162d6960b0116023c04487d30fb61f743ec92e510721c14b0f8585299a12b437f96111cda39cc8d3c41d143d39ce2e481a913ad39b6045808f011a39cc32e8e6c9d6316b4b05808b011e19ccb0d87d30fb61f6497288390b0a53344f496110b9227e4466c6ff112912ae15788cd095520d641d88370fba5872255d60b0e2a1c240478089234e20d4a7684aa906b19cc384808f011a20d441d883711421f74b0d88952c2e5404b0687370cb2196c758561b81120234a72893aa34f19ccb05849f0e12022404696110a0e533441a883b106e22843ee9617234e586c39b56238dfe1c0452f51a78cb6469ab10c7011129469e0478089011a196434591a72a2e4032b0dd4e52c192336157960b119a5844a66883b106e1f74b0d5617912a1bfcb0b561d8ce65872b0fc7031129) (ReplayFast.packedGroup 6 0x16c444c56438152590ac22c0510105610e3348eb10c916106048809709a960fe36086c30259007e1c880dd01be0f1c00f583d81fe02eaaf2c6d12bc918ee31d86cab0770e7455c583983fe0f12c1bc1f129b95b6eb6d8d70b06b45bc13e8f82b06700cc0d2971eafa307c45154d3fafa2153c2b28d3e9a5f1c043818d2eb0631c7c8a2582f85125122c16c093012a0e22b3dd67b053d60ae8ea91e70e3e47aac0ac097302960a60ff8384b04f0e741b75825a926166ac11c39b18395f960d397e4b043176c2cd581f85e60be4334581d86220a1aa23c043288d606e0fa9819824605b2c0bc1f7247960562028032af8f04540b14411882212726f3d6eb1bce16cc6fb47e38fc60d0aaf2d5e52f8d5fee1808272888b13f422255678a92559ab6dcd3b073633cab6ac39d079d593eb6d96d51ba94bb6bfd964ea26b00e403b4f4f84a24bb252eca5d1e9e44d488f581384a20a0ac08c1270d95600606c80d70789297652e98008a3b13cc28e580fa2ca1524859580da37e3e5c13f9180b0173ddc2a48f2eaed70c0c139564f9a020ea46574da19b42593cbb58ddab0130e74978937506e12976140827b1ec1271e5368a5d0b5e29324e0c9c1139a152c4e34a339466152c5265627ac4e318c2a98c46b00f3e348db980584fe45eac01c0b512f15d4e1ce83a119292b661cd8ad8961b1bc40b9819496072c0c58685b91609585eb0b975296232c442d78b0ab003458c89a8f70afff0d0420457fd99ee0ea465257fb87420e7464e57f98b5259cabfbc11f02421b2abdac6d12f695fd606d80eb044d59b6106966cafe716aca5057f18b4a165abf7c33306623262bf6c3a1181d241e483935aa5df4bbcb37541586325052bf5c2310f955fa62829510afcf09ac6ff57e58a6a1662bf1cc0b0752307abf0c5090a0e35da446c319111958e661c83a118255746b1c95d0a8cb0ec4a3257df83420e1abeec6730b5228eabedc39701520c8416b57d7afb65f5c2b3854d16155f6e6e78b010ab6362abecc5511a7d5f5e6ca855115e15f3627e847e95df5f3457785670aa2364a3f9c3a10fe515c62b2857115ed5f56bea854f0ad22a62beacbeb0aba2a5abe9d7d30aca153c5ef57d397d615645ee57d19a7a15646a84dc79b8e15942a78d8c9b8f371c2ac8d82af9f15342b38aacaf9b373457f855b1b112bbe577854d16115f2e7848342ad3311fcb4c9316af9306a42ce57c78db237babe2c0d901ae0f1abe1cc0504b2321abe0c2f7078d5efe1d083ccaf571074bd557bd8b9253e2bddc25912c1596e436965aaf73094c5d357b7aeae22b2bdac6db0dba337abd9c829107d5ec637387472f5f192c37a553b8db616e4296953b0e41544e3a39512af5b0e843b29636af57106c6be57a988362402b87c41d083635dab6dc52b2db5576e1dd970f0705145e28b850f01dd56eeadd860a8c031804aed57a783520e12bd2c5550ac22faa66cc6d50dae3362bd1c7d510115e861898286ab0b16c4ac2935911315e7e2b4854f16095e76bab87deaf37084c0775799883a106c6bc523190ea1f1c91840d181a221842e0579790ea21b44088889079a5d8434c57958db614b42dc953b25e15e4e372874103ba063c37c579190de27c2bc7c64b1ead59d6198967490ff0cc4371887eaf1b09545d9578b883636cabc4c6a50b05566618c8698a5df4bbcb594b038b6216cc58142b384b2566415987dd8fba21d2bb4d7690d3d224e449869eaf0f235434f5785862a5504b7dc86907322224b7d879eac0309acb00578385fe1e7abc0ca4506895dfe135861caefb13e42ea56778a1a59da4b0c96106855dee09b931aaef3041c042577784aa0cc4ade5775a5ba5ad2a9bc6e52a6d5dce207844aaee35994308469d86261a72bb7c50509515db61819052aea75d4c6c0855715cd5d56baa8d8f0aa22bb2bb5c56d1b115da63af880caecf159c62649418e8a2502bb2c6e90e715d8e087822701d61482bb0c67707321e7abafc31917955d76b608704aeb70c4c34c5759a622207234dc3150d355d5e9728582aeab15342b38b04aea7154c2b68af6a51f0d5c94757518b665062ba7c5ad07325a02ba6c05703b95c9eb93859c94570e245158384ae9700b40188536ae9316b4b40574790ee221aba2c3110d315d0e189831917a55d061889414ae7f036c2ed573d90d222fc393531b86624baa6dac5ad0e751d562a78db48337045c0cd931b0ea95cee9269548ab0b14acac257398d5a0d0ab9bc3150eb936866d0964eae631b5c3698cd29b43158c2b38da0ae5b0c4c15654858dba5212b5ec311079957eeafd8c512e5a320aafdd6bd2bf615ac62356bd989a1594633564f962a2bbc2af8afe91cb000c472401f8126007cb8f561bad7a586cb279730ae675c641c1571bad7a586cb8d8aff253a3732b5ed7372d7a5ccab9bcdc91bb615646c25735821e4c0ab99cda10a9a37aab98cdcd0aa63622b97c5070a123112b96c55318e95cae27c84fb2d6d5ca636b86d518255c9e27c85daae4b155c62457238aa62ab2b90d72118fe16bc63b57218b6616c4637571f870a0e1c04a9718ae3b024c04a8386ae3715bc2aa856b15d15c6619e833f00655c5e049809103b95c560ee8101044d5c4e0828522aa6f1d04a9b57118e024952b87c2ff0e715c363848738ae17198436557098e8a0ed439d5707aa7e))) (q (ReplayFast.packedGroup 6 0x3cdac56c4dd09c2472ac55c0310052008c00d83912e6562a611a94b8b14f16842d481b4b14b1c5438c82d6b07b012cc1e436d87520cdc1b656bbad760e22c51c6d70dd9614e3398299070e0e0c3638129123219b2292c6790db2149267fc09505fe614a656cd6f19fe0ea4656425f8dc209ac12f58a189e21122c4fd14d236e09ec8bd57898b6248ec97297890e4162763a298490e75626e20c8608b133043c2f95451a8a21a4ac4bc01d0101625612a8253173926864d080eeb12700b40a55891806e0272c47c11902c5623695194b8b11704640ce5889aaee0a7ac43c1f706fe5262c42c57d0369620eabb92d8b1031894365587f85da1df2c3ec463088561ee1fd84e3086961e601b8076b0ef07f4754587581362a7a1b7c33706dd61ce0fe8170b0e302340458fe6afff00c401797feb0df20643bd586d809e0982c35c3970ce65fe2c34c10703de089ac33c23d05f64c72b8ac1ef2e2961960838226b0c713dc205844aa7d758dc18c93eab0c30be49d49268b01713b434156f78b4217242cc56e7860609dab51c5c72d46165a96fd2df260156eeb7386a32b755b9eb7b86ecaae70c0cab956c980ba4f8c131565b89f2127242ec5c1033a1e8c42e56598ce20552494c399111224a2af0c87d1185571624d8596a66f58dc99b89f0ab5b0174c0a5517896e545aa7cc7470de9536e9738582a9a718648f954878ce24132992c1ed0126043c992548183da06ca0ecc1db03b150be33a8324a7cf07340da5305a60a09d29e9c631290d4cf6225803104e94a3e0f485412f8d4a0e27490e2a32313742a290e2a2ff042c03481ff27a5437627183fb086542f622f84a5290142c614f82450ccd3dce09189188f1700e43c54db587c60f6438d4b0d83d250ba536c3f508a214e42104a33820a13bc25b80b9003a12724e0c15d138223b4519856f148d28ce0ae86810bd227044b8800313fa0d343a085ad0e6e19dc2f08f570c96290c2fb965b2c1127062f4868113820d343a093ad0b5a1cec07180d52b8927060ae85550aae23ea4a6c3991b69250612a95bc919317fc13447e391920d322f4cf3502ba25042f485b30a960d3451645e982ba250434080e501c603540348971148e28642b185e92a2a25344f1832b133a0f1c536880b06621f8cad687ef25a609f47b9494daa2a278c53683ce928328cc0ae487b8d920e12340c94d0dca0d344a086c1217a42c42d28599032e53e40ae887b0d021bac5868a331382228c3fb88092da942c63409282929b3cd44a64e93a67a5b52586c15d13e60d3437289f70b66278a536c9e307422672533d1df0c32475a531c1a9147b0e441c24a378906199a340cf350d01281624a94bc93d706649c049cd8276252a4e3d6250b2d269e199836e92f70cdc1a846818d022536bf98a468d030574340834c928305744e385b30b6228da464c8ff0b6623b2340c6e511922864340856311d91a060718069004200549478681161923262d98a3290f726742d989b28d03083c0a946159ec218647c344298cf2437212fc33707360d420aec97b04be09542148a6702ba1a14b648a6c8a8f0e3ca6d4429800628144bd825f00de01ac00a8023069a192c1308255216210a48ad425f94c625ec2fb82552c1221d43f496b3134d05760ae8a67069a16b4b5b8a6d0006281412f8a6322fe57844c0434b8bee22fc46088c310da21ec3af965884bf01bc036864b0c8505764f5806d0dd6057453186d30dda227c44e87eb04be29b44d3917f0d020d2c1a88337139a0ed43279180869727ac4d3874501ce038c1cc873912821cf435b86bf147a0d2c33992c10b12199a1a5c0e501aa01bc036806b064e2534189916521663a4c30a85470696225a340d17f00da193c8c8425f8da61bb444e923b0cf258dc1cc825f0d020ea44d34681929a27341c6867f84d20a64b73425f86265c1a0aec0e701ca038c06a801500464f9c536935b0da2227491d87eb0bfe28f42ed89a730c25c1c0ae871f07522734134832704be2534129913e82bb4f9c536806d00de1b449ad889d24761fac2ff8a3d00be269cc3097070cfe1a04452875f0d3e227c3f088c901ca0354035806925e216f4c3189cd04d20c9cc05815d301d09a633994d282bb09a413e80fb248e551c3bf86b10bf200f41a9815d0ea1618e4d380e501c601bc0348365066e0f241a883530a923e4413e935312f561864d38a6d01ca038c037806906262534339866905320f244e6833707520d44978835304fe15247c853e780da01bcb3085f5134e1b5c9f349eb80da01bc4f5864300062814325986293d727ac06a80e50656298cc3098639e6a299ac30c31900de01ac1a685ad2d6e29b433c91cb0852432a9f3d3e712f55fce79a8a2d0a96299ab1ec5a72c79260636c8980a1e3137487857e5816a5fcabe4c5a52f9153161c794c49f4b03d47d2499b8ce2266aaa8c4692aa154960809524ac3b1d04b0e55cd8b4a5f92697c6ff1a5d4c86031932087e304141f855b580c65732268c27d2b69133e2688715099d617e22e803d00ed6176190831f01dd58763728737060a5872c2dc04d00fd61663c388050d05615e37486910e71615609d9354a4fb1d0c93e5853821e4d32c28d2df26a9613e39c82ff2bb60e1c09481b4b09b087cc245367a6ce1bb2c25c2f92ab161261dc83b701dd5e06bc096d4b08f) (q (ReplayFast.packedGroup 6 0x4b2c7db947105ea6532a38cfb905de1864115826d1f7e0d3c1f594711f81654e083808508ea651aca8c4750109653e076994da6e2652e1f58fbeb2931a547e759478d2a3f22ca2c545279a3ecaca1c0853283064c7df593fa50e3efac9ec467323564ee9408fccb27309ec13f8fcd1f6e3bf434a92811f9145fe27184dd1f8e3f2404b917eb26f64c47df593585023edac99c18b08b23bf2c98c18903be05c2c97c18b1f7d5b6e30c83f509d610eaaa1c7f9134d4bb61ba839725b1188631386209a7311948704cadad7a2914b824c9b995a34e41cd8cf095cb32b41d0839d19352b6655d8ad915c92aee55d8ac89faf4bb4b6d4f2d99560ea467e4b41871e2d02789cf1302f23cb27e8cfd1054e0a8c7eb4fd19fa20a948564d579aae2dac09d8c40963f2a345804a7f94fe550c5928137163d550e0998135174d29fe54b8a7f02762a3a851c5ab09994276aa1909c9cb7396c85184a51f91396e25384a11f8d391e72d8e833252391a966c4ff259a18f4018844ab25b074cc91592b9df23bac30c8ea0b253151409c558381e6560ac93c6cd06c638eab38c6cd2ce1648e0298152aa97015caa558fb928620faaa5c40531f54f8e00d93e29cd304e436682551cd2152c2aa8c6a9cd3095436699232a9539462a2853f1cd12c467338e51162204e2c92c4ff0895648e2a78c82b2431b341b18e1eb23f1b341ad8ed4b23b4c8cada983b801e10cab65d14d22f609f47c64b41a58e07dc1c14b3d882212741a086ca95132a245c2813716792aeec1d8aba951b2a34b658b40b0b70924a625821873a0e8464c50898bb260840774f23a1123c8c13f90829ac3042cc2d4d2399ae348c1cd8d589a5734ac670839b1ac1344637f87031a21646e0288080ad3f04ecb4f92ea94830e74c634a278492056250eca1d0a9e15845204a1d943a1554513591982764baac8bc5a92815608607080dd012e024cc105915854e0a94832582d871a60b2bc0c6731259494e33a9252a183025c04a90c08c7f1b0c363863ea8c709241684f05a8c619aa781c3332f013bfe78199151dfe0a8c7825915854a0a9c7a659138bb616842ce5911875214c23d5c7ab105e122a9e1c095012649da3e7c09501261f3a93bc38d070d3d2e93b93c320553c0e7818f4b05523dba8acc6e90bfe4562c87c32b05a10d06018802f06815bb637496ecb21b0e3c15c82f7071207dc077590b9d7a504c76058eb9c5a63ac77947dd856a1f743075909860a19a2c78c4fb285948b69168c6a95072a8455f813b150563ae22b8eeaa45b107462f413982721b34916990918c548b69168539320548b6366922d1b9938262c992909b4303ec07c8ec482cb04540b241399b4263c40c48e09027263ac29c8255255163ae09c8da1042248b4c7558f19b420844c75821d02721b341ad98f1245b48b466649318dae24c2c78cda1042263ac09c812f0a72159409d98f116e504e66d0821d025e1b3409c835b18c631d429c8565189263c60ca8ecf08e63b5209ccda1042205d43668189030e318c63a8b370a72159409c8ecf18923b547048e1f31e211bc7688ed309ba03ec03b87671036597421c5909ac1631c2c83c253176164161298baca8830174a20842ab2070954b9c4891912212bac72c6b1068548b636b86ed113e1f8491696b2adc31b3432a522d84aa318a719c81b10913686c838da10ad215bc0be96e11c66552cc818107010a50343668217245a0d8c76a8e3b08ea11b4c6fced325d23b42aa5c25518cd38ce08380851c66552ab70d9071b4215a42b7817d0d9a387c1b19903042e37226d0c17d02f21b34c6f96e131ca36846358255320a084cc85990907d6552c7118e1904ba01741308031046e25d4216554ba62e552c0288e80b2171b3463582551c660d7c70f4e33a81a552c7198e8b08ea11b474392e91d05641636683631cc261a470f56e18d9a085c91683630a72387c635954b2dc1637ec8298dea45b1b3410b83631daa3b3c70f82152459642676a8ecf1c3e084c91659078d9a641c58457398c2221d43f497392551641ec5d8aaca78f4f1c86e47598eb21822c82c6cd0ad204dc09a8b3eb2073ba4c75856916fe04cc63159019b0a04ec5bb58ff8bbe1482c7ec81b102949b626e926d21b963ee25d842cb1f31314a5d58f788c611a4770518981ee43742519188b1eb38b42328e22b1e7079cbe358f19daa119476758ef821a0b6ac76c0fb30bd63ae3668c750d9a373409d8b90a6cf1b5c9b358e9972a04ec6ed58e780a24ef2c72c6cd0ac604dc64158e384b22ad2c70c6cd06ba3b3ac6fc6cd18d62bfc0998b86b1bb2e1c09b8b3eb1b7055c0ca4b19963204dc6434ee9955a2a1c09d8af694db011c5364b118a8a15047744b0396062c4458b58d98dba1bfc1d488bab1af19ccc6ac5ff0cd1241e12a8906aeff1b84bbf58d3a2f643541a791dcb1a34d84c0958cf8bfe63363428668b1970e6c91a83cd05125a92c64c39b318f1c0c92a58c5876a0fcac61c2592b756306c5e8648b17f0a5496351598d0a18fa7accf5908b24562c5ec30120a562ee12a95bab1731c043ab58b7890652bac25c501309562d634296b6af0f5e1c30858b3892a39cac58c50109f252bac14c1f9305145b637486850c8125ee135897a9edb45b47b68f5ca2db45b413f827d228145b6896828122d962be030806300ce) (ReplayFast.packedGroup 6 0x658c7e492b90f5311a47e647998f323d02317c021004e650c245c10d01dd0eb6cba952f1f9d0e2e17a827083171ef4a108f40824f1ea440187d104620d3c1458311075901ce00c818b01b201cc7e782f91f7a0c0c7dc827f325e3bf2039c48b0316048c7da808b024e04940678e310c5e3ef417a88d100e63f341c592af1f890e2e7dc806509d61dfccb187c11f9101ce468818b0c5e3ef417a8fb900ca048c7da82f71f820bcc7dd8369024a0e2c245808b019e644c3bf92c31f8a18649e68fbf1dfa01cc0c48ad4a587062c076802f089523460918fb5031618bc7de82f71f820bcc7dd836905ea3ee411880cf26660a3a317d9391f7200b409281271c623f3413a862f3101188613d8fb70d2a64ec7e4448b831603b40918fb50042009c0f18fc1001a557c18088d11df9062e01380210916062c7e082711f72049c092802f1c623f343108fc5256211b477e92bb84fe4aea310c0270042122c0c58fc104e23ee43108fcf32724aeeaaf8fbc905f1c74341462189163f340c58fc1024e04947188621105e3eec3498125024e5c2a417c02f02460494093848b004e0084ca180ef1c6209c47dc8fcd0c424aec078818b1f8201947da808b019e0a24c9986cb32821cd47e581e50f0e20bc961865f1f8d6506ca195d2b2671cc4ae9448b8916062c7e082711f72658c4308fc91f9e64e47de97eba91e3efa245d93709b2036c0c58fc104e23ee403281231f6a022c0678787105e122c7e799391f7a6504195448b89b213fc28084fb1f8a3f2c9618fc6831709c47dc806502463ed404580cf03c6062c430848b09b213fc28084fb0f0e3f147e58fc7105e4b0e2bf92c28917062c09381251c62122c3108fcc8917062c43081231f6a09c47dc8127024a00bc95d848b32aa3f1a245c02f031664ccc928fc510c2048c7da808b019e078c1388fb900ca049409392bb0f0e20bc1fd8065328638c4245857d32c21b2c33097eab2c31cbc2ee5933831621840918fb50116033c0f182711f7201940178125024e4aec3c3882f1f9665847e3857f09160fecc9959619f6a655603286632fd75fac7dd52bba5763f2c2749933b24a3f1295dce31324a3f1495d84e31f8d55ae7de943f84fe3bf295dc6930cbe1cbc36548618042009cca180f132c603bc27a8fc88317048c7da82711f72008401399431f9e062c078996301de3f2427884f309de3f147e58fc70afe14fcab588612575062e7e7943f02463ed404580cf03c609c47dc806532261e1c417878510c600bc0c58fcb326618647e28fcd30c6111ccbb8fc708ca3f242bf946f1f8564ce38f80cf3015062ec89802f28aa3f147df82711f72186403281231f6a022c06781e30f021dac40f987302ea062cc9999611df9644e27584e732a950fe7e782711f720194091802f0042009cca199130d7e1ba40b8997909b213b427084eb1f963f247e285db247e50facbcc6131f9e3ed40f183990116033c0178019004200b43c288630d061c7c7e5997909f262c433787170ce65c7c14f59798042009cca180ef0436176ac89c127024a38c42ff86ca819f0b74016931d019d40ae8158fc68c7705a495a90dc8c6b18d431d47ab8e6a644c29a85dc819f3ee41768fc105c23ef401380cf0042557a067cfb905da3f0416e994332f20f241778fcf09f63f1c27f8fc507f614047e582e71f760bb47e080cf02260d941bf8fb50afe1eac815597985de1a2c7e7570b8e625c2acb7c7370d7e199ac7dc4e10a063f1c72d996f07ee63eacbbc469287d65d627084eb09ce3f247e28fc7012e22aacb9cfc103ce3ecc0f18fb50246650c0c4816cb2e318a4c31596fb2c6140c7e38e5b09b6142a9a6c2f926995b6e13d993b1f6d4c3e9878fb90f824de6c9c8fbca61f00f41fa84eb08a2184c21a88250ede207c03393791f7a03e414080771f6e54f49878fc130ce64c41748fba8f83184c2188677001a3bf408899431c623ee432182ef04fa3efc7db948f24de556c1f582c7056e0b0c7e080ed1f7617c411882270a4606242378fb31f860d3c2a2826d0f825b6acb6c2eb051965aea078fbeab6b56d4219596984ca3d02cb3d85f1f85659600e807eb2c703eccac596180ee001421a595f889e517aca1d94332b1657613f8fb8b29b15047e55943b2863ee4074827f329a3ef2cadc0f932b3003477e592fb25e4c5aca1c00d1dfa035c074931d046a3edc1408fbd06563bf47df828107d63ef2c4bd31d1f71170e29f92830b8621864308820ab1f152421c5575856e0c9a92fc5451f6507ee0fd8172a1c704349f2482389b60fdc24442fb88d6625c92f400d9f9a00347e288231f9e438c17d400d88da003217dcfbf281e3ef2006c1073285002630980091f920bec7dd82f51f7a0c0c7e7806305ba55d4431868301da03a438e871f1f9617ac2ed400985ea3ef41819948800f079c031834f000e1e049a087bd001a09b2003c0070012563acabc2dd05ea0bdc7dc8fc104620d3c13687991ff560460929810b2ab3f1cc318fc4b22707fc39a866332261772ca9c46d1f996516034810901dd0ba604682e90f01547e204951eb2830f6c7df593f82e63ecaa38d2b901b602028bfc4e922fe3f2a871d0e31f723efc9ed827b1f6d438e4118fcf060618ac139801b327d208e9e68fb310463ef4ca0995290476504a4f8fc309d66514871882304ca))))) (q (q (q (ReplayFast.packedGroup 6 0xb6a039c111269900269869934800f38c40668fc5024e3ed4094812b000e13ac27484e309ba3f3c7e58fc71f92164c32f86cb0e5e4982003c0071f9e00247dc81611f960084013800d309655aa003c00702c23f2c0c58fbd04e201cc7d980091f72099406780cd1f8a1864115418b801264e47dc400784e200247dc80cd1f8a01cc7d980cf03160e2c7e78619000e3f0417b9378831703b413880091f7205847e580cd1f8a01cc7d981130186658ccad8fc91f7a062c17c82f302d23f3c7dd879b0c3265a21c5c27100123ee40398fb3019e044c18282ff1f823eec0f3834f279109c60668fc500e6497a004c2710c4a0bd47de995b00e63ecc1808fc103ce0022136c4f91c1109960108027328603c4cb180ef09e63f220b0c02d02c23ee498f8fc102c23ee41c58fbd32b601cc7d981e9005a09d4004931c82c3067c7de80cd1f8a05847e7861904ca03347e280731f66044c17982f71f763f041a78799161909960398fb304ca658c3198fc9069e5fac7e04265819a3f140b08fcf0c32067c7de80731f661524067822b800e3f047df83db26e105860cf8fbd00e63ecc0f480cd1f8a15240938fb5019e044cca182f910c20584991934102ea0d3c7e083df021a0efc0d28220833f09fccac4161811a023c3e08fba824f03347e280731f66018c067808b03c205847dc848b1f7a09b4cad8613024e3f2c2a484e92ace1e1c0ba88252b1e10ec22683f51f8609fcc228efc824f09947e0802709163ef40938021328608ac7e78197019a3f1401780190e6a067c27183ad1f8d067e1158fcf04ca3f0439a802709163ef409380213286656c2e280ef00e63ecc0f0808b00c6033c089877f0f460f241b2819f0afa4f7a132c48b04ca3ef2245c22b1f9e0084013994305f2218424585c584563f3c0398fb303c2022c0668fc500c6033c26c84fb0a0213d43c38fc71f963f2441285c484db08ac7e780731f66078404580cd1f8a018c0678fbd32b618843c3882504da13ec28084f51f8e3f2c7e485c587f6152422a843284db3ef4cad80731f660784067808b00c618843bf933302c23ee41368fbf069e3f0409385c51f7605847dc8231019e650c147836507ba0efa2e2c0cd1f8a01cc7d99943032e08ac7e78fbd024e09b40b08fb9069e3f047df87a91f961524cad81e1019e022c03186210f0e21943bf87a302261eac38e85c50afe1f063318fc68f57650c1e4866306ca40aa3d4c027004200bc00c873524920f241ea97190f560e22310c0731f6605847dc826d069e3f047de812704563f3c0cb80cd1f8a00bc00c8021004e650c27484e31f963f1c39a83ad8cc60f24b8c95d284db3ef409381611f7203347e282651f8209b48bf943e84db3ef41328fc132b608ac7e780731f66078404580cd1f8a033c08993410a9251347e54265824e656c0b08fb900e63ecc0668fc504ca15149564265819a3f1401080273286136426e80ef1f92042ca1f4127b2b608ac7e781611f7201cc7d981e1019a3f14089994301da0c1417f8fc11f760d3c1b48127075a067c274857d1f961a342ee422b82c23ee40398fb304ca09b47de995b0c4208ac77e834f0f823f02136c265019a3f140b08fb90c3201cc7d982f31f761514cab4265819a3f140b08fb90c3201cc7d981130042009cca1826501e2658ccad863301de3f247de834f09e613bc7e08fbf1f963f1c1ed94231e9509960b08fb926f201cc7d981611f7208ac7df834f1f8203347e284eb03c2033c04580630f0a218c30c994307b620bc1e3422b819a3f1427580731f660784067808b00c61e1c412878504ca05847dc861902264c841369939002208ac7de84351f6e113403a92731df918ce0668fc500e63ecc0898021004e650c078996301de3f2427984ef1f9652cc7e3416182c21896016827482c300b498f8fc11f9a18ac3128160875b03347e280731f66022c0f08113019e15149a04161819a3f147e784eb00e63ecc0f0808b00c6033c089802f005a0e2c7de995b263a619c3bf80ed1f761e8c1b4819f0afa54e2066c6331dfa03340398fb30042009c3d48fb9069e3f040b081e91f9613f495d416180e63ecc06687a91f723efc1a78fc10c663bf41d681610c26018c067802f0032008401399431c621f044018fbd11560f6c7e483c7077e658c38e86e92e323f3431186290d963f3c0958fb501166162401c633287d1f0617b88c68f5305843188fcc8c67654c017801928e118be06d92b8875b65640b080cd00e63ecc7e686310c523ee47e7834f04fe13847e08fbd2fd63f220c5c0731f66008401399430315058601781610895062e9ea81111f824ecc1a78fb882c301cc7d980cf0226136427e84f709e23f2c7e38fc903d2023ccb181610c5e4c8a0b0c0731f6613f4ca640cd80e63ecc0678113019a136427e84f709e23f2c7e38fc903d2023ccb185412681033601792b900e60334959876d001a3bf40b08fb903163ef43d48fc92a7a656cc2f8fc327a63f320c5c02d3286062c17a83ac82c3003477e80cd25661db413f81611f7a03140c5416180e63f3423484652a7a659c7e440cd80e63ecc0b080cd03c23ed4094812b0c661ea47e4463383163ef40178e31089618ccca4416180e63ecc08981610c5f0034a9e8efc831701cc7d98063019e00bc31782f505ee0bcc7dc8fc11f76079c046818b0f02) (ReplayFast.packedGroup 6 0x1e7c1cc8ba72c1221d443888112c3e0f445e283b517994d362fb8699111221b4b048ba6a6831b6433c834b2d8e2faa961d7a525854c8636b9364a61f0ed47fe9708a61b141ca8849d584aa2754980c25d1cf54b0e9618bf293ab095444a8757255221c496e853913aa582294dc255066256bc3e18282a4c3497c930929b0ac24b0e2a58bf8a57709548c652ad8e8a0e34c62529b8ac64a6c95686e70c965454baf52ad8ac6152c94d8bf706322f3c1ab8bb9275a09ac5fd898104aa2ea294ec6ff2f594a6e54a864b153a2a44bbb8a8ea4c3497c5ee8319179a49843258bf1176e17dc370826b25362a5c5d382552c120cc443588750fd61fa41aa8179068d4a6e5db86e106ae2fac9d68bf52ea219e41a55261af4a2fca92fc55f0aa62faa923c043084261bc04f518d912a1c1443887e92319473612c919590da1f848c6d8e50c1545fe2fa86a311c219a28aec62522631b1450250bf873a1c92855d1cd22ba09ec8c6505786665f2a815c62b2dcd407637485cb0d1e1cda7fec74507e6612c39c4fcf81323f4485582a9217d3f3620792b89f97006cc494fc9860251b27e3c0d92d713f16622841d188d2a265448fc5026a04ec5594fc595fa04cc6344fc380ae51627e0c74b14a9031640e87690866031403b4fbfa4ce11e47dec4ef09393eee08b878a9f731394a984fb781d655ba7dac05900aa07727d9c7571e971aa43044f178ce65a0a77ed4fb260138c608e81b49c1304740f681b49beb04046a8c0530171329eba98ca69a73379c7014b398ce2573a174c6b705d12c361bf85908107013c0414ad98cf25774b024acb8ce60a641c782d89577141c34b4a719756581463d49a18d52491a48ec70b09ad234602c804f0329231e017801d029520be4178b8102663192417c135026e2ce22b7d29d105e15a42b78dc89157025c27c955685db0bb480e8ffd05464042431c7090e2e0fca417d29d105e37aa430c513250920be94e85631b9920b66f285b31be91f063e08b1515fe152c58448039006415c0be8f30900705ec0bc8f168f831f04bcf8afa8f831584b0a47bdaed619a23d5c6750a3d1ea62fb869711aa1822155c2ab280e0d0a3cdc119284d1e6633998d705a619dc48e478599b6153c668475b83fe176a319c673053219b2312c49528f9188606a9735021e56b426945c58e025cea245c675300510ee26f81eb0ef90f26182955c875b04749f3438b95762b641d083a915950bb61769195054e4502176c2a9054a44c2163c69309f619b2161c091072202c4c19426f891e099633894ae801b12ecabc4007800e00340868fbc801b003477e828104fe09947db82351f71099600380d9001a3bf413f9896833f15542b08d5082c31134950400989de0b1a003c0070012067c7dc4009800e00241818fcf02c2651a115c5eb04d905867e6816127823f120b0c00d1dfa058400395f73269058600483031f9e001c137800d1dfa0a047db8fbf2a424c3c7e14009800e00340048efc800f3ef47e6800702c23ee4318960282c305847e48fbd000e01bcca182c30456138426d8fcf1f8e0be404b80ee84570b0c7df8fbd000e01bcca1822b1f9e0be49e580ef02fe0f6c9e1422b9f7a0e2c1328fbb05ce05847e49963001a3bf403082ed011a1e043de8f410f0a1f443c38805046208ac17b8683051e0ea47e042ed9f7e3ef4a349972858709947dd823105ce003477e8fbf02c23f24cb18fbd000e018407684d909fa13fc7e58fcf045664c40f48fb2845702343c287d1045509960068efd04fa09920b0cfbd32863f3400384f105da3ee40b084690a46033caa8942f064a003477e827d1f6e0b0c7df967306b50bb617a863114e105867e6800709e211a471882ed02c23f3cca1806f27723eec17580cf2aa2127c1c58231064e0bdc1e48fc1096a130c7e38fc309ce0fdc244882b105a1ef43e888631e820a3c1d48682800f652c00342ed8a3e033c29182e98cea28ea003c0070c410b1e237911a800f3f1400381611f9e13ac7e6994f0716003477e99431c6209f4bf583251f6e3efc7e082c7058617c4291822708de06247e18fb30a8a0fd41a781e708764ad4ab24007b29e3f141c599431f92001c7e382e91f7602549dc93b31f7217140358fb3001a3bf4245875b05da0eb2245c1e707590ba67e2838b001a3bf47e480071f8e0ba43128fb905ce122c3ad99371f651896ca7994300da0bd44d042e9800e3f1c7e28fc905d218869b48fb885d30e2c0068efd274a2074999823105ce1d6c9e58fbf1f9e65cccb682f72735001e7e28fc909ba003477e9963329e01840039943012e4ecc7dc994b0b8a3eec19593cb1f7e0bdc7e78fc132e60ba43de929b069e64fa2e2d943257e4ee2245c4dd001a3bf4cb180611f7e0f6c7e09973069e0ba43de8f4087db619c9ae82d8879338c41f68fbe875b0f7c7e0438b9f9a652c9e58fcf07163ee430c8fc50c2619442268fcd32964f2c7e7846908ca3f0c30998631f921384cb1800d1dfa650c7e38e5b31f60fdc2ef84891056089c3b5817530bd0e2e309960285f7014498b427182160bea132cfbd1f6e0bccaba422b864e0a84cb6418b89ba113ca0d416182c2042c77e996b1f7a3f34cae80d92b8d0586cb58fbd1f9a13d4ca181611f7209fcb6d8efc82c30c0c3158a70824f100c69c40cf8a3e169c29140cd8ce6)) (q (ReplayFast.packedGroup 6 0x1cac13443818d960e04c44530f871a0ed4b8e930e8c8b61244ea463f8d8e1b0c36486452eda18faca9c6670cda0bfcc445951866e0ccc60b5761aec20f32a84c6ab068a1ab43599508ae8f5d1c34c5391a7220d52ca7c561174d65360268080b20b0954c82594ba94e4cbc2d393fab1270664a705635812658d2b90d721312631e2ca4c5a10a6d651e38387110be56476c8e902701fa4052c8ec0f501ee46caadac467261518be20184670c5d002ec8e800b2b693fc6044808f1fe1650e2c784f9082165062758438b27f0e3c1c146d18daa1b42995c4db0946142c9b780a0a37715148dd47c187ea4caa2b7c56f0f81471e2a28541238d484e2a08545242564e62a294b6a657019c275932aa1af64e42ea50c3a1a2435c86150cf8a7e433ac9dc5353275435e34a90d6b27714cc01948618cea2182c9cc5dd0e861ce2c9bc1f1044964d68d78545218548ae26e84e109b648aac99c54523dd54ce01f81bd2a65613ea4480ed309d64c60f985f2ae775cec94d592f8e8657b49e985f2b22b1c04b2e5913899252eac88c63309f609a2c7dc05504c163e637f87031a75639611882e7051963763398607052e19a2c62c38f05324edac4bc13b02b152deac794b7293520ee04a883aa763022c9d84b638a8235825aac0d701d6148a57ccb5515f22d8a306c5f704aa1832c49cc850b7231c2c48c5b10b5e3652c47c3b531030e341c1550b8dfe542abc6c2532f19534e028842ca4134824a69917ab0f331dc2a78c6cb0e3181424d866eb0bf1264c2f586fb22a001ac34c0e10932166c2ce92970d8a19bac2fc5a10b8e166ac2cc73930961ceac29c3c123b1614619291b2b09f044429155ad8d560d12805c08d0112402a9ddd5ad277643729b0d361050d436629f854121b14c4e2699313099960ce12a96f3ade65682c11c397071e2d8438192bb167d5d9e12a9056a9db17dcc4d44a98b5a53b42545725892a0992b91d7232e4a5d9c6335723954e5c8c55852f58e021c0c614425f87364bd412f4b3198762cc40cc8c1eae4b15b4b92580383f206da973d2e729ed2a162b1855f15095b5e18c96d6afd71b5c18e57cb8a0e1a7aa31c09928c55ede24197ad8d0a52babcfc5ad28295e7627d849ca6cf0e6c9b3576b81220b4258fc30507890f0e38c870d09e20f0a546ca8d163e2e240998c6caebf0a24c6b5755a7d631a25b6c015004201a45b641bf833204ec0df573b8d1252bab9ac1992f3a4d52a6dd4db06dd58f6375835a968730245a1813b19252d4e5a9813b19ad504e02e941296ab2be45aa4b6d82a6065257cd63d16da0ea45a2482f905e2be409d8aaeadb7042cca852dfa5be4d52b63d6c731ba04d40998c6aad8f2bfc545813b15695b0e1d0839d18115ae6c118c30ad63307c4518c0aad471c0cb47c39b25e5590e1ce86ff115a14c499f86a7304d58fe1cd836eac7b0e741cd8b52a3bf47648d5869523bd561e09d9586837f61440df4f0382763c0ab19d6330f61585e33286caac2b56fc9d955e5824a07eaaf0c6852a711c961d48724abbb0ea444c46d18dae1b4467055d3af6a1b8c6794dfd9bce37f29a0c5ff26814f4e08793d2ab9f1b6cb6355c7871e614aadfc5a12d4556be1ca9642ab5b138cadf48238942208a174c5a705d1563e26e995ea8e70444a3953b581224ed28b6c5ff22d955d60799878aadf061cc34551789de545a947c179251d4a0e29f9282aad71c74af2401f8056007aab3c7472c7940763a1901c9beb074c6fa4e09838e38220fac08930e106e60fa81b8aacb0414c7c555d8776613aaabc39130654b86373963e95df018c970401f802e007a2b8c57115dd55462d296b0aa7f36346ce85b31b2d3c6e78d97c688874a8422184d2906b199c33684ff106954f612e8261046e629284cc101297541ae8359099213d3e560808f94a5f7016497d4d6183c2623a0c8c1911ac148661529890a23713bc88d4fa783ee54aa1ebc3d707c21c6a7cccf9908b211542288f9c9f333e6422f845b1f4d3e6690c84611f3154c623a8473282d54be1808276861f0c3c33e8698a9f70c24281869ea96716cca0a547186325bf2a34c6792b2d27563a289d492f71b844bd54598cea0e04b479718a87f16ccc88542f8902509423f46f78c961bdaa13d27909e6035c2ed54238cf20d2ca0c54218b4e502aa0dc1992f6d4f9ea9f86eca7bf19d4a7853d58bee5dfa9e9c4f507914f26325928ca7831724b5b53b3b132147c2f941bf827606fa9cdcc4f18664a746065379884a10ac02b929492bb182c4ae8bc4a6d313d4291534d8326021239fc5d1269a166c2cb81f70d821cfa9a6c7150e1665ba9a2d34501de1744c4e53458b9e1a2cb354ad986262b629a0c685295e19bc3398eb0a587373c2b48b0aa53719b43338ae985fe1a4a3d4c6790f5115c657485590ae12ba6574855d0ad23602574cae70a9e2ba26e4d6172eaa361457d855b1b913f4604693449f9f3f3c7e88fd4a4c30434113525f8682103a7fec6792c6e578430e4bf18dce1bd25e6c3b50d0a1e7a5e2c333068d2a76b6189f0952b0954b619608952317dc4e249d59ffa1cea1e8d25f24c24b0c1e8854b0ac627543a48a910df22ea45dc86e7253609ac5fb49d58a960c944ea8ba895230d5c5488a95151e192c94d826b15390f46961926124be2f743258bf10bee4d045fa934d0cee) (q (ReplayFast.packedGroup 6 0x1c0407383b5179a1e7c6cc96e7197209ac3288ea2935b23e407385cf131e586c4c9c3571b91263e00183b527864c3c95686c32ab20a6cc4749678b4619c452a48ff8dd23df247cc0e711f20ed4b40961a91f7365c6c685551b3523e607383b52d021c0447388ed9b8e366a473d7090d8216844e348e58d0a294246dd5151599235e2d2842e81cf1c0c0738d051a16152c68340e78e06235c0738d0e91af1c0c68287030d03153c68340e780061c043818d090b4234442e489bd0dca64bc9e040e58ca23d5a071c701249d01be1bf81b680db000c33998c5053218cc33586c7168201ca035c10d2c5501a62ff86e70d9a62d439a94af3286008e95098c0804360440b640158bfe19cc3378eb12d15000e340912100d2008c036806b01ca0d5c00188d711da2394bd8916b002a1514ad84015a24201bc03682552249000e07380e50006008c03483570d02008400a81512b66236c2a880e30c9627ea46dc68100d227f4bd895a481cf008c03480e506ae1a043a48021002a1bd4373815101c61544ad295b281cb277c03480230e921be437380e5275a039c3498681131e01b447f88f922d62742340c02300d21d2446d86810df1236e034802306ae27023f1c5ad0cee59aa31dc27b1c350576135948480d318ec51680692c5a057231dc0691e6917a673b827f1cf11306339866888531c049b2434da0e6130478a43178b0a0c36893916705023d9a034c069043a008a0b4c299327e0356363863280d30d7c034898f02d101a64c788fb004600540358069100600844c780d482d3264c476854f11cd038e514802300420054ad980d5842e052a011c34d01ca44849b88023135a09fc1408f4880470394890937100da01ac03480231e5e017e8e28f2a8047039401180e3224227649b880d50442074c0e381bb11b60d34214806f00da01a402f81691ebe3d9479f8f011e920c5c186808b03c24fc43b8877d09ba278c2f5912882d3039401180e3224227649b880d50442074c0e389670fc617a40378069140e09ec7bb8f430a8a05a413583610c96290a0b4c11903c201a40378f77000605a431d87950f3a161499988252ad23e043318eff31ca3dba503c0e522424dc4214806906323d324ecc34d01ca01ac03495b3140e4dc44ec827b2b6d281e0be817b04fa413a4fbc17d02f641524ecc06b00d2568a4d6c34d02f601b403590ad132f09f485948f19dfe05ec7e748db804627023f1c06d00d2039406a89ac869b265c01188f107320d3446d89d929f10d361a697490fc5276601185e911ca265c478839911da10a4379864b257e23e418c85f713b223fc39c86770d322224436960911ad23c601189c1004623944cb88ed085201bc036806b2f6223c495f831922d6603a46dc0230bd223944cb97b111f21b9437888da91e3008c476842900de01ac95f831911e2471c86448f1804610a447289972f6223e49f588ff06321724b8888f08fc71f8c0ae49f389ba10ca4f3c57d0939278e037806d00d23dac2748f6491b7039407183c70c26039c3498023085223fc46d86790742485a011c02312cf000c4b349ada2420cac7b64023a242008a4ced21321b525c619897ea92d70cc44b0402393ce267401180e501aa01b44b58a2d12e20cac514911c92e3192ca2e4923872e248a4acc7050d52183a011c99d0045248e05a867505b5008e01189230422278a011c9e712b210a407280d500da01a4523832b12e2008c7ab8f6d28ba29341248a430cf24bba011c97100da0054011864b2b4a098488e492393ce25640ba842901c6035449182250bbe0c6400a802102a6039406a832b000601b44d6826b20e526b64d6806d00d601a413590b31ebe045401c8579109221343c9876d02c626ce0618076935b01bc036806b04d642cc2a29164933b0c64214492392b2248c4cb497f8e865d92491c42901c6035411297b1124625fc18c964a92b325644cbc35b0bd125664cb97b1135a25644ce842901ca035419595c313b226cc12a85f713df5e5c30549d981ce0394037806b0e3a19e434989d893cf58f42f44997932e26744f1c54b02b917a64ef89e311ce278c2f4898f1445278e4ef85e90ac205744c7854f11d9263e035898e8bd317a44ef806b148e23ec5b682112fe5277e0ba806b00d2008400a81511005264e2b4855d1431263e1088b6c92c7258c8a345e99326039407193ad078e17a421480d50656263c50349938bd2264a477c6e70df117a69d680e501aa0cac21480e300da01ac1e388ef0bd2192c07280e70d26035419589df135a19e4ae191b893bf10a407280e3078e0354195898f8742263a477c9b3063223ba4ecd0cb0a8a472a4c7c319235517a637e92d50bd1258e30c914e885310a44ef89f28853278c21489f713b2657c1a697b113de039406a832b1eb617244f387010a5a258c2fb960910d65b144c74f5b80da01a400a802304c2570489f8f5b04fe44aacafd95f13de17dc2d689df13e610a44fb96b70cee258cb04886b10ee5dfc4c7595f93b2277c4f984292f1e27dacaec5ff32b71a14b30595996721b14a744429b2b21c744ec80e701ca01bc03589e313be27ccbd8995b13de1a4c29f85410851277e4f1854f13bd656e4f189d92f6227bc36d9422b2b31c742f459578d9264eccaac29d07115d3602d974caedb19cc14c94fd070e1af436381ff0e36) (ReplayFast.packedGroup 6 0xe5c19789251aee340c622989316dd249601189fd124a2824295841d145a008ca0d8d0c945b008cb2e492580462dcc5b88b79115a14a449240e781ce0dd66be8d730a9e35d2073c15f01ce0dd4514c6e90d0a5c34bd6437580460dd4511cd891b0e1cce369936486eb10741ba4683ada61a0a1bac0232cba4aa45f18259189d039e14480e71446039c33997ad004627f4144837481cf19ccbd6864d0046039c6bb8d7d1a0635cc5b78d7b0a560e5c36985f70e6639d49d08eda8e67502c2b08d7881cf19ccbd6802313fa19ccbd680e70c9a109439940e7b0460e5c07347338ce65eb401187330fbb36246c386d300464d92399c673083a3b84355871b0e52199c2fa92a71389057e144839902be1ccc36686e5310619ccbd687dd144735dc681989318891f7651187dd1b05288e3ee8a099a0a624c62347dd883a008c456965d267e3434a248c4e8e67057c17e83990512008c3ee8a23053e090c5148733141128a6b76870f2f591cce17e829f0c0e090c21280230c9a28a4333870f31121b3c39986ab083a32d46828d871b020cdc2fb969694531cd4b858e751de215fc77b4a2387321f7401186732f5a0dd4504cd831b3227fe20e965c86eb0dd44ff98931a0927fe011852b02765b3a3eec0231aee340c0cc8a6482bf0bf40af870f0ce6622437486e524d61ccc01187dd17b63114b778cb28fbb008c3ee89fd9b063664b87965c8fbb109401183750d5610745ee96ef19691aae91392210afe444a1bac8fb18a1057e17e842502be0a7c85882430e6a1a14b8586cd06e9057e1cc828900460a5c0af86cd0e821c6c9768b57166650cca24415f884a057c35c86670e6a1a141bac64d1de239d477b8ee10afe5c3c6c1415f852e0e64144815f0e86008cafd88ad267e51246828d0b0ac2343a0afc71b25da608c073cb710a9e2dca052c38f2ed9008e37f802306ea1bfc01187011b3a36542d08d8b01ce1ab4052867113fa1b343a38fc127be41346a38be516f6314c18a813b04b20d1c3f286ab0fb2105415a80991335029601186ff0e0236743ee8d951b1602940738d7f084a107470589fd0e8e057c1c881a9140e5e9c1c3865d0d925f220afc0230dfe35fc07395c716f6057c5f249fd80461bfc2a78da693c7607c9c347dd80061bfc38080231b3a168450480e70fba125433894e90b361b1429981af28fa0a6c28b937925ad1f7601186ff1b161c046ce80e70d5235fc20e89fd0e8e278c4e0838d071e2dec6a38be518a60c5404d82590fb927f601186ff1afe1a843548da7248a27124b3c96706fe28124b3c671092a189433585ff2899029605286ff00460dd66d196bf1b150d4ea7498b30d8a27ea052c6ff0e02008c6ce83750b8e02943a386cd01ce362cbeb83531afe0874212841d03fe49241e397c51dca0bdc28f8ebf0d2a3b7a1a9c35312ce49221bac6ff0e02008c6ce85a1014a1d1c07389e306ee0dd4c2f915d2765278e01186ff1b16039c3808d9d0e8e27045bd85a10d9a59cc32986731afe10945f2841d02bf026c4748e3c814b1bfc0118d8b0dfe008c6d3854f1b2901a628085da8047000c0af89d113c61b943a086f501ce201436686ad0d5228642e785d11b92194434290c111921e7c1a980ef13fa008c4ff80690a965eec5ee40698d5a1aa4bdd8bde8047000c342879f0d9a1d041a980690e2e1c5486085ff0dca06a4bc980a532ae008cbe44a198e821b9437a98b50ca127fe4ff8d84940f0e449524a0391125d124ffcb7719765e64c8086ab139927f628d8425189a3f14b978ede93f7168c24a8625310e166a4f1c15f13a2586a4efd7ab1b112766001993b2b8a00ca4e8c5a10e8617244d686c129d258524e3c5a10b921b1435f85970cbe1fba4e0ce732aa2197473649bd800650224d6c0030b922364c9787ee91f731242a78c4691f31a14464480d864a3ae23f7c5c92a09194e2d1941086a7168c24a86710cd60dd438d415f86a61c043298d410d5a1a8447d86cd0e825adc3cf8399197220340af8efb11f20f346cc945310163bb43f7861906a1057e38086531a820d4c47d86cd0e825adc0af880d8e02039c184831517c219cc14c826929e263143358605097a596a0afc8fb0e02057c6cb86531a820d4c3cf8399079a20343af869f2fc226b42ff8650935b23ec0af83532d6e039c338879f077a199cb9585d491f71c046cd86a10dda229c40887010ca656a46a048f986a61c043298d4101ce23245f08315064a3b2a0afc70102be1b946cd88fb0cee23e247dc70101ce057c35f826917c2194c6a086e51b361a8418a86ed278a229a0afc74301ce20140af85cb28f520161dd868d0e71057e0af83538e021a146cc86770e02194c6a08cb905df1aa418c97472efd057e001870111f6366c50196b70f3e173407780f10e0232e41cc8d8d0ca6350418c87010ca6350450089ff0d5a1a8437f83cd101620343f7875f06a60d4434c869f02be0bbc2708787100a09ac34148fb8e86000c38086531a82280c07386a10dda229c40888f90cee1cdc39c81ff073203bc1e68309062a2f843398299318a09a433580ad0c0a596a47cc6a10e02194c6a0831927cd194e00180e70e8a0ed49e188f911f617342e586530e721a3410f80ee8ca723e447d85c9137a1c0407386c30dd2623c65c8d9904f2194c1358ea291f71c044d688fb137b)))) (q (q (ReplayFast.packedGroup 6 0x5812427c84f0b0d32f610d80ee99730c24a624bcb97961cda65bc5f50c1132ce06c92748443036c0758220994306845754c8f8d2a3e3a625c74507be2dea622c5f7152930866108c45094612848104c45a3c6129c8124c21a04e47dc25291e497cb29149bd4be3a9f6505a5efd6b304922f7a5f0c6e517965ada4d3c495134d2f7eb6e892286d70e5c1b54911a7de0b4a2b8d81b2e29139e1a08fcc802b005427383b5122215c2473c5cf0e7915c6b0d84e7043a15c241dc5c911cd000e001883a97bb000cb1a4645800619125edc00332752f2e001992e9787000c97d4b7b800661625bcc00330d120d6001883496ef000c9e94b7580063e9a5b9c0032689275600189d496e3000ca2c48ab800622aa300c0030c010b0e00182c296df000c9934b6d8006547a039c00300e50f2600183c896cb000cc864b5780065e6a5a3c00321112cf6001989c9667000c67f4aef80065cca575c00330b92b6e0019848959b000cc264a858006612a532c0032aad2956001966c949b000cc0a4a478006519228bc0030a2d290e0019676945b000cb8c4a2980065c7a4e7c003139d288e00193b89433000caac49fd800654aa4efc0032a89276e001955e93a3000ca5f49c1800653ba4d6c00329691a0e00192968bf7000c9f440ef800603ba2fcc003247d00ce001803289cf27f43ee84e70b0358a46a144e780061f744ed86830dca1d0400a8c33135a2d9409d927d1eae32843288255152a273480e86af0bf217ec3f287df100a23e4c5a868513a221c43ec92e51796097419285ad0b9a1e7c6a0890106265cb4832858301de4d1c2c0841f215a450c17580f109ce2bba4d6d7d904222b6a3eec02328e11cce2e489c08ba326f4134441184b2625a0afc5c929d103969508648802b057c00a8411092a19c4bd680e4882317440af84110dca54546e4441182be1d0420880148d0352642cd45d1802a008c39985c910d222243ee815f002a1ccc7ab86510d02008c3ab886f0ba2173c4e285f50d0a1e7c1df8fc905fa61c497047dd9ae634f41ba8d848e6728640af437586325f2a0afc733002a057c1ba87dd135a1724b0d49ad997a0cdc3a28d890046364c29486e3136223946d249258cea4b0248bc003016a505cbf2932503b91f766a28023115a4cfc65e850fac7e48d40cb828922b90dd6b0d8003002a057c2d185c911b20dd410f87dd0a1e627436094e88fbb17243a185f286eb0dd4399854f1a7e4d9c65b44118b4217243ee415f82be10423eec9ad27661b04adf415fac36057c00a85a10046277cb2e8da50dd226b23acc6752d050ab612a85f706625b14b2841bf8bfe610a00ac01500461aac37287dd037e360c68282ad15ce544c6c08d850a5a16bca0d88db16e10ab66238d8300460ab448b8bdc855b1d04366802324a62dc40998efc837f1f7435581bf0dca54520dfc759002a1aac3ee82ad037e312c5f08aeb066604dc12c83470fca21c43ec89f11b325824b9685f505120f5633898cc837f1aac9d680150d561f743ac82ad11b606fc2d3965907aa24463cf868501c9236e1ca85ab2cb10ab63728bc3184219c446d813704b22a541a48a9d0bea1f9468683130fb21a14156887f851219a23acc7dd0d561d0436680150046494c51189250e821b34929867507265084372852b0eb20d5c514800300462ccc4888b7716e627542d78399115a1d5c0718b47267e21fc24194490bea0a24a3e47598e821b349298675072650840dfca2d0a56008c3ac81bf181928b65428b769453008c3ac941b197616bc65b4a238d9a1d04929802316ae3084c8c8331191d1f763ee89fd8826311a3eec6ab002a1ccc3ee89fd00462f2c6198a0984b246324fec0230e0a1fa44fe95a1174527f60119784934f19c4bd647dd8d9a1d0401192530fba2496625958716e91d660cc88ad28364cfc3ac47dd8e821f740cc852b004622b4a0d933f0b5a5a041cc89a725e630ca3eec6cd24a6008c95d8b328eb35d3c1b7473380464aec61046ab88221a0e0af8c510827008c95d415f80464c840af44119b120dd6c5d8c4686d719d405a82d882bf153c65b40e78006084c3224015802a057c07286e50d9a62d42ff859103f2548c365401581ce1aec36086c50d92057c3a0837506d662d434297ad2682005420784fd25c10dae072815f82be19548ac916d24ce4d020afc02302be0dac3ee43758d821044ca1947a86d71074011965d1b4a153c6c840e781ce1c541b583750bfe5eb493384128d03008c254d2bb18890dd6072836b81ce1c44385871506d61ba42ff86852f5a1ce493398c086d7008c0af80e70fba19342128023083a444c1ba841d0d020664516836a86eb59746cc436b96f216a428d8d9f0a0e4892073c0e706d61b94b95837488271b3437286852d1662f43cf4375893a104c3668b3c86d70dd4073926706d619548ac436b81ce008c4fe8023144614ac2418023083a220c5168d9f0e8622cc07188390951039e073836b088a0392242c68b2d6d0dae07384450046057c222842500460dac4fe44458bfe1a14337436b80461934511871d004614ac20e91a50d56444c91084850d020da41b5920f0e6a19bc91485f50c0a0bac3ac8445243a185c341987a8d031a04687415f9afa1ccc6bd40e78512057c51480e70d9a1d04372879f2d0255dc346865b0cc216b414f871b0d96) (q (ReplayFast.packedGroup 6 0x24406980df321d368e6d18014a2a33674a4447bb8f766392891c051250d42be89190af069e45427b2c4b92bd63d92072c5ff01c94bbe18c92eea64f123c0775325b0c664943355315853603ba987cd331a42152c69452fb8d1a1a2c077432d80aa0cb21dbc745076e615a977c31317ad4bb613d8350a5b71ba433986850b125eb25c5c7450dd219cc34297ad11ca1ce427c83b90ba916262c492c097032e2c5bf852d17014b565f98bf90a963002961c6850bfe110427c93412cc137ee21f8dfaa57f0c6444952a7a54e3352394c4950b4628142cd86c50e522ce2955c6c50ccd4a9e9538cde971714ac2948b8a8dbf4aac66f86df19dd4aae37086e31bdd4a9e2a58cea9a2b1bb49b2889f0e021aa4381886d1a3a271468a5297972a2e1c2a58b908b131624b35527d9bb610746e0523f8e861a14c6b88e512fe0a4c91f527581b2148a935d7910ead493ebe6942ea197432c00a52498e021c0c67d52459bde377c2a58dfea47f17341df522f8cd219ac302849ca4534f64c39873a9a7f44a404a89bd1a7e00ca7e7c6a32d213576280929a93f73f3c26649c79aba153c2b08d2482bf17244e3815f13f63e9a913c67128413cb6b9b86a12a8134ae69598211e59489620e966713890ca60888328a4430e0c1e3921d870607dc1c4521993821d327ebcd23194e153c7eb521781da09ca32bc6070cad33d66c386808653607c1944c9199220ea41d08cf4992332441ce8ca29b1f524c6c75213ad1a135232bc9bd0cae025489451a595822afc2a58ac29a6b03b4b434d2b9a6a35ac1cd8cec99f3036406d86928caf26f4330865701be4692653cd2b194e0ea4ba98cf89bcf1bfc9c2482d905a379a6ebc6ff0e02375a907d20f244a115490e4ce78dfe1c04673520f88b6114491751f7881610f494d4d239a465ff41ce83a11925477620c841b1b61472e28986712509471e3158668a38b112c23c4a4b8e021c0c6964a1d943a292a8d2c60522524aac349518d892651f28b6c6050cdd45aeb9385989bfb3ef493384769bf711042ff9538905b20b46fd85af1be1379e4168e009a73379c69c8dfd0b5e37ca8b3c419083636b2865c64d2195427686891d9069e45da84dc09b0569396e72d909d21353ec6787827b1e213e867d0845f08b63ec27d0cfa108c248928b2d153230209f47cb445788ae3d82477c74911dd45760bd90b4a2b33d942288f62a2ab48048f484a720513da68aa8f6908be46128aac46108b63d8a22bd17308ae45da8a1c2c70cd144fe17f829ea25744a493482c70c0a4aaa894c6690cd6025c4de42a7a23e40041539160a24f449c7b484551ec9449e22c8461230d44968ed90d3069e45e2890c0d901d2088a6d1d2b91f313446688953f3122368a88ec039006e001a850d0a12bdd444e22f845929560a048aa50db82160212865cf8d2402115c8f950c98cea486a85ec15b19d542ce0878520a16316cc7af5089802a314a368c6d10dd941ce1d49636a0cb1bb47d9c89f114221b47d9504d849255f2357c6af0a75408604a809105b1342e1988d0a9fe30e6c97b48fb91f615942ac8c629b5336a46d64ef19de2318c2aa8c669f9f618c23c4fcd8b2607e498a4fc585120db27e1c2552d652f3e1898bce9f83248c035836a9f7709ac61f4fa78d8257b27c0c27f23552936a0b8a4d09153df612a825317412f8e5f189229b37366c6424f6fb1862eda6c5c0151b153d0e33b85c92dfd06ae0798f42804f009c0d54f6b81ee54ca7b3c6d52ba53d7e36c94229eb703cc90c49a18d422682037c1f700dd2dc60458ff08c4302ac310437986f22dc25b2c09116c93d26074955c9e87010c85e485d83ca217279fc17d1f75170e27485c28f1705f43c5490d8e062432577d71d15dd2e365c685612d5115a679f854f0ad22b4279fcacf0aba346a79ac3a123b9277e1de83bb13bd3c063689364984f0ea46134eff8e121c34169432d858a0cb277ec52d0b72506a3c2c7850ac215546664efb982e15846084ef18ac25a8264dc1f70e5528a60d78a290b361b24c144a29835e16720d5c38f005e00645778a29052206ac0774ae595ca326a31fc6bd0c7d3a8e3698ea29ddb04dc564482d905a16c4b264b3196625ac2772cd4f073634626a2c38d1a893b7e0cb81c09db70cc409d8ebf883a56b2751c6d50dae33726c9cd9305a539d608082d69ce70e8497941ad97b606b4a5e46018c02190271ec6d50da631ca705d92528aa1cda6e3c0b528ed369e2d4874b25b5367e17a94969b3b036407685208eab15843aa4d9b98560e7461e4d99b0c65a623dec2790f79365e06c80b89abb346c2aa8d1e833f067c6ae854f1aa52e365c68b829b2b618c2674b1f83ee2c7a6c9d6ab05ad364606d80eb0449363e6c393129b1b168438d4d89a16219aa6c3c0d72e7d35fe2cb87110d9535f62ed81f90b3935ee16998fb05ad35e62668fc309a535de6bb8aab0aba318a6bbc54f0ad22ab26bad2c30a9e15745804d4784360f22522d353148a4dda5e5c74317951a46348868f01dd22ee37f88ba8cff0e3c33f4d45948e2bba48bc5ab122d350e14c83869a83066429694da9a7f126c3334d11aa7e16c42dc8d8e9a1f22fc3fb88a29a1b16c42984d0983323422685c13b06393426456933f1145341e2ff95289a0b1a1c34480ee81cb0394a574d0385ae4a8cc7d4cffa462) (ReplayFast.packedGroup 6 0x4ab459088f906a62d3c5a686d30851143e35381d706e6143c9568671063a04ec5a18ccf0e0606649b294e10da25cc2353c1d7255a19c424a97ad1d461bb444f83732b122d0c18e450f863a1a8c29c8b4886e7251c0eb92ad18160dcc604850f173a23e41a98e3d08523052287c31510160f4a1b9cb2f0ce21c0c2878c1526ca22b40cc86a71c7a4cfc1b986d18512633a287c15f1df5075e4a392ad03ae143c36898c3178224c41248b3116592f0628786ff26412cc61c78299298a2b2c8c68091016628b45778d3511e51b4636b86ed114258c462186d117660d4cc5c8c7e8da31bb4452875f113e21b433897451a1648dc33b85a3092a140c59c8c8d0999143e0eb92ad0a1e630cb188bc106a6339c780450fac1a307437686ff26c5075e0eb952b03ae143c44f86d08a1f1b443f0850f114e20445988cb71ff6615466b4cb7993e1bfc4344c8d882a32da598c50f128e2be41e7450f928e32c46468b4525fe04ec65241d7928e4ab4b0686ed113e227445087f724764cec59881d71a5e1d5a0ebc4950a1e30c43f993f103ad2cc66218c1f2d622cc497e819722614ceeb0686ed113e56246044fb3816610aa598cb3118853de63808bec9c1b0a745774d0b8dda227cc6188690e0231fa4a3d8bb128d2dce20a8fb296bb1c045ae494791ba0e4c68587452a3e342c4a392ad0d4610545b992f51c1a4d925b9c745072619d424a86531336565435b86b9015a19b41498b729a17251cb188c6d0ac232124a3d2ad0cea169c4a38a3b0d7a1ae499d92ad2c6254e40af92f528152fd63a5838d0b4e504435b86bd1ef2576cb84821f29492cb65e08bf51a162cb2a9cd60d0ec230c2a58c29101dd4fc633b8264a79719dc4644353892a18cc0b486c506a54cee14c8547322253ac52352fda6b6227c3fb88f706da19dc1449528a5b70a64464868924414ab64c782491341419696d8b8a9ff7229c475c8112da914ee20e853a9017202440588eb10d13cb605094b11ff534562a392fd29892e9633c93d4931f3cb44c7832726761b5c376889f114e1f844088fc31a2a2e9456594c502060c249e5906507992e969568ba4a67762ec60752d38afa499a796c98f064e328c36b8c3526763f0a4c7c6a3083a58c4c5d83270dd60d6c60886d726421bb43808ed718da193c4c78f2d247f23e491f5065873219fa4c7c3270dae1bb44538811186e4fc41e98309298a4dec4c74f4384f64b4a351d0650d461a84ac84f2d914a1d7c61b8c6d174e31943a18f2d1e865d12a99c6ff0ead52ae198894b06aa04bcc6d5497a94e52ec23c43e5a83214fc1f2548586621bfc975431dabae1a84356831c9aef5f54c618d76835b00640d64917872e245a1eac5ff07a94636302918ca8bb1bfc9794e738dfe39ca073c39301cd256643a8958a87f1b6ca1f5307ae2e2952310c5ab0c4106b606e81ac93b31c0cb2e4967a8ba27621a9c96706a52de606d8b78905f06ec4174b658bfe57821bcc09306f123ce0818b64864f52ac1939307076a23cca4283210772149c97d48f3a60e52aca4288f3064e25bc10983b925f55216a559307076a553498394ab11e60c9c1ca896f0e8a19ccad782db15b6521427c86670d720762a42c6730e8a59ac35b81d8a60f0c9c37594ab11e61d14a42832129de4c1c293820325f54c1e3398745290a0c7c19087390e7a1afc4558666864f52ac47995330dd61a1434683272b3a4c1a193c6eb0d1a1d14a428213064d4c1ea97864f292e4c1cc4f54978c9e525aa99d4ab11e6085ca9983b531765ca4376889f2b12271aa99c6eb295623cc3a294850e721cf4374864f2c06083c1af9873229a634cc4a48f3b17623caa95c255126123cea9588f32e521bb49f8c89f27e2158462d841d1f65383636b8efa91e762ec4794d15ab12308a479c6eb295623cca9588dd07261d1433986850c9e5ca468a48f3a9562374a9586eb11e60e4c3a2867331ba4c7c70686e9295e17fccad87ef24cd3836b9486eb0c9e34569b28d151c1a3632479c52711e554ae46e83932a5652aa479c3930e8a1cf42e585cd15d623caa95c7452a3f0ed4a82c2992b8e586246ec8dd29f762ec956898fb29e2eb246ed8bb131e2374956c253134123765ce88dd173d23ce47983f2931f1baca5592ad076a25fc7518309131e19dc9f352ad91e64ab24bfc68512fd263e1da87450e7a172c479898ea95762eca5554ef8ce6531456595af012202bc6508a4732221b1c4de81a529f9536e3199911093952fe37f92baa96b1b5c66b54abac6261e2650c29902d249dc33f84fb19413f3e32a8ed4934326847e793649e7704ec79d549986265f2a6c5c41d0832362a15ac3130569525ea9796caa90b0e54ace83f2a8f709043345477aa5e3db2a32c3411fc5517604980970b354cae07b932a946f2884bb78677146d5166ca18666a86712e47b28f5483af30c461681d7183d506e1358de09a171b5c685540bae524d92a04c13b2bad4fc6ac48c2498df31942a78c6ea7df042416d4b5d8e062d729f4c4951672168c319929b0a0203ac34053d98e320b6a9e9c1f901dd4f168a2916f04f646aa9e0c19503de05ca475c6a111d54c4e24a8b39253633e427a93129a7f341469f53b98e9636329d9d83522893c6e0f48f1aa743290c26b5385a81a5b6c267537981a6037c195896ea68f4d4423f5345812a))) (q (ReplayFast.packedGroup 6 0x379c29f8faaab8b008c95d8c32aae718acab955c3aca6314aae0c5932cb556deab38513249d56ce2a8854b156156c661e8315175956be2be85d2ab5b2c9c2cb55ab84aa641aa6fd4df29ad536e0ff89fca8cf1d1c37c5391866209ac9c896b49d273a4c85f5297862609acc6896b49893008c95d8c48a4e31cfca6d4a03a39a280a8e4c2552e5a1f5c96e886f2e0a1ac4b0440e58ce6635cc3380e49eb30c64b6f4f55af8a519a79bcf5908c211547aa4f1d88aa3c740bc8f36a317041c938511da23a01da5c6cb8d252d3f667ec834f20013eae8e4918b1f55569608096aa8c6b0c0c13b86350c5618faacfc067011e138c3c0559d8eea207c0c586130c9d2476384891cab2b0b6416d958785e64942abbc473308951e60b8816f01ae51e2ab4c70d0e120c949b98a2305b13f268158fc89a73237469c548d9bf209ac67250a19f42523485053e9871e1d141da8b2d2a094c4e66a854b19bd2ca62d1867127d24c4a06ac0d529f9291618c8a449453231485f47338e861cca055c3910b4a19c424a8b29316628a435d86c524ca02aa510c41914422354308555f84a22432aaec41d2d3d139e27392b88c3f17dc30f5559a3765ecca3752a38c5255528ddc4db09424b2289cc37d2a4542a6409946e934b02344d24f658f26206c2a484e930763ea2549d74b2545265e1898319152512e64cb84b92b5609ec7b285451e5512e625c828104fe42a286cc1f103e65a02797d7f519f2590434944d182fa13440bd9050881f103c7054997a272151485689971e5d43168dd90c4933b43644ce555785260b627cbd153237e0a047cb4bcf86322f3a7e4c79f1f925adaaa8d113227211447ba53a981da4ea2aa6c0152fad3cceacf817d02f23cca92bd25703b93c8e7918f3d82f205f479e5545b0ce580c168553fafa243927f1cfe309394fbea0693ef010954e617b879eaa3f11547bd51399eca44e2a7dd52f2dce1e7aa52c26b02b64142a4bc449088e036ccb2546980c2019c7c3545389da13ac8f84737a8a6555439b540b8e1a1c2c0ee81ed30c9502627a8692a7e349a484553678b4a45aa99dd8e3153d1e0e2808782a64f45cc2749178a62b2a3433c8a88a5eb019497a52ffa9ba4dfc16b52fd842e15ba97ac23105ce3f4296bc2d900d60b6a73ace751b254ab627f9496a52b39c426752618b461d6292bc1ed24c149260a382249ffb1b647fe52438d9a1d04929458f8b1e175291bd57f2eb51ef611a87bca38f17fc75891c6a257607c895521d8ce6126c5938966a427193c8a051f7890619b28e2c309318d44c66ef813b172d425612a97b8975f09545d7509184aa094c5d55039a426146a803c25304aa2a3a2b8d3310ae13feeb5389f09ef31b6c2dc8de69edf1bfca344443a542110c26a4f018abe008a77dcc832c1631aa751cdc5083a378a6c5cd8b2f1538f6a748b390c4a28146c381f9000536a637f8e0c8eab1d546d44e0d84b205626bbcd050c8135768e581c581320712697c671092a4b5c286929b0d8a2814a7481f92925145606d85152389347668295289a1744a433684fb079133de14b896699cf025404882d6996f0a54c554ca1a4ae133a646c0b3084621825efd5f92bcd2eee00b802b085661021f2c879117e0f925a6c0952ed526de46e867103ae1bac4db8bbb072e2d342898655323e17c25a6cfc126f219c4a0b848b1782123c24995f9137a19c4b6882051382607c5a64bc18b5602c484a4bbb9aee26dc10881d696e716ac0589090815719c494a866728fa02ac0014b5f834a0e22593cd5d0ccd1ca6249803280d31ca403449df834a44a24dbc1d729f623744ef89b70dd9277e36b8784936f229c408889f0fc2067c7788bdf0f0901a61c88b290d8a01a2394c6710b560e4439496af16511ca60d4872892cf1694ae68966928f17fc593443f887e47da46ec1d713be1bac4a389b711b92d7627e84ff0e791a3e2e7868f14a12d6e3278ed4936f0e542d5820f136e080cb8d8b4d063e2bac521848f09152d3633a80b50b5625d449182970526098421193a0965b3284c624b279a0a2c9a594c4952f912c9e33895290cce0a6c99340698b56125459c98b3145201a24efc3270492251c4b8d5bb1de1251e10b81d68e7f00c4b2346d3afb6291a368d2fb0cfd1a9e7068a648ac3606c0b6833f1479143e12e832686e7401c30c9038863b096492141d7a55a075c18e83730d4e143c36b86ed12620924056856112e204ecc618f792641143e36b86ed318624c444f88a5049221b43af80ad0a1e10a4593450f8ce2125428797ad082a575459446a78d4e0dcc18e81d7128e4ab436886d312e24d9c09d93210e023472369c6d7128e49249b246d18dae1bb444f89710276057c3689367138d1b46ac48cf68d4f0c7436b81d7255a1a9c5ae93648d4f057c990870316be15545ad4373863a1b5c4a386ed03ae4ab41b985610dae1bb44538811113e268443482490e0202b461d937b17551586452875f16e6143e24a85a30ce24b5c4cd98410a06041434b867732b21cfc33585cf26290dce18e81d7255a1b5c1b992f526c90dce36b86ed113e057cac48c2b0ac2309218ec3733186075c956850f0d4e56ec124831d015a2eec38094091edd02b6338838f05322b2c05980ad231a02445168aef243a277c97d848f0cd50c7695698c3063a04ec1a98bb68d4f) (q (ReplayFast.packedGroup 6 0x63b425083f72b4e1da2643c06f09de1482602cdf520012fd67198576972f02047b04b7388b2266a5b6cd6121d52c6622c8a858a8a266e9e3957491eb1514624478793361e1c8bb88f514e711d48bd4a6385fe458250cd4a721924cba3c3c78702ea50343c38a1914c641d250cc1751ec205dc50c4a6382ea4fe23c3c78722e205d403782fb13352866a0090b48f0f1e1c4cdcf6102fa41d43df915c8f0f40043c3917a91eb05d4078478782ea01bc042846d25d245ca21dc4e109be45f454291788617129c92340f1810a01be3c381071ec2035c21d80f122e20c2c06980db00de036450c9163020e3d84531810f22ee55d4ac18767054a204c8b0869522fa198c454c82322e903c618580d301b601bc06c8a1922c6041c7b08a6301e2560c15082a9054a447c8b0805d27111dfe26d9174887705d48ae817d11e903c60838f6102ea45740be80f120e90c2e24f806f021e45dc2519175094e45c420280d301b6036450c810705bf57a452e40f181ae4cc2037c10f22ee45e42f0810f22ee45e4531806f22e604048008107021a3d848b1803701e245d4539830b265503c60838f61021a458c21d810f22ee137c53180f105be142c41f8773133622a216fc10d22c6041c7b0808900ce043c8bb84df14c603c406b849f094e198c8b8916105be2c643e693330fa21dac3bf8feb2aea079485a8175303243aa58cc40510cb538caf4911e8c5f1efc85a443ba2fa18bc087869522ed028634a917c80df45e4050806f22ea10ec317406f821e45dc26f8865107e20a43b9806f0c5f04348b1406f821e45dc17182e505be45bc8be9161163240040379171024e60143178f6080df51bca23857d0afe06ec03790ea96330c2407f980722fa043c8bb8127104645c2432ca63021e45dc078850b0946128480091710206458c1728b18814302843c3c101200110ee08791770d2a45f4cb8917a8143043c8bb917909be298c0788089014242d403181e90efa1e1c41e88650a16127c251917524ce15f42a085c081430224087917722f2137c07880db01b2034c08390e31ec2458c0308b6d276210ec87580a122dd2c668be812722f502860918f61006e458c531810f22ee03c4c028b732aea1da43b980a10d2a2c625b9c17530352db6531810f22ee03c441e850b0d2a601458cc4a722fa049c8b84a739ec200dc03091630112043c8bb84df14c603c406c84a32656142c15082a5107a29748b093b10876553c875837f22dd298e087917701b6113422d845522e250c48b94a05ab06266e152866322c10286050809f054a06ecab1916091eb4cc483a48618e821b94b5b946d0e711cce72b871a8dbf1b343a094868a6b0c4c1298cfe863b02d44cd8535092a19d459c98dd0cd61b1436386b90d7e0a4c502831d16da03322fdc1dd05125342052c1a90532029229ac1a70a6a2812200c2551eb10e7e339839705b60b540578cf6868f09741929140825b08847e38bdd27ca04b21a2c9fd0006435a18ec5ab091617ec2cb422f861263120cdc19b172e377c1179245190e44c4b7a9509082a106caf18da5038a2182117c19b172e30146ef8c872262104435683450fc220241a3937b1ad902960528e6c8337377c0cd8dff0a9637ba0cdcc870e660d1c6b6819b1c0a0e84677419b8e66298c6fc8399163234dc1c8819b070608bc60282890e020d1c6b68315063908be58c82991a6d066e39983471ada33bc1cf83990dbe298c6fc8def0a5a1d0c58c81bb14e6232c361873b0b5a0cc438088f50e0a22b497580e308021fa497283430b0608bc022819a94c70e6458c8d37068e35b453186c919de5ef41d08e048e672fd46fc8b73163234dc37f87331c092fd63808b73868e4bcc6b64b19868e35b4b518cee94ef1c0c97947e78e120e5c05498ee868f0d1c64387e7172e33bc198940e8d5f0e4c2a382990cfe05a4ae3918d0d860e1ca7584fb167a49a41bc43b1872619cc14c867f02d2571cb1284fb19f249a46c943478fce0ec41a38d370d5e0e4c37f8e050e8a54123f3c3b1068e34dc35783930fce0a4418f838703924eda521c67514862dcc52647e787620d1c69b86af0fce068414c92768fcf0ec41a38d370d5e1f9c439c6730a8e0a6436391428fcf0ec41a38d370d5e29dc5ab80db0da10ec61a38d37076a38141d88399190e1abc6778673053209548a186c70d724b1c0cb87e71b4e06a46ff8df92b0a377a3f3c6ff19de321c19887e6868f377c64388730e061c141a3820f16310d1e6778337068d21ce67783370e0644c497543478fd209541a346afa48a1abc69b87032f8633bc64383312a9a1f9e89893d68d5f5f0c6778c87066255343578dc317ea381489886ff27ad1abebe18cef190e0cc4aa6849f1bbe44c4af1834710e61f9c30788470d5d0ad6b5a82510fca1f6415a554d842e3014643954d19de5f0caf18f092d6955366028cef190e5f0cb5a890d0fd234dc38280690e0237e2a07d9191bbd4d3637f96e49f570d5c9e44d83936e5b1a496c92d1a0918d631a86fd0e8e1be431386508c6b360c3ee86349b071d1c95186f50dce55523eec107269918d63a385f30b4e10947cc87dd0e8e17cc2d384251f32008c2d099470cee18d4a078c492056571410e94012a9a1b6c6f384b90b7209246c1970f255118d63a386770dea1b043678c492b8a18d410e83eb2a9a) (ReplayFast.packedGroup 6 0x447c044957501e61d9c06887c909da546c531917c80ff010c0fc89191c6245d42be814f000a45c40a685df0bd606348bb95591ec1016e021805b200201fc0d590b480ff060c037814d000a45c422884310a8a3124289934308f1016e0c1800522e211440a6807f22ee144c3df805a830701bc0218d51200201fc8bb8431029a1efc85a81830bd64c9a0c1c043000a45c4228814d0bbe1e1c2a2945f10424acc4268d610af243ac4c7811d2bcd01fe002917108a2010c0a685df00de137473680f703fa142c7b0884100fa207c8c890b480b723d485a400580fe45dc002917324c63d8422c807f22ee498c7b080432aca4004002917300b61e1caba87670f26054c08d811d216a43ac2a28d6080ff00148b980430f0e01bc22a818310821dac03f917503aa4004aba8433a6863d820eac4bb1aa1060e00291730306115426e805b029a177c1d68f6101f6142c24f842c8307115426e8043080a231c8ba807f1082060c0c68f60830705342ef80fb03aa10cc285407f88aa207c86e85450c5d001602d806f080600147b0846700fe060c85a8ddf0c0245dc6e18c488c0300147b0840324b10016002987d22ed00160029001080610ec251917509ee50ec8bd443b8f0e1184aba876f108603cc0a685df0a16138426d917d22ea025c502843b22c50016021878700de3544ab284bb093e45dc8ba84db0c023d8407d846103aa210441f876b1052001403b460180b601bc233808083ab010cab2917700de35440a685df01f611840ea43a5a2ee45ec27892b083fb010c0a685df0f0e39b4c76939f2591010e021860083ab127c25d877f0a15071e8b08f5b22c5010e9a8804322e206ec0a681c7040a085c875862f0f0e07840ea85eb22f22d8c3ca87a3311615f42bf85d722e907567b080f300c202248bb917b03fa075426e84db22e645d423292a083fb45dc7b080f30f0e1dc43b395352aea45d422692a108ad07560f087870f261e843be93192a5a0b741d28365077e45ba021c04301e6226a0c0c4f126ad010e31781810a8a15048b99179038e13f402181bb029a3a5487581e1023207f424f809f0ee21e840ce857d27ee075491341fda1d6053410b804303761e1c74b81fd013e1dd43b887970f424c64a9682112d1e2b720fec4a70bd645da0c0c14d008606ec3c381fd10421ddc0c0809f22e6127c252917524ce15f40e390eb03c21e6a0fec78716d906068c8928322ee05462f59178829b1e1c5cb844d02a206048b8814d03fa06ec542849f096e40040218b0514e63d825b6c1c725662db2582d57501e651fa542c151190e053250ecef11df507f60a6815100de07f425b8d5083fb07f444dcf61075b01bc9a141fd972e40040a8814d09de07f45cb844d0f0e05440a684ef00de148424f95830542226a0fec44d20021e1caba87690ee601bc88f8521093e560c7d282a1054e458c9d18a228357046cc91414da2f601bc0d5807d1ec206048b8917507ee05445cb844d0f0e11a48b984e3029a4004aba84a513361d9c29f881322f2121c27981fd292905360e98053029a06ae8ba8151172e11343c3806f216a45ec234847522e63d842a281ab1336437480088211aa24acc24f8d61277643ac2be81ed0759217e7b087872aea601cb659335200106ae0c091710f0e06ec0d5860183a640020c0c151172e11343c3847108c63d848b98a1d216a15140c091751336437480088212aca4acc0e68b6c83033d848b990b50a8a37e4643415190be45c402d815110be45c45cb844d0f0e42d40c08091012e40048ba917b08e611947b08a8522e5060685a9177030245e442f9171172e11343c3860122e6151458284731ec23694878857d25663584875859322ea4eec4cd849f18092c163009347172d18065cb885f22e206048bc81f300b601bc23284fd01de4fd4a1293ad0dd21a441db86010add287602d815182360542300d2490c0110ce251900082c7206c3c98433001e058a002c0050911060650e90b50236217c8b8805b02a306040a84a1da2ee217c8b88b97160a28747b04b058a8245dc2f08787160928762268787143a45cc69bc46522f5287607d81e900023d94afa485fa2ee28748bc84df0bc21e1c0378d37216a15046f781e921d6071c70481ed0afa088c2e0818d10be3d843b598ec9bdf28748bc91771a6e42d42a085e10f0e2d8c959876d31da3d84582c18d160934de037818103de01f41118def1ec128769a8806f172e10548bb8f6108f237bc27e8e57275a28749458d3728a939b6037849f094e35448004def8f0e06ec0e98dee9047204c41148a9a2e64a844544defa90640025cbd61b172e45c403793ad1bde37fc8bb994d1caf174c2be87871ec263b43b3881328de45d4719c4f927e937be6f791789c0b65347b04def972e45c495b87bf1ec242d422f854118912e5e037805b1bde45cc70291790a7e2e5a702d61b1b9237bc8b98dff22ee11546248545030242d26ffd3ad09e64fd26fcc787098a12c48008b7322e92e5e6248459172d37be02d93bc9bbf1504a27917899ef1e1cc76876f108646ec67b4dc380de116c23091711ec2016c0404da58f0e43c49598d611c1243aa67fc78708da3d84c76876f108633fc8dd917530c6499c314849f22fa13849644d6d899e4fec9974d3783e64fd407783b7044933fe2f092cf22f133de950917499df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71e0e4900082c3009480081c9146504b625b80970b2607e4ae08a33005e007430281cf247a02ec339826924ca4bec9a54025812e001483a8787004a3d84079812d22e61164aba816121d606f479f81c7007e07548b84161804a120c15391790b264a4c2418025054e45e42c98f61025a45cc22c84f901e645dc01f81bb1ee64a441bb90b4825b120c01282a722f207cc03788ab09f23d8404b8005081605848758593045600fc0dd9239036a06dc7b9801902520a6c0ca8d4502590586205800520ea06f40b081fc804b00942059259004a0ff427b8099000a41d48bb803f037606f4875830b216a4a840f191791ea2164c8e5929083c703dc26f854103c50ff6037993c804b45cc1fe9171035645dc22a802487fb45cc1fe80f1216a001483a8451075e00941ffd27b22f10ff62268a7300490ebe94792b5250500968b9800520ea1e1c8bb803f01ee06ec0de90eb061642d41bb826d22f2178401243778a8a137400290750f0e01bc74a85df004a45e42c988ab0bda24642f3980305ba00bc005965b03ce50441bb916e804b151426e81e91eca009442496310af10c2e0f68f7325324a2409198a729fd03c60c380f0854f3d840798008830711a48bd40d18816515404b84fd00de1a4403f85da801345d404b800520ea3d8401c80610f0e01bc004917708c2178426f80770ece1db440d8793104e213494790b5030603448b88539250615d48b98cf730c61204309862903de45f407782dd301616f403f8a250ef9060e42d881b09be17848ba878709ee13ec8b9917d0a7e650430b867913e615e433e86ed0b7e0ff49d892e281a300248bb85e11ec2118426f8787000a41d401c80770ede210c285849f20ee15f42128f6122ee118400290750f0e00e403b876710b6206c2f084df1a6e45cc29f89f3087217042df83ff03d63ff2004cf6100de13bc004852109de001483a80390f0e01bc74a849f096e12cc25884b5200245c422f8077160a1d9c0dd81bd10021e4c875928f17ba584c85a82dd07960fa46da94a322c645bc1b28a0503d60ebc38f917c8013140c00290751ec21e1c004849f0a2612dc258900122e2117c29c958315ce087469e8315112500267b0806f054e002488d98072d96118c1969173200203440c190ea854f001483a80390f0e45c422f80770ece206c94182a5a2e6027e205997722f5010e9e38076807f001483a803f022a42d408b8042807f001483a803f0f0e45dc152830b074a027c7b088bd05422c1424f96c9054202640378a5d2aa60a9a04fc2a500de64f404f849f054a0c2c20294d2813f45dc8b984dd054a0c2c1d280f7000a41d401f8787013e1dd43bd878d10860504285854b075b3124239917a874b11540b0917286170a948bb80f7000a41d401f878700de45d4251809f0eea1e340a0830b1ec20e94226991a874b0a943c3800520ea00fc8bb917509460c2c7b080f7013e1dec42184db00de142c2a59189327a45ca185c46116090a968bb9171288e1dc440982a5089a113c45442a5a2ee45c43c3800520ea003ea2387750f1a03dc29c942b001e0c2a0fec097000a41d401f87872aea2c1424f92672b8215f40e390ea83c7022400290750f0e01bc08a81e926460b745ee41c7800a41d40de81170ece1da43d08773033a001483a81bd00de07940f1917922de13e44e789db038d07562be85d6804b04542a480251f51034627484ef0bbe025c00290750f0e01bc04c803f03da2f7416e853f01a2030c0f581e922de42d417e89db024645848b182a503aa02740dd81b306ca4ffc7b08459223a1d9c3e4881b28ae4df20ead1610eea1dc440f87c9250645c420284b110c9034604484ef012e034407980f51ec2458c03989db22fa45bc38f85c322e206ae20284b129a5034629f84e900ce1e04068881f0afa4a0c2eb91708307001483a85df037a05460029075022e13a43c3853f10ba15f42eb9171029b4a0cbac942a80ff01bc03f993d00fe00862018d37257213f48bc84d901d64a848ba930b22ee3d8407d800520ea00e42ef878700de3a54230807718921dbc2a0917b108642d431686230a16008424f84a3042252ec8004121b1da4e7c8dd407f800a41d403f90b5022a45c48bb845b0a72177c3c381211ec263b43b4876d26222134aec98bb0af504860908211023e01fc85a917122ee116c00290750a724a846c091750a8212848bc8d730bce35b2090d17122ee116c00290750a721e1c573811f88da45ea03fc1ef279e016e0f7917122ee177c3c3806f1d2a3d84c768cf70ede120442191bb22ea025c27b986327ca18b4314862322fa008434a821d22c60bccc6b8324800b001431740439c0e43aa002c05b22e6010c0a687871d2a01fc017811f024204748758183075a00148bb81ab10be1d9c3c98b6302a106ae2788469256100161d68f6100fe016c8b9800522e23a540fe84e1292245f20c1c121023e00bc02d9173000a45c474a844d08b60e9203fc00522e201bc03f844d08be381203fc00522e2010c0a6807f22f217ac8bb8e6d26a23d8421d992d200101fe03f90eb0f0e01bc5b192b30eda10cc02187872aea648c800407f80c600148b8804300fe45e42a081e9029e06347b0818322ee137c0fe418380865274704814f031a3d841b2857d00b645cc03784f117ba054c16e814d0bbe1e1c02980592002) (ReplayFast.packedGroup 6 0x7bc02b820f02e1015e02291730a7e45e402b81bb000207bc004806f044e3aa40b98e07022602ec2d2859c817714fc8bc853d0a863d8422c800520ea00e4004917507f6019c04787871d2e174c94993ad22ee287407d80770ece1da440d874f262261ec2fe833502821ad444b854b0a9e1f7c3f694ab19d5015e0dd800103de3a5410885eb0bda05b401f8479005e40040ec84cb085901169e68001a2e642d42a28001001245d48b983fb09c602ec004917522e642d400080bd21ba11341fd84e300ae001483a811500ce023c3c3806f1d2a5f1c7d48d6131e6077c8bc90eb22de4f7488f8045091220ac3a98229045a458453a89cf26920dfc52b83df07b20f8c2e781b7019a0b040ec40bd801245d41fd84e31e0d015e85a9173001245d400290750f0e3d8401c8057018202f486e40c1800a41d400090b5022a00248ba917307f6138c3c3844d08ae49ec8bc8fa90177250c3ca4057a16a15148b94025801245d43c398ed10461d9a000c00520ea42d408a800922ea45cc271878700de127c000917700ae45c4252900101762424012917909e6048a05ec821104a4acc3b789b32f8d02ee0029075022a00248ba84e30f0e012ca538f95037643ac0f084510a8a50ac0b1878880af42d40009177093e45cc0378057200202ec7b08471018245e40f480bc818317ac28e40bd81763d842a28471000a41d4004917509c6019c3c3806f2f8e1e5c8bd949f22c6147c82c84f522f902ee00491750f0e2c6202bd0b5000245dc004917522e6138c00290750f0e3a54ab281c921d6078402b916324c63d8401c80f908b2151403b81630ecd015eab2805722760fc2000c49f000a41d408a800922ea45cc1fd8067011e1e1c03784a3094240048b88057213255e47ca81bb21d6078405d80fd22c60ae41629161223e1514000822d286d02ee0f0800520ea04548b9800922ea02ec3ca87970f46567c0ce82dd0afe45e40f989d10a0245f417282eb22c60ae48b040bb83c2001483a91730f0e1514be340a1898e1eaca87409f89e24efa03fc82928de15f400a85d280b735f42e940259f5215243ce882528bd002601290010012012c04f805b22e212ec233950c80b701fc0dd8009018243ac02d9179000a41d408b802520021e1ca1580a10f1101fe04f802520020024025805b22f2001483a878700de02e425b84bb22ee45c422d85e10a7202ec2ba854100fe4a2485a40bb800a41d442480a18f264a3c061409f804a4004004804b00b645e4002907500de45cc29f809f0172127c25b84bb22ee45c4ac798fd14d9027e02d917922e614fc004800520ea030487581170f0e06ec0a69171035645dc1d283ac8013016c8bc80c121d60094800848300de3d84004816101f245dc8b184ef096e027c196917308b202840dd98ff02a1028629f800520ea1e1cab2898f22e214e45fa928280b7001483a802520021e1c0378e950176127c25b84bb097a12fc8bb9171017a02d40508f6131da1da440b8a6d22e622ac0f9921b032a4a8424089fb01a2016c67f862d1966162472b40a18176009480084bb22e212dc8bb849f000a41d4050917314da205440d919101874d3c85a40a18176009480080bd016612dc205917722f611b445790e10142458a05ec005004a400405d84bb22e201bc83a80c121d6045c24f84b722ee02f405b81bb0f0e50ac3c7876d31da3d84023845b0a721e4440c842107f229b48b987890f4216b4241917b01c611b40ce80f103c242d205ec00520ea1e1c02580551ec2447cc76876926220954aec40bb89f2001483a80c121d6045c01290010f0e01bc0949171025a02f405d983d037600747b0942b1e7e12743c480c30afa512a096c00520ea04a48b88047018243ac08b808b004a40043c3806f054204b402580551ec2447c03088ab05ba0a4c8b0822d051a1f343b5875331da0fd41529176825b04a48b8800520ea03048758117004a40043c3806f017206eca15878903b619cc1cb81bb328613e4875809700de3a5421788ab03e617b4149916128d645bc341872d22d648ba094c0252002015c202842c824717ac29040c1804a400404b806f018245e427c859303f203bc09181bb123206dc0168019025202e405b8547097e0a441c782f71af5048e0969177004a4004060917909f2164c843917108b6001483a8539008e07e4037809701de1e1c09190b5022a50ac3c487910f92206c40c919122e6499c24f8421002207540e4980283ab0b741b2829b051e4582091c0c122f2048c44240c1804a40040e480c1004a4004241812d22ee058402585e10b5a001483a94a7097612f48b88539170653fc1858b67216a0c641d7916322f622bc8b940c1804a4004241812d22ee05842f084df000a41d43c381bb294e127c25d91710a72116c060850b1082212c0eb857a818304b48bb8025200206ec2418161294e12ec8b8845b000a41d4023849f265e178426f81970f0e030405f80fd22c60c2c15c9335216a458488f8541045a3c6c297884e82c33d8407d8008825b0094800848300de3a5425b812d22f205842c681d50376529caf88f61001203e48b1867307d20b242f8961283ab07b40b0858d000a3a540378025200204b48bc84b709de120c83a81d5294e02e4af895652d563d84004801922e2263c07c81b30a722e1c8b1838f0ce659ccab641d5804a)) (q (ReplayFast.packedGroup 6 0x21e443e886d2c0a2a3c9309621155d0a960a28ab30f3e2a841da86e115461c0c19b8aad155614a44d84145828a5e3c5534145889a05120e0c5a727bd0506a3181c0823b0a945538141154a0c6417597cb0d322ac433b97b102390bae37f957e854b0504552831908321414bc38249200e2b2ca6286730bfe098ec0f93ec82830a941318141154d098e1c684190a0a098c124900715960a6404c88910f31098e282841914425e1c33b831311922a3a096c2a515561b940a2826315665ec409642a7851a2a82152c8dd15690a369ea89512ba9098e2fb8745138a21ac43888772c3e2a8c1da87390cee4f54550425b955a153c555424f8052005c4b7825a84972d0c1a4422b827654220fec71907060e1c19f98a683c760c48a541df95ea61d454541db9f023e0a0eac27d12c5071e5239880836f56ac8a641ab8e261af41c4419d8522290a0c1c5ff10fd05b610f820b076e407407741639a0a23220b0c135026630420a5cc13183a16e460a411d9192018a029c053023a07340a5415184d600020a6caad0a9a2a9a0a2caad154e15345554141af6204fe555812dab662ab2094c5ab072e02d42fd836a824700a404a8017012e098c339866c823f02bc16b40f78b4e59ca078cf8f04fe46e2060c6151f1d02f66688c67066202f44a08dd88107020c9f740bd818203c405e8bef01ee49846e887012576319a07bc0f71b0a03c40608c671b5a146c282842522ce09548f2915706ae2bec04180751f3903de07880c10c961d245f840f19aa6334406080f7074203c46ee40f79aa63344b6b8c6681e3319c068c31925765e5c3549608818b117c2309786818748c44f840c19bb662ec63340bd99a2319cb778c6719a202f46a986ff0e06377468f80c11bb62f3494b8dd8818302f446e8d52817b0c4405e83cb19a20a84633835b101a5bba05ec0bd0dfe37743568cd101821e7c1cc8cad18cd030637f8ddd0cee1a141778dd8817b3344b778c66814b169405240bb84aa4aec35695bc8143056c9c8409f88ca4c2a031c063134201ba031cf7d0632018c03fc25500fd018e03780630aba401a03fc2531751018e037832504ba018c0eb82110aaa6412037c32525de0974ad5806386b644ca02bc655008b38b4021ce8b007f0a04764403984ee1ba48294025b24a0d04bb940218e8a581a004c4ff09ea11da002d41b19ad00060108001000a34dc8b84005804211340029075004a3d8401c8001001245d43c3853919de060c8bb4021808645dc010803f07fd00860109171004a117c7b0403f808645dc000803f257200740029075004a3d843c3806f1d2a011489a957501f240048b180a107e24ca4b664045989200248ba84e5008a000401f92b9005e00848b883f70f0e1d9c40984871f7215f42dc90eb002a07b40da8d1104222bc2022c04322ee0004037809e808700248ba802122e200947b0878708ba63b409087670ed2177c409807f002a51bcc489178807f00848b880251ec2000400491750f0e13c427e917722f21174c76812118921d9c2d790a8804300947b080010f0e100cc3e92b92e0645dc07684d909fa45f48bc802108c2178402b8aed0d2a083c9b89162804b00041fe8001023e001483a9171001245d40129177094214e422d92951ae50096931800108d613c401290b503de061ca2d4025a2e20004235806f27ba447c0029075022a018c004917507ee011c047803f0ea21e54012403f800a41d429c8047022a1e1c12781450f121e4c012d28f07fd000600290750f0e0004012803f0086061c92e91710a722bda021d1731ec211640029075007200fc02181bb004a00248ba917307f6019c04787871d2a266c86e80c52002209498881c90ede43ac89a811701f21d4409f916304960fc488f8055227500fe01f8001089a03c422b403f808606ec01f900122ee000405d80fb008902ee0049175004a45cc86e88250ede010c0dd803f2002000400290750f0e44d4022d34f1ec1010e012800122e600248ba800520ea1e1c022917701764a247b08457007203ec02140bb808a45dc012800103de45cc004917500de3a542ef80bb030e02f480080f7094649b422680f0817b529c50c84c9329502ee0229177001245d48b984e31ec2115c02b4045804a00048b9800922ea001483a8787008a177ca0081871ec22dcc22c900121ba55944109171109a549a022c025000200248ba917307f6001483a878700de4a247b0803916e6116480090dd018a5594410881722e221345368539093e15dcb55898e804b00040f79173008a14fc8bc80bb004a45dc9499493275a2e340f78009000a41d40378ea902e6381c00c90eb297a06f405c9000804b45cc000804501764a247b08459000a41d401c806f03de088c112853d0a8600248ba83fb09c6019c04787871d2e009407d805722e201dc2aa854b0ece1da440d8773262261ec0b98e070032044c875874f028a3dac2fe833520021ad444b909932265b343ef87ed0eb252ac66a40bba2e614fc8bc8045000207bc004917509c6177c2f5917708aa015c9e78f6080af00248ba800520ea1e1c01c80fb024201dc8b8876f1086142c24f84a321324002022c045000245cc002853f22f2015c00c93c12729015e8b9853f22f200040f78057017608440b840bb800207bc75481bb2c364eb46ff85d3007e071c9b340578002) (q (ReplayFast.packedGroup 6 0x212440d90dd062d017e1a684d10aaa05e402f434d869a186c7d8455da0ba3c3413f905e8aab1344ad145438c52513cb5b453d8502451a29ac2f92a7114beaef8f8881870924061452184f63d4a254c1372a110e0e1c18cc5017a1074b9c43838d9a521c1ae84a919d21b9c37a864b19760e0c82b44a9ade60d720d6c5b30dfe06b4210c5070bc506b685884a90376148429785351d261084338871d0bbe168c24a8d2f1652108c36283ff29d206b46c792610a96355229ace9309521bfc29a97250cee1d94ae745358a4214bc37f8535249a27aa29ac64b0dce1bd43a4943f195114be29084a90ce20d942d986db0a5e14d42ff826f0dce379c33b95b92a52199c97092b921de03948e34535a1621086210854b1ba514be29086cd095219c40dd83650e3a177c2d184950a5e2ca436286c70d7e53a46c392791af114be24a85a30d9a19c42ff826f0dce38f43648d790a462d5467a4521895242c42aa819b0b661b6c37f852108424aec63e4521ae4a19dc6f344a98a4216cc37f84a9216214bc29a87652bb914d62ab8cc71f562af2297c3650b661b6c2978c9125e114be37f876489531bfc2a984a88a4315542a58db08a3f155c062451d86624eac4a544e98dce5eba263cad1098e13a41ae44c7897e131c55c97b115aa5ddc08e44c7898e12ba276d2bb023913a62a58ace89b70e5c21744cb86261a7a263cad10a9a2b3a25fc56915ad12de43588770c3d12d620d822a895f104c08e4489a4aa2434382830904921ffcc1782d288cf16c4b9e44638e124b5a0e3d82d038d047e1cb811e88af5ec4adb445380ca269221fc6732aad10eeafb9544815755dc9c24069815601a20d6c02d035910e60fb913884df1a1c1374433b0824e82210c7011df9102e302843e87ff17fc32b43f9827614ac0cc9735129a550a18fccbb196a152c624428786623d0ca85422fafce33aa062c287018a0c7c64083f90d9a41941ff8c85182e1b7414380c5063e32041fc8f170bfe08bc461839311920a6431986770e461c841cc83870b1a5c821ffcc85182e1b7418f8c810bfe08bc46187fb018a0d741d487230cee3f14260431f87f20a1c0628f17045e1fc44be8c17063e1b941ff835d08160e644bd440b92fa031414383f91e2e305c18f86e507fe0d74370822f32a209ac3f8839313aa0d5c1aa811d02b631c21ffc39305325c241da93e92b8e07441c3431f8c2608bc46180c50ce60a1c1c98c850cf241ccab0835d07320a642a38873067a0c7c6bd422f845e0fe21d8c6af076108be3af83ff0816305c6428287018a236c9308c79084232042ff8287018a498463c870111b62cec78b8d0906ba23243198677097a08bc34c4421990a2cec14380c512fa184c33c84210d5e0e6499b824919721a62210c35d0332343c839440b818a0a1c60b86e507fe02f49308c790a56236c59d887d10e22e2c64085f713e20924056835d0dc24f543f18a6087ff316c06288710ce60ffc626840b138a02f2205c2870bee32047d58c712b6602f21ffc75f106e21c4c4d84190bea28da143cc3d050e3204062867307fe0d74381840b319e0a2438287ff246a305a205c3ff1b360d7438192f318790ffe1438c81018a30f447c8c850dfe305c3b293cb2cdd0ff634298cf11f20a4c4304287850e321461e929d182d0a1e14383f99de2320a143cc3d182e0c6414380c506325e5c4f88249017a2a440568c5a850f0fe461e40c5818a32045d68535182d03161ff8c8307fa03142058c4c818b0ff4ad89905018a0a1a205c64b2b620c94c82825d22810ff620583ff19061bdc1fe8c4c850f2eb4c8282870f8621b4bd480bc88170ffc6418357023a1d243738c710dea192c2ad8c4c87ff5a8405e43fd98e2153405e43f984be0d72119c7010e0a1ffcb2198272a0616ec1198fd087e322ac9a08782875b0c4c12893612e090d061d683411a650d7605e89c71a660d7456985511a490eb664c952b18550e9654a86a925750e0e20d80bc86ef095418c8287232a1f0a1b9c41904aa3c247e1435d86ba34c461597ef12810d763739515068333f41a080d118550d0667e8c991a565b5c615430b8fc23f0a177c6792e0d057e2e4874311ca057a16fc37320950a9e7168eeb08a63b820afc8d90b921d0c18595ed0e7a1b04b7b81ed25f60c2c2e495ed0d8216842cb98632d020bbc15380d904360854087810706ba057c24d90cb0c9e0b7a19ac1d72d8d0b7e13b82df08f50c2e46c85c90e8616841858b770be50c2e15387ef0d821afcb7b8a750982172415396b700c50bbe15388d905de4ea44ed42ef821a17243a185a12bda1cf436082f90b2e13ec46c85c917ba0f247d396f6854f23642e48743054e082c566821f01de1a3439e42a781d6172441d85a1042e1264340425b8a0a53b420c8995095d051697d85d0827f094c5df412d872610ba08ec12d023a096c55a8aab028a2aa420e8ab7027e5ec45598679054d0476553972304b62ad43a38ab715560514554841d0a0a1ea455986cd0dfe0474551814d154a2a841778313151e19cc1c9986b1b1a2a046848aae85df2adc0a28aa90dfe5fa20a6c319148105160a28aab027e053455b8aad0db65ec4ab38ab30b5a508c55b42eb883a17dcaea82a590da0f92096c25b156a04b412d95371569051612d8ab4825b0514559812d15520a9433b8aa127aa) (ReplayFast.packedGroup 6 0x52c1ab816f02aa113436692610a6e186c791867d8de21b2a32bc14b06ae503432b867b82ee052c1ab814f00be04745608a87160e2bdc13582550276418a02fc3eb00bd195e0a5862f86ae500230dc11d1582002c583460d84aa04722fec06530fd134600382a1093e1d64a9e8035084e3c4478a8f0b04d603d47964427ab0613440bd84268be317c478a41b389a206cc13f85f19e4a1a5478f451d869a09e413a827708764ff400d8d96888f09e4ae5952f31010ee613c95cb2a5e64fa1d4c3b90bf10da6544816104d6002c4f8811d10ea1f1c0be828482c32a0c0b08b49026e2cba174cb9d173e0ea45d941b3a0f23c4483f907d210205ec2f090512ab2606c2bf905c82ab052c1ab8c490bfa055408e8ac10dc209ac1b4851d0366111ca4b930b05d1111e0a5815506ae2b042fe86e1023a09ac1b4851d036631242238449142a436c30d41b387320d5c56094fb04f2572c58598810365111e0a5835702aa0474560836912961f9443885fd082a18321b4c14b06ae05540bb8ee883670ea42634155989217f40bb814b06ae01d42f8861704d65de4097814b06ae1b341ee862d04f2572c13a95f704ee580c2239881005a00c406c80e901da06cc0b78f3d1e660f9c89086f1260a65240aa812f189205e478995a31e3a3c9c79482a31e720da43d58bc68c5b05e4a008f2a8c2f304c0998b4a8be331242fe817702960d5c30b85f1029e01d42b68cdb04d63c4489082768be33124c228085142a436c06c82770c3609ac2f8461ba0fe116c83c461782960d5c30d85fd0296185c609826b189201d41ee86231e223c64a7d82792b9631dcc408c268c47052c0bb8357029d187e2b38b7e8c2f052c1ab86170c37087c0424617989201d42fe817702960d5c0a78567199a1b8413583dd0a3a3c44a7d82792b965f5cc4083a91a3517f60a58357160e31242b38dca82ef05dc3a486170bfa13a463945fd8c2e05dc30d85fd0c96052c1ab8b0730d6187a2fec61b02ee1d2437a8f570d861afc37382550bfa2434693461f9b96158c6f4461b82ee1d2430d86f51eae1b9c6f88cdd17ee187637f96ee8c37185c0bb864b04aa33745fb96b50fca21c446d86111b6e10746e543ad86620eb230bc2170697264c0a541778c2605dc624834b0ca2052c1ab87490d9a494c30b82170a35185e1aa9845292e483a1aac88f26163e821a5c1771892052c1ab834b06aa01d430d8617026e4a5c666461b9892159c5f5461784a20d243f287c52f4105de1a5844d02ee18561c1929715b247244a08ce105120cbc199988f19290e0e0058bb886ab2b0494b8a9880130024574431ba0fe001c83d94b720f105feb8e817e82ef052c226834b06ae05dc1aa831b158204dc666435586961134005431b8cf20d2c3a486cd0bee0954323895d042e0e0c4448c95290e2aec66141778696052c1ab86730c2a002e13583310dc217dc12a960910d621d43f588770f8e1fa41a883550c3a187c14182852cf2079c178867b063605dc0054615872a1d243668ce115820954c8b83830ac633322e4c73f2bd228c22e0d40d283a0b6a2bac2db009e54f21a5c14b06ae047410b80c505d7158c63142e9b1423da20a5c5c105d618540628217275a30742ba86790e92304c17486f90d9e1b0447786cd15b23d7c1a58b9d0b5a052c2e4872307264ee4adf8399029e4fc443146158b824eb460e85750cf21d2460986f90d9e0d2cba845c98b8216cc2e446058a524892300d5f926d917ee834845b20d917c62b68cda8b834eb417585c119c217c4676854b19ad17c666b8551043a2b222e0c2eb0aea0ba42e08393312a2a722e0c5750cf21d2437c86cf0dfe22ec4348928856f0e4c1f982b731010bae17585748893456422f84592305111e22384490062485a2bac57505d223bc9d685c1054209746d48cf12f1a0cc42fd45c18aea0ba447793ad0b8233c412a86ff02b117062f8857505d21d2437c86cf0d7e1b0c47793ad04aa191cb3c88bf0fbe4cfc2e08e0117fe17f41ae83a928920a2447084c08bfb6444134942d0a8d17062ba825505d2191c45f88ef275a17f42a585c11bc117f62f885750e921be436188ef275a37c45fb8f170bfa226441692610b4a372c6db8edb171d17f61cc83a90a8e349a2fdce7f25d517c647793ad0b8237c46f08551043a2c6a2e0c6ff0aea0ba412a81588aeb15d44778c688aeb23bc2ba8c728b7b1074bb8853a8aeb15d410e855102390ba62de85c105d2085c10785cf8a3e0472174c2e911de170463485bd1512152c2e4c21d018917069d688ef05d2170410794bf173204ec6f045c185d223bc54482170b7a170457e854b1625170609b85bf8aae02f22dec2e911de372c47782e918e604ec09b8b8f041e2c1a2ddc26b130115dea97960307e50ba617482eb8e9249fc477826b000240ac13c952f04ea580c00d802d10c644a2174c2eb05d215dc37f858984aa49aa175c2e911de334c09d8137169e083c56242e991de1d2437c8c190aee19e460986ff0d9e30441a5923705d6573c5ce8c0f05d203122bbd3ad183a2d4c9d68c1d041e3bb466b45758a9603122b9c9db16f515a69aa835c8aab15542b493ad07ce0d622b4c5550c9e15a43898717072e369c03145558aaa489a2b4c35f1b06424a2aac5550c9e0d7c76a45558d9a489a268c9f72b450c5ea1984b90ae6)))) (q (q (ReplayFast.packedGroup 6 0x87c943817f05f65a6400e8dfd1069009600380830e2a009412e400781065ec40048749000e1b9402f80b70e7e562caf496812c3a382c1d4847880bf1d2400386e52f62020c366805f1c16497c2f3970880bf052c1ab80070e92002c37292292f6253ec1f584b8800f001c04185a10b525ec40a583570d9a087c2f7805f04ea572c05582412e9619f4b4c405f82960d5c005940107d6053c02f834d055a0472003c14b01060d5c2d485a12f6200243a480b707d617bc2e495f70492053c22686cd0de22a4c39f825d2bf2562caf48033054205bc7df805508f264940038161151216ec5464007800e396c0d995830be102de2f2873f2bd20c6c23c4083843e085c0a5835700165004bd8844d0bbe002437580b70106047409a822302aa099cafb844729f609d4263801b017210ec8038e6326a61f943e28285050603e488e876d109a058454493150af614e41464223829604d405b8083042e4f6c0a5874906ae01c400594012f621b34050812d200d05560a5800b06ae50041f5813509723c5c12e413582960d5c05b8083023a085c1f597b1001610c40558135003a1cfc943834d02c22a24371826b04aa12dc4f84135af621d2409a40b7842e052c1f5874906ae002ca0097b126a2231c7e588b504ea12e47b6831b32ee53fa041c14b0e920d5ca0097b1010602ac05b81358636112c28894fe816f052c00e873f250e017a055c27701da4cf2041cf17010502867318161151209acaff4083842e052c1f5835700165004bd8800911d2097403a82551cc629fc0b08a890dc6028203ac25d00ea398c0b08a8904d605f4aff4075b12a056c09a800720aa15441548ba68013052c1ab80ab0012503489191cb2ef10026111814b06ae002408e800b015650041ee8f33043e0fac041825d00be619c10b80752f621554223827505d2006c05b88f080eb055403a855b181901d60ad855b00ea42b20aac55b04a62e8a09ac25314fd02ae005814b06ae00242e7408382960d5c004811d0016147c33a839301ed0026004814b0b4e1b34338908c80131d241a584e90012236c0a58357001609541a7808302c205545614083826a5acc2a587e5152e5b6457e4009869619d478b8009004a49841c988db02960d5c36680830de2192c549873f2b160984a9080550a2a0da423c850d0156496c59e40ab8106192c0048f1724c21b340a586f1152657e4a90826100aa0da41ab816f044619d401288db01550da62348d948157002c2e9814b06ae11e4281836920b62a342928a88810719d478b8009004a052c3a486f50e7e1b9c51884c908460faca9e40258726052c1ab940d259615d2004cf1724c219d41c988db0446002c0a583570e920094a06808305b20b6c1ed810905f6134400480ab0c960eb4156c161151a12d454486ff05590eb62e983ac81571bd435f86e70cce12cc6cc40098cc602ac37a86e7001113467ab879f0cc602aa012c3930cea498446d822302960d5c3668025258a496a213d8672c060b4a012c00b02960d5c3a486cd084e1b9491497092d022e2cb5b83db29f61a2c01284b8884f002c0a583570e920eb40b08a8d04aa1bfc21386f5096a0ab4544864b1b9112d6296882f1701109e0b086e70b762a221d6c2550016052c1ab906f06d32c0c1a7c5510b7d0c6e27e94550c9622e2111c14b06ae236c0a7417781b24e5a0aac557153a2b1209acb13252e2a6a04dc6ff2ef501d61898ba28017002c3a486e70dea192c0a583571892026c12a813500ea2b0419883430fca21c4308841b15ed04d604d82550c46002c3a486e70dea192c624817702960d5c09a825d0636611486d85fb0446055218dc2551e1e0584111c3ad14fd04d63a486cd026a04b20aac617158104d60a5835700161d2437386f50c960e4c38a80830c46026c6248177026a187c5434135989204d425a8af6826b09540998e1302b1026e00587490dce1bd43258c4902960d5cbe78c628017026c0a5835702ee002c124822304d6195c09a95f7063605540be862c82ab052c1ab836902a90c6e04d814b06ae05dc0058249044609ac0aa844d0cae04d4afc816f2bee22d4788905102f6186a111cc131582185c54e413584ba013c965953d1e2d026e0a5817706ae088c5c78c73160e33746db813306623afc6e5400b829605dc1ab814f02960d5c0bb81550cae088c1b4862f07ba0fac1f3834f0016304c59b8c5704d6026c09a8c6281372cdc003809b175210ec28e90832aee11d4236831a8017052c0bb8657044618bc1ab815506d20f741a7844d0706002c5a543838bee04cc54a434f971e31cc66e8db702660954003904f20ce026c1a78bf70876418a1b4c44d0c35088e0a58357070657e40b7825d24c219d41c982a102aa05dc45a873f0492195c340849f089a0fac9ed82d7046e09842118c8d0a2a4af4890822306d24a445ee90d9000e157421384d1105a3c821c1c65702aa11340bb814b06ae19ec03886830d5e053c1f583830c2a2a24c3791c88d5f304c639960117511a0e0a58657072619d41f582da8cf7052c1ab9401029605541ab86570cf61a06226827904ea57dc13b96030876006c01680d90c3605bc98b88f107072fdc1c18ba88caf05dc32b827904ea57dc13b96030036036405c9403016d195e0a58357281a05dc32b88b504ba57e439f933500aa098411c823b2b4a) (q (ReplayFast.packedGroup 6 0x69c2d280bf010e0b0406c80db1b0e155436297f1052e199415d45558582361c06d80d9034e02fc04385552fe20a5ca4e849b017e169433982bb0cc6036c06c86cd09b61f9ca0597632bd215a4c3187bd05be11e432845698d9a1b9c82992e085770e5c16c82d726da495a14bd7f1093619cc2d283970d9a4c1c0a48967043e0a5cc6e926905760b622aac397017e068c33992ff0b4a021c0478089011a1654806902f207a0a5c5ed83bd0aaa15c40a493068aab023c04485411fb90ef64f28a4f073a2722160c397017e068c33992ff05821654044808f205e34ac691854b194d0b0604380bf0b4a0ef400e867303460e5c16081490aaa15a426086670526126498345698ce60e5c044808d0bfe232c2b482d905ae4c9480590132af618647ff45698d9a169426d808f0112199481f86f320491556339808f011202344968555201a1984ad645558ce61264331926905ad0ef633981a703460e5c1ff83bd0066087c14b98dd303e24b48a143bd8ce6069c1ff81a3006234fc90e42c18346089a15dc6e7178502fe1cb86cd017e1d041ab82bb01160234160839f139653844bb439f8116023c38096628583022c04689c329c225b215dc0bf039202a40578397010e08ca15cd339299908cea7e8299067e0e1c1de8144819720dc46640c99c7e2622063c9b91c7e259205fc0b5054202fc06380c90196022c15c82c105760e7c4f68a5304660d021cfc08b011e02240468569106253242ba89dc858329bc2aa8a168577072405480af072e021ca7e867305321b1c19f8d0b070d0ae60e480b50b4a15ec2de80b50116023405285bb0582172487b910f05760ae417e9839073d1726045808d0a0e285c4df95030ffe231485f8a0a858302d416085070b7f285c1ce89be85830e5c366808b011a43dc16092a522121bcc88b45bdaa2e3edcc1245bb811602344dc94e112c915ee0528a6f0dfe27b4045808d29ce0d022bac9bf141a4b9ca8145698116023499f855d13d2297ca8189ca8abb4cfc972808b011e0234a7b858729ea275a2adc3ff0c651556045808f0112297c52794c929aa4e02294ca6f0fea0d020bfc0a9015e02d405281a1034a0a64a62816302fe0ffc89542af89561c6a09bd86b026d072e80290490c3240da09bc1ab095604dcbd881cb055d1446465808b011202347f38b711d62198c7f28ff90c323fbc2348ff68397144404385a92ff21d1c366808b011202342f581d9039627045f08ff51fce2dc417e82f30cc63fb47f48ff90a3f1c7c4ab831513f10abebfc8391119616a43a386cd0116022404685f3326208540ec81cb1fce2dc40018eb11ff23f9430c98631fdd04de09b8965055e24bcbfc83910a3e257a1b9d63f12b504de1b98211026d147649986dd301113464dc898b2e82275a09bc3910a3a134409b83a90ace26ea268c39109a1147e38192408a3b022404688e311a6237c28cce3f0a2b1fec286c7d929851346045808d127e3d3c4e144b5a9865e8c9bd41ab800e06aa1b9c4ab2ff106ae0d58953011202344c28a2f09a21f6ca7241ab896a249c1b9874b011202341c98673145e13443fe844713a60a642868d8d035638dc4c281b1324604ec725450d924e022c047808914b2530442c87b70991134625a8927011602243da84c9a9ae2612263d911096f19cc14c86d2896b085c1b944b3a98228ba223ce3f13090eb62968a4887531fe471f42df91960ea4044808d2022198c16f43a9811e022481f437386e6001c524854b145d0dce0038a6886af12ac952434b853219cc0b480d5193619aa0cfc8dd0696067a1a7c6eb00c50d2e0eb88dd06960d5c35189a11016107412480bd06e60da4bd286a1014a0d3c6eb43698d461074c5d836886e74c843c24369ae521d846124357936e1d521a7c2990ce60e44a628acb1a2a40841848103015e0cfc3ae814507325f7a1a5d8c31de10c6e7298e4d0d2a396217dc25d20e10ba62d18924855b15a4062428d812a025c06f80e11e090a16088851b0cea40e2014c0170051090668182d284473cdc893827b04fa547ca19421fa7260b6a0eac3a12d7105fe018817e805300a40ea417f8ce6181c14b817e841700cc51698be83ab1c5413090208367025c394417f8cd25e74336415b83aa03020aac70525d61fa4199834904a22f220a5c05d009e11e209ace4f0e3502debda8f671be50286003835e80175674a4d4009846a63ea003c14b06ae001c3a4800909d23722004c00700160d3c004408382fe4bea004c14b06ae047400380090016020c2a58afd2eee4692041c0c5017a14a40418dbf1626095409b85bc81075a6c43a87e90aa23f0c8d240759fbe151481b405f88f2368a012c31b289d001e0a5835700160024003802500be104c2a88c4680bf156c0054025823a12bc2a68abf06e62bca003c0090016052c1ab97b1010616a40038071281a51e4012805f1eae53ec23696db2aee01d40a78255023a028405b855118d102de2fb94a5181e181460840a182c22a24135815b217242dc7e992e9217501d60a780a080bf020c38a80250016052c1ab800728f2503403885a9029e1c64bd8805f08da0fac16d80a10c1a095403a405f84161d2437a86bf01061c540a58357000e1684004805f0a22146498b8017003a17e47de973a80bf1d2437a86bf01061c540a58357000e168438c800907ba) (ReplayFast.packedGroup 6 0x2fc046800d025601d40d189b90782262c1d091a2834701b403a812b011a068c04581b90db660240e741b993ca01d4036812b0346069e1ce81b88347022c046893b126e14744ab412b80ea01b40d381a30256253c2d98944825701b403a81a7034604ac1ae85b3139104ae03a806d025601b403a81a7034616c4045808d06e21fec41b81b913d21254a6689dc8373022c04683710ff61f6404494c28347022c044808d13f2255c0d189d6834f01d403683bd034e16cc09541a792ae275c045808d1e9e26220d1c51506e102fe044808d13f2255c4eb85191311003600681c900da198c05f81a3011241248218695064a406a0d1c0bf0cca198c00684ef2a2e0224824806d1d62068c82381b90a36069c29141b98112090c23481cb119502fe332865d00da198c758800d00ea02fc0e881d903460ca40dc41a380da01d409581a316aa588c12188cb0cf20d5c52f42438dce58ea0dcc4ef0cca198c75886cd2b3606e437386410c9649d4c4441b98cca59fc3318243167206e418e986306f9090e465959b0cca59fc75886cd0112367414f8381005a05ccc31867905be27e44ab8a4f136a1bc418a8fd9218907660e880bf00da0034192806d00ea04acb3f85e10112406428f903083a3072400640bf817e00320d3c0d9167259ea05fc08900da01d409586630392390c05f8503034e16cc4a2869b13c9069e4fc869b12ad02fe33180890bc24112006c0bf0cc602fc036808b01121974332800d1fea4464a8b911513c61a54881400d801a069ca8b808b01123fda0d3c06d09de545cb2f864b0a21003605f86650cba01b40458089034e3fcc0e889e32202445c08081d3001a4184888853907a20c544f041d180ea01b409541a7817e199403680750256141c0e881a713f227742d88b3913d1074649e8957167216c44a441a78112023425a40bf80ea01b40458089011a07d487c951721ee178405f412b8116022404680bf93da29bc1a0894f0a2a540a03ac08700ea5cac05f96812d6e51141e440bf817e01d403687410d9a04ac0d3879f03ea19640ec41cf9e9e25920d3c07500da02fc0958735011a022c87d81a7095619a20d3c08b011a17fc30388cb30c643cc30c97fb21d104aeb9586e50d9a198c3cf81ff0b1e620a05fc07504da5a04b0e81f7077d01d63a0806d0d9a01d405f812b00da022c047808d21ea0bf40d384ab1b11069e047808b011a43d4036812b25b208dc87382451d6243b403a865b13c6069a095c06d00ea022c047808d0f3e04ac87a8eb1227e196c33090ed046e278c87381a784f643fa095c06d00ea1d0436680bf839e074415740758dca1b340478089011a40345b880752d021e7c2c8865b0cc2654a03ac7410dca0224047808d201a2dc436692d93106090c586903d316a103c53c9035064a3f742a48bcf202d01b6366808f0112023405f81a700da0a1403a900d16e20b04b4096b7302e10e4095970a85830b0405f807516e20224047808d201a01b41d4902f30022dd21d4c08f00ea022405f83a92082069c0368285063a40f21d4c0bf0112023c03a806d16e22c7c81781a703723f74142903d0a820ef21abc55d11590b060d3806d017e01d414284850112023c0768b7103723f7481e967d205e0b0427f849d20690b060478089207a0c748204075850a01b40d380bf0d9a022403a80ed01d65cac27d84f7078a0d5c16081b92a46566c33286cb0dce0df446582790752072a03ac28500da069c05f86cd00ea07d41ab84630dca490cb4084391fc5118e1cb81f508c602240468b1f201214a49b889748a53023404481f503723f548079267201612762a483bc88c70be49db4357850a01b4b5b83c1011202fc0469013050a5adc807806d034e0c748044075850a01b40d380bf0112198cb5b80750dce0f04465986304f20b040e581b906ad01d6142806d034e198cb5b86cd00ea537416095232b36585a160c2852d6e01b40d380bf011602247fa8ff9063a3fb203ac28500da198cb5b80bf072e022c04480750b5660dc0f68ff51ff207747f6871f025e0b021abc3a906f901d614296b700da069c05f808924ce127401783570372605c1be83bd00ea0ea61de8089063a40ec2a48fe086fb0224819902d1fb6152451f8a4f0b6228e21abc2852d6e01b40d380bf011602247fa8ff9063a0f047f6431d8e3e0ef453785af14bd0a160d380bf01160224046828503f207fc5b88fe70cc61e7c2e94285834e01b405f977d253e1b345b8923d2a46164401686cb0baa022404780ed0a0213f42ff831d119501b605f806d0116022404681a1299501b605f808b01120234a6583570dbe01b41bf97c112e901b665b835700da0a6c4ba82f90cfd01b60d280bf06ae0e5c36694870ce201b45268bc108c501b604381a5148601b42d584b1050a6312036c671010e01b44bc4357834e02fc36683570a521b94b958fe305320ea41be81f48a5302fc294855583e25f04c624529817e069c1ab83a9959619fc32f927086af02fc044808f011a0a64806431da95209cc80141a7814a069a160c9d7075226220d3c1a7017e0b040d18675072e021c0478089011a125418e897916664032160c49516e1069e1cb86cd034e0a5e3a08356834f02fc0458089011a16ec14b81a71fce60dc7f685bf16e2022c0448507093242cc7f942978116023429441a78ce6))) (q (ReplayFast.packedGroup 6 0x19fc054838703f24bea045c2990bfe058c26397de810f1bfc276407586be054413c947b04e901b60368b0f0e0213b2036c06d163a057c2b7406f825e04a2036c11d0dfe01b4545975d153e053425f835315ea1d5c422955d15fd01b60a684bf07960294037406991120dd2006c069113e04dc006406980ea09240348087001a263c03683cb011302b459840878fee01b4045808706e6257a043c0750492021c3fb8e3f138501d603a87e1034501d603488330f5e01b41e58075018e023405280cb011602244b494d71225023606388330fee032c0d34075811e022c42894c10fc201d4b5989a2810f01a403683cb017e021c0468b31019102fe4c7800c811b01a40568087019101a63ea806d0112023405f8069127e09444b640699066032c03440bfa9861f8405f41a7937e38fc4b440c7936e0032043c06d079612541a98087018e02d44918397091610fca4440698faa01b40448069127224fa034c7d500da022449c893d125e023c0458851298225243fb87af011238fca6b893700d2240a0d1c96d2d66266209bc6ed001a1b5c36a899e8197023c0449506818f1fdc3d7808b011238fc06340c990a21fdc045808f00ea032c71f80c8819721443fb89c31c7e01d2064d4c1139501d6045808f00e901b603688dd0019031ea6b890a817f24ccb59892e810f56244af406d92ca2644043800d13221b5c045808f03ae1bb444f87f710a2031c05289e90b0e14b44f2400d801a06ac4b2899100da021e49d80890569003600694c70f6a203cad4407592ee53044b6400d80da00340d58089011a240c487890500ea094415586ad248101d600681ab121e01b4188890280db022c04780870f621eb496e92e500ea01b4006891f12ee287c09d894b1345021e036800d01160224043891f12ee535c50f40878116023ca798075a982161c2968a1a80db021c036898900da057c05f80c480db06ac0458089019601d403689e129ae04ecb19406d819612ac03681370e8201d406486cd0356531c3d887b525ba203cb5989cd07a60f3c124830907325a044e1838f29e2549416d413780ea032c04394c70f624b744e68a3480eb021c09b807514de28d42a58a4e80eb032404389d7071e01d4036413782be26a44cc854b133d032e00680871256057c49080cb12290326043800d019224ac0af8921122a0034065c54b1235032609b808b011203240af80c5019602f2064c0870116022451a80c90ffa1ed4a6b89888193021c0644137a98e1eb499f8e3f017f25b42a58972810f00340d580bf010e243c09b8353137206b44f24137810e06ac05f86ff05722772065d4df1c7d021e04394c70f6e1bfc3824087817e1bfc006808f0112021c1a995191225021e00680bf1216021c48d87ff145102fe339806d0d9a00340d5808b011202fc48789ed0e8e1684a7889b912ca38fc3fe87b529ae278205fc6730dfe01b405f838f06a6032c507808f0112225441b84ad083a02f2065c5a12ce502fe00680bf1216257c37f808b0112070c4e140bf811602343fa4087801a06ac045808d1216540c48740758b4212acb39406d835627d4006892701120234036895329861f6c3da94c680db01d4047808900da1ecc3d687b7106e4cfc38284470dfe274c53d835302be284ca648a6880db0034493808b011201b203aca59145e0034493808b01121324045808f0f5a4b94259406d899228ba006c00d011e022c03a87d325ca01b42598a5880db01d43ec800d00da057c4668a7a80eb003403a8953035654044fa4075835602fc052800d010e284c047808914b201d442a8837095a10745174087817e003403681ab13ea02d40438a5900ea214c42a886f0ebe2b2c12489f12b324f2c4654087816a021c0d4821516e207d4102848d296102fe00689d3001a111c99f8703115901d6006808b011e12ca036c00d135e00344c2800d14d201b44a9800d00ea274c19881ab13ea029452c8701034e29ec47c88cb0dc20eb44d84075801a06ac4fa808b0e060e6ca1a406d801a06ac4fa8089011a5ad428687e4801b06ac09b806d001a01d43a080bf14a625244d18977143e157c50084e9252e232a05fc08b011e1c0406580bf2cc62662065c7010116023cb31896c817f01b4380839f2dde24fa03ac0bf00da068c03680bf001a032cb118074819725244d18977019650f203ac089011a01d40d382b112ad01d6045808f00ea26d20d3c3a10116023ca7b9359308d032e4d183a114bd003600683910d9a0a5c006806d00d202fc06581a394de253c4d4812b862a4d32065c12b12ae032c49e412b811e0224046812b29861f6c41c94c9119a285a095c089011a143205fc00d0d9a27b405f89e900d227742558a070e8227e4065c0cb299902fe4c8806d1276022c047896513c25304bba885280eb22cc42b94f6801b003403a806d011e022404683c1017e04ac49b89d713160e848d0902f062a46f41799386825701b403a80bf01160224046812b12ae26d41cd851506dd04ae0368075017e022c04695030ffe231409589a9217e267a095c08b011a540c3ff88c50ff61f64a80894f2de2251205fc08b137227e44f6899111461ffc462872513c90036045800d0b5a02fc09589b91322228c9ba95dc825701b400685ad017e04ac03a81a709a104ae045808d0a3a24da05fc06d00ea02fa006c07500da) (q (ReplayFast.packedGroup 6 0x1a1439c83b507ba02fc06d80830d9a1bdc01c84e72d1500e69a099430071020e01480bf04322374041806c817f1ba43a286850e720f741ec83b5218223942ff83b707e21912041c0290dd21d14342873907ba0f641da90c1189623941db89ad02da16b446e8083042603240628c5f017e30ba064c1752802032486185572179032669481331721020e0ba86e90e8a1a1439c83b52182239432292c32e3500a6003808303b200a41da952f11ba066c0a881288053032446e874507e63b5405080e7025a00a462540c991ba0e4c050c25d036d020e003864f07ce0f74003874501061ce439e835f0192064c949924f06aa0052041c3e707ba028410382190105039e1f580e686af13d49f94345818a4d4c1a0432984d6306a191c38f196636445ee953e85d315ac2af8dd4850f1eec7a040d185d2357c63982871be20c8c0cf80d103350c8e1438df102be379438092bb18e50a1e1748d5f19ba0e8437f8c730e0a49543b18286863b230c3af959885d3001c46e819a85bf2f94b5a42c187221a9a15cc6c914550ac61588d550c963d5c6ac86ff257630da158cca52eee30da157c081186d0aae7dd8c0a853f304c1358c72801b00342fe4297801a1f02142c00d0ea109b6006874e849f00343be4013801a004a122c00d0ea5090e28087350eb508be189831917b107e62e5834483eb107412a8ebf0d621acc30796650a7507beafb842683c35d745fc41dfb1aa066a0ecc0070c9d073e38e808e818f2f7c16d408f818e023c0e780d10109073e042808f0146157c06281cf079611347ab923f0ca1073e04281cf079606d4051841b010a5e5c8488610839f31940ec8bec811f077c0e780a3011e001c2b38ade83bf077c04286e50146319461d855f2a2603120efc0a3011e095420d861110ea1fa47e18ca9010a1b94051855f2a26338a0ecc315239a280c40497608397001ca9b40a3810a028cc5d81ca83a30ed43e7808d876a023447c83b08147021405181d1039602ec95d819b11f2292a0e8c0850396028c0e880a311d9074604281d117fa0c4c8e48289239a1f0cc098267291a1a146fd995c83a34244add41cb814631bc63e40a3802a072c05181cf800e30ea051cc650e821b941e583190dea30543258c7b014617dc0e780c5319230a40e88c59152223541ba41d1815a09244f741cf8ce60c6463296a32f2e30a44e2838f01ee31620e5c0d1000e00543a084e90387359412a85f712d632a2099c1332cd106d6189831917a1028e53897971875021663f8081a57601d635486ad04aa2582026c1391c9d005e0748172801f041c0428081323601348f49093002e481400791f3075e061c86a400f802e4814040804d0032646c0428e71001e47a4849853902ea40a40c390d5251e1e544149311213e44340f681b5254215f48fd84a507ee1394243400f8102007400792b8802f020400e8017289e47ca00bd3dd32360204026909323d2453429c845104aa311a007c081009a424cc8d91e9010a05d473890290376003c8868117030e084486a85392856078483587890afa1e4c5b19205116e586a007c1bb01da0204c8d91e927ba453401a8017010a39c481481c323e6003c900807509de48148fd84a503961dd40518fa5054246dc10783228397207c941400fb23647a4040804d212602140ba8e712052113c00741c389b247a481484f709e247ec900915507ee45a4a2341b9843e61b20d5c24f1ed9069e35f84c08347619cb7384c0826f2f2494b8c9c819304dc06487450d6e235a064c1a304aa03220d1c6e502be2872064c6e50346057c95386e90dca068c0cd80e70d6e04dc174835f01921d1421787450e2a09acb5987e50f8a0a0c1848e750432081c14992fb11ce03ba0d1c6b7026e0ba40af8327049225c209bc1370e8a1adc329850e826f1b94374819b04ba56ac3278e8d24d5039e07387450dd215dc372864f31a650040c381ef02e657e4b6541298336306cc198c9c81cf039c0af87450dd215dc00086e511ba4c4c11740e78e8a1ba42bb86e501ce087410b94010c9e634c46e806d0336306c1c18b5081cf1d1407385ad0e7a0fcc08680c90252081c97d41298dca15ba073c7450dd215dc46e87450dca1ba40cd86e50dd2193c073920516ba4a42073c6e50dd2193c902872f2411032e3a283b70d1e03ba064d3c30a4d031e632808f999e3f0c95d87e50d525c02043c703257501d627993d280db01b4571811d010e2c743a28075158e0cc404784bf071a0ed4a82933b2dc61ec43eb80c72d8e3fec3ab819b0e02269c58740c7953e01b457183b5071a2a2c08e8af503be5ab41448edf070d023e56380751516021c58e806d15c61d14047868511ca1ba439c83990192031c57a40c9810e2c7404786e900da2b8c3a286850e720e6447285ad00ea2a2c08e83d5134e09941448b0f090651240cc94ce818f16b405f8b1502be2c3c6a08b08817f1c0c210408f823a2b1c1988941033501d608e8ac700ea2a7c04792970335023e047806d15c6021c58e874511fa17fc34288e50dd21ce41098adb0f0613e49a0407586be01b45718087163a1d1447e867300ea239437498b101cd01d60368ae3010e2c743398ac711fa066c101821325f601d2047c087163a01b45718745023a23f41da8ac70662023499d95bd11fe066a046c3b5072a1d149f482992c32) (ReplayFast.packedGroup 6 0x15e40d8061089a053c11682811d823af41fa95f304da151408981fb1cbd010e02280410196053c02b84690085015e020805708fa032c7458613007e053c38886b7064e144c9f197fb035664aca16944d1795015e309816a808b032c70c814f1c3a18ec02080cb1c32053c38986cd0e1e01142898e1f30ce0b4c0c6835a808b032c1938e188083032c0a786cd00ad00fe02286130196053c0ab8041089a00fc73c8e191d163a0c237803b1d020fd407a8767103610d42758e8f0c56046e13f8e7681eb053c73c80f90d9a01dc0ba833a807f01040ab8045029e00fc70e8e2d1c4238942378e2304f6386c3158e2f01ea38ac0f5871f064e177c2e140f58bd60c9a01fc157029e0c7c020814f01ea11bc01f40f5808a055c020814f08fa03d41408ebc81eb1134309814f05023aec13e8eb71d2218ac76680f5030a046c7268e69027217ac29f8ec68237063c9fc40f585e213ac0a78297295a079c0be8e5f1c9a046c440404182ae032c00a82b7002a053c1b08e1d1c423894171806708a2388c21284b1098a127c7138e0f09c6010407a82a925f207ac93d8e2a86c300540a78459063f0a0476042b79c32116474141578196055c36684690ca90a9e745814f007d06160a780f901e638e2022c0cb029e01140b5c6cd0c9d00ee01d8e23009238620abc14f008904d61408e8a81970adc153814f0e221c4c383870f02ae11a47168ec90196061439940cb84ba05ac153815708d204d4065873f1461032e389814f0e1e339c234813931ee38b476480f909e20c7c3c581bb031239ac2a0810f1dee17ac8d381f32526032c9fa431f822a0624735416b854e055c2348e2d02fa0924366806d2b7604720abc14f063e055c764816b029e1c4c387823530ce0ce66bd825c840f05ac7644185b15205ae13f8ea082af04d4366864f02d60d7c12e958b026a053c389870f031e055c11a98671af5055e0ab810f029e1ae435b86bd0e261b3438786bb0c9213d41ad821d040e1a4459985db05ae2c44a8b8d7f067264a472a416b826a053c0b598a9030a397413f8e5e82d704d4afc836102d639121b0c6cd026a57e41b0836302de1b34732853902fa237457f43618d9a04d4327958b029e06247338e651cbe14e409c810f1ca213cc2f581f3252602f42ed80cb0632536218fc2a7089a04d43668e251c4638b41fa95f90c9e184c0e68e15030a384409c853f110a38aa0e6d5f904ba053c389870f0a8a04e421b8e1110421804a5c95e7256605d410f8d61039a385a153c0152dc20a9c278873f257104d609a8ecf056f01740a787130e1e097439f8261085a131410f4135829e1b3475b8e1f1daa195432784690c263b4409a827f000104d60a78eb701f21c4438987070e1e55ccc548ed9026a13ac0be94ac829f053c366865506c1063628795aa807700f401d8e80829f053c18f9370829f053c1f58361009a0adc70f404d830e11b40c68e611da2151402642b7829e083c1ef83eb02ea113438886bd0e261c1c38783711cfa51d412e95f9056e579c71d82a1290204d445e81bd1cdd0dc60a7821d064f1b3412a8a1c829f0c9c1b883eb029d0dc6086939c864f0d841b8832703761b341b1992106e638eca3a967104fa4dac00043738d9a0d8c226837300da0474c6188bc86e71c4438987070e1e05ec0be8e610f7e04d21b8c6cd25f90c9e38887130d9a1c3c965949f08da11d49a8940d03ba135cc0d8e47064e4bf4366836331c2637cc9343278e261b34387806d200e0c9c03582d886df1b341af4361821a0c7c19583eb1da90cee1af8e7c86731b3469c423388660c9a0a7c7110e261c1c366870f029e08ca18fc6b90e1e607a119c3350269008e149981f276d005620990891892311c00a8c330e3a570ca2e40158466313c35586e7002a544c2a884ae802b1aac0038015055e160400ac31f002a314c65f833100461e9c00a831f04aa314a18fc31f0742008c979430f849249aa119c015046602ec62942338c2608cc209939a851f5bec92a4233800e1aaa10cd33326f9078e0f1914e83b304ec1d241b7919e5ad20b6c4b70bfe64420a8c325226505160038358826719cc1fe4129968a04ec60540e7ab522e8204ac095012e51f205fc33d32a902461c88091015202bc11981a50342051201cc039033d020e062944906b900e60eb80390e8616a426d88dd247e1bac108836116b500e60af871d0106028c2b2803881071c049b286d50dae5ca4c618bb88073020c36a815f136e1bb401c889e81072facc618c62807321b438e88690e021aa4051989b1b55004e05f81330dca00e40af8c7d0e02004c62f86e9033627fc07340138266039c01c815f0dca26dcb2786e50dd2066c2fb815f18fa1c0463a8c1b130619c4367854d18a2144c0948c4110d22254925965d11121f6419d83370672105420f8417061e004c61792850fa2020c04c828f29862ec2099c151136e04ca0a8c13301ce00e40af86e90e3a15942a780a301a21c040a898c313fe2f9a0a8c13300721d0c35b80c903ad04ce37286e90176066a094c551043a01b2073c6e50dd202fc0cd8c6b2eee3352064c5a909b502fe01c87430d6e075c2d484db017e5f4cc6188fa817f00e40af86cf0e3a113421480a281071afc36185470e6209a201cc6e90dca28740cf819b2eee4a9a014c74500521ba41db85ff11ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc5fe8a0918f9006620a80191a5a5d9c63e40199112050438e8a5b00c20e440658709003205ac0c18099016202d425d8bfd030a4634a3e8a2d16be0ffa0c2c41505120acc63e418382d6060c065806102821c7452d8185131a061c14d80ef040648620c3c14101961c24030816b030626344bc818515962ff42498a5b02ae5d1434c8d670612080c0e38d4505da03bc36384230c9a1a2433441858196050438e8061042608543a64183882a050428185d70d2e1ea433b8265033505ae030814117c62ff40b5829d030619dc33c95b9033609bc0c2850309950616065870914b6018448e930305860e645238ce51ace50f463e418381961c2452d80610d2e5d142818d67123a4c0c85180b10926123c52382c082d7032c384814114b601848c681570d2e5d142818d67123a4c0c85180b1091e35120abc6770cf2077a00cc0cb0e1201841c88889028216ac0ab801b00322f040588fb500ba140c31081a109aa1a5c5b786770cf20a6c0ef415781961c2403083911112296c0ab8bfd271246345168389034a44a433b975a82af032c3848a5b00c202d414c98c5231a0c24516869929fa19dc4ef414f81ea31f20a0c0a302820ba46fb414199ca002c0428743019634b4030925317fa31f40a08d67072a489a0a0c39b2879032e005948700c1023e282801480c3075c030808f297e032c18c81d718fa30549a6808e8197032c0eb8d67011e032c6548c3b06622da437f9919055d04e620d8014826b096454e411b871e64fc1c3832f032e05041a140fb8016070207ac2552329032e0eb800700c32e4c63e81d91ba9015e33b818280a332a45d28d64809b094cc0e40458d624bb2016c607005a0a7419e80bf0c4a5a4a020cb31131d002e387800b008a503438880510e264d4402084d7009a053c366856f020e0c6c2e080630a1e085cb6340458016064c022404180ae010400587110e261c1c387847508d63bac73599290e650116020800b008a01340a78ed91d6e1a547694057801651e40c3800a80a30104026800b029e11cc23880568083002c03092632dc2010400580610322005438887130e0e1b343878ee10e6611440288eeb23ba39c42214061802a032c03096e11dc2116c77940cb802a5b8477584551de5015e77c8ec90d2a3bca026c04d0016064c1b740518ab204e2026c05700a23b54366856f009a002a028c05700163b54065805125463b42028ced3002a01442278ece80a3002c388870f00a2109421584051ce2134a065c10b26d10186c73800a80af010402b8ed30cee002c38887070d9a3b5423684731da217cc767804d0b5a018403692e9281a38ea030c0392ba235d202bc00b0082011623a8ed480831b347e7403f88b6005201dc4ff2871002e02b80410c26002c01d814f0e261b34387803f04ba0b5c02280611c52387c716865506de03d40658415086211e207ac44d1c4663d4aa58e251c4e0fec0e681891c290186387814f0e2609746bd801b05ae1cfcafc86cd1b4209fc74f8ea10caa01840ba860102fa3922030c44d1d42184c0308e9931da1d9c40d818b1d3618a434a8ea480c3504caa595e91d363a7405a93a502a6209407a8e48808b015c387814f0e26002c01f825d1af608a400d82d70e7e57e4020861300761b347628e1d1d4e3a4475b8da11d92195422680451d7a642caa595e91d8602d403093a502a6209472680f58ede44d2022c613029e1b3401e80f51d82137402240f5889a0b9c12e82a10c26053c36686291d9a138403080770ece1f243dc845326fa3d041d38ebb07ba0d6a030c14f02ea05f43008e4c80af00ec0a7805704ba08dc9c582a104c2017402c80611d8a387471c8ebd01ea3932030c057046e098402c805d04ba0a849c5800b0076018413f8e9f1c6a3a6472480f5894e11740be958280c300ec02b938b046e098402e825d054201043668e291c1e018471140cb9c4a1a543148e2e80c31a54a4d8e2d1c5e56743148e2480af002c01fc03f00ae046c70c4057850218ea01fc14f1c3a00fc73c40418016053c366864f040e38b2005c14f0d9a002c32782791c5a3b2409a814f0e261c3c11a83388017002c01d806101960104005803b04ba015c315813480af097402b40cb801600ec318863d1de61a5477c4041801600ec02080619c5a38a431586951c5d0106005803b00823b9c775862b0d2a3bba020c00b0076018431598eb002a11ec020813480c30a8400586130076018406580f51dc6062c40e877329360a0472080091d1d03d634a800a8197053c6d086cd1dea3b7427594ad02ea0d7c76940618082015e02b82811d0d015e34a82811d1d002e0a7803b0c26387476486311d8218ac762800b1c7262b435c870f1d6e015c75e954b0ccd015e07d86cd008b4e34a56400b829e3b24762800b1cf21c4c366870f01320b6c021d5ab007258c4bc6400b829e1b34020800904ba3af471c82a10015010602e93e080771ae4387803b09de13d4333403b808a032c01d814f0bd2053c140803f84fa3a4201dc0cb008200fc022804302ae0a9c237803b00ae08f498f4057860211bc226814f0e261c3c16980570ece03d438886cd0e1e07c44e895ab0466018a02bc30108de113440d806100ae3aac756928307ea61ec75984351d5e07fc27580970bf2090c75a4061889a3a0c740987b25063a1474480971359) (ReplayFast.packedGroup 6 0x3fc461f80571885099e37588dd2a560cdc36b86ed114e204444e87eb114a21f444f87f70ce60d6c1e098cb18865f8c47b8ba506a219dc61f82670566635a0eac6d711ba1bb444f81d501ea307a0ead8a31142075c46e89b70dd6018c14f839703a90a7e37583cb06b60f0436b86ed1e6a227c1858c3083ab1bac1e5835b111619cc327829f03aa095417498670f310ba61e5835b078230c41d0879905674f149d9829324a107561e583c1228a24c40ea429f8dae1bb444f886d0dd60f2c1ad83c11182222c12489311862308caa3860b07420c6434f84a722fe4e2c80f428584aa2cfa111c54d002907e61e58062839f1d140e5c5ab072a0a720e0c809100e214491d96850b05051637f85b11a1a22b43529756827b069414c855b0c6619ac08f85ff30c102960d485a50532029493b821316f2291a094c39700c5049e0488aca816319d42d381c08057479c8f1857f220900460588011005617ac2f78be0816302c409e8014816302c40e5801100564eb410d819321b2049c37281d903f23d5c3a3844d05d2172c2b980ef07761e7c8158222802304a409e81450022001c0e593ad002a3d5c8158325024e07e40c98222828b04a409e80b10dca13d42f585ef27e62f2c2618bba825304a409ec011000e02c40e58f570e8e13a4a7d832508e6049c20a81f9275a057c00c818909720bb2094cf570ca2072cb5b85cd0b961e7c0af821b13fa2d92093c0b11eae049c201813d2d6d02c69d681450162073c108801102be001c372874709d2382c015801d058610f486c8285005e05cc0a9821b01de0eec19294fb03f20064380834d28e23df41578539215e04a20e7c01101621d1c274828502be04c40e7867725265ada080c3190201073e00c81310a06001c0e7869d1112473434e888910da1c0412989f10d3630fa0e7c1cf17422f54bbb8bb4839f1c0444640b1850a07e47ab80070022005414f80b10f3e51cc81592a305e102c614f8f57039e4a8c2788f570dca1d1cb5b80b10e6d073e00a829f275a523c0fc828502be1b9415982f1263a5d2c0e742b3802a0a1414f93ad291e07e418082f0853f0a147ab86e521b20ba409885cb027a0ac4951802b0f3e0eec65e40b181620ac2142d3ad000e510a0fcc01104b90406bb492f680773d142bf8f9a802300ec00885eb0bde562c5f0403b820200447ab873f027a00ecb5b413d8e8e0092080c1010262004402e826102be1b9415941319f3211e400a41018022057c372804f05660982008c011021a004429a8007065500465a6801105de1b9416881011796057c2e681f882034eb4003821b06b1004600887150e320b4c2d485a7169a17bc86c81010262172cb5b92ad05d104c607789fd2f0500463a3800b169a057c3728be10b9a172c4e880d91eae4eb400387470dd6177c0e58175063a3f2418d801509d20aa438b831f2246421cab28465031e0624a1984b9026215e40088849103643744f990aa826362bca1984b9062e0d342bc81311092206c86e830c8263161414f90dd027a04c41fd828510390c7e3a384e9275a0c7c3a384e90a26064c4fd431f8b96057c3728747294e02e400e8e0b2526017a18ec38f1e910c6e2268e71169a2f842e58f57000e1b947e482b106365594111431b969a1b942268be10b960ac47ab80071f9239c4178c4492866554488984510a410bbe38a93d885db1c04b2e80d085d318d4b5b42d78d2a595a03acc3900ea4aec61c406fa6a64d54124806e8193057c00c400b80160322166c00b28c9090600582408587002c92f412d801604b215bc00b09b50ace0058a928563002c27342a9801610ba153c00b27710a760059410852f002cc8b42818016369a136c00b2841099600589248487002ca43423d80164f7a119c00b07ad081e00596ba83f7002cc6041df801662320ecc00b2ffd073e00598bc839b002c92941c780165fda0e1c00b29e107060058a3a836b002c82941ab80160b320c8c00b07d1063600584088317002c960418780161c6a0c2c44309e25c4a0c1c03926b652d4376416b8b4600620a7cd8b002902c600592a1289e1034957837b0889021600597dc80c3157c00a401980320214058801500c2053c157855f0422358a0a7c019010a2b7c15780b10283159c00a4019800e0062058c0190162001c0428c3b2f62070a058c019000e021400c8d5b1ac6152c15840858162305400c81cf010a02c40a0812b1755050600c81cf010a0e8405893eb029a053c33b8141119230a20a7c31d2cdd05060588c7a819703d418c89aa816300640e794bf0109028e2b6801480a30e742444041863246ca00cc00b00c2028c05881b5072e19cc00c89b7033e3364c8b86ed010a229443e831919522e9402880cb0bfe19dc47b8cfb24e20102058c00b0032067c66c806127ce19dc05883970ce6645c04282ef0196002c00c867300c2067c1cb9917010a0bbc66c93e70cee62ec0a088c918f5050600c8cd90dda229c40893772f7e325a065c00b0ce6018400c819f072e645c04280a31aca232467d8907187502c603180a391ba006202bd35b113e1fdc47b805706d9006663e8255003236f405184192e7231f2051cc7d003236f405186ff0e0a1fa41a186b1280a10746ea4019829e22240a086ff00c20064058867517c6505c12485030d2e055c1498917025e056463e40b18282)) (q (ReplayFast.packedGroup 6 0x31142354073833604d422f819b008627c432780a110da222412e8111153a0c5c189869d2426023ca148072826b117c014867902690446327804305f501ce003819b022201cc23f80431b3e10aa039d3a32b024ebc039942e82234e8cac093af284a0444039848082234ebca1293a308ee288c088848088ef4ebc225986322d911c620683731fae550209ac135067111ae0428102826b04d41be4463867204ec18e4461a80e426a096c32d0259117e10e8217000e0cd2047c08f079d11561d3825107050ffe12a80a500850c36be28d350a450996853857f21a506661ff83630b5e0da2081c057075a115408180290149040e02b83ad0e06029418688ad25ca117c3a2826502d60e9c00981992a9216b439d83a90732040a22fc057075a1156ac488092b520eba226c44d0a1501de2268076802b115400a445988b2005222ec45d0029116e22f801488a7142400a445188a20052227c461002911262a98014888f15f42ee44458afa14da221c57d0bb100662cc8018887f166c00c44398b3a006221bc59f003110d624a80188843126400c41af835e006220bc49b00310ff6248801887bf171c00c43c58b2600621dec58b003106c60d88018835306a400c43b78a6600621a9c5a500310cb62d08018833b024c0ce416daf0205b2187c64b0a85096e47c825a804719cc0114163af02058a16bc3df1ea90a9e339828c84c70e44210425b871e4b6a103d3c31659057e3e786d082071c0ca1a4057814a057c02b801911f2040c0cd415f814a015c00c8701024723e40cd830f0159040e20b991480af057c1a98056814b098c052830d0ce60ce4103825b02060eb40a683af07260a9c091426386721bfc434888910f2066c36c85f70cf23dbc93582d70d31096e19c8207076e0d4c1d698d90751029610383fd014a0eb419c832d04b5081e1de801906721bfc45692e50ce6081c33c819b04c652ba1dec677040f00641038338876f0ce433b86792e4a066a196c08514390a16b0583a682074f2c1c783390dfe19cc02b8869054e22fc08183ae84c7120cb4483e684b705341d742079ef20f9a091c123018906b628383ce824706b41f340218d0a1ba40104103acde0ea202bc123159619cc1c79021014a531414c81033222098c02b4103876e040c04c82990ce61b1c2ff8547033623cc12d8499002a19ac27a92ac824719cc091828d014a081a091c24911f2066c4f8887110da2224142812304d202340528677076e2aec34c83191ad10a1647c82990d8e623c44a835b0c9e3b5a103c2850ce60a341248299076e0e3c13486330cee126c51095e9002a0cb46c993b7014e33e408294a7145a081c313863908f50cb619683bc850b092436385ff0a8e066c1cc933705090ef6339828d05320e3c31999110046098c3a681c30b1a0e1cbe2832a876f0f3c1db83d707b204ec1de948506e10ef60af83bd0a960f12028c051063d10ce3629458886311dc9078014868303141a0990512190d561aa8014885f0ccc198834c830728c40c1442ba2b644b430c915e8853010cb48426d8cea09b2211c7a70671108619f8b5e850b0ce418e84191e760d7a01cc0390509107e01c98e882af00e40ab432980720ca220dc03925a9028601c80a0826f00e409b41e180720782036c03900d902de01c80b682ab00e40aa413f807204fa0cdc0390335106601c8ea2882f00e4916441380724c3a207c03924f9103601c98f8881300e4c1144058072355a1ffc0392dd50ff601c898687f700e453543f7807229f21f9c0391b990fc601c8cde87d700e469443e9807237aa1f3c03918e90f7601c8d0087b300e46d843d7807233221eac03917d10f3e01c8c5e878b00e46dc43bf807235321dec0391b810ede01c8b7c876b00e45ca43b180722caa1d7c03918810eb601c8c2e875300e460d43a7807231aa1cfc039195d0e5601c8cd4870700e45f94381807230021bfc03917ad0df601c8c0686eb00e46754373807235c21b8c0391b890dbe01c8d3a86d300e46f943638072380a1b0c03919e50d7e01c8de286a300e468b434f80722f221a6c03919390cee01c8d20867300e4645433780722efa193c03916d50c7e01c8b60863b00e45cd431b80722fe218bc03917610c3601c8b3e861700e45c8430780722d42178c039170d0bb61bf967e85d3573400c42d9863232c20dcce7124e606e2125d6b326a6092a169c31306322f52149c3191769099e2ff809501b203a414d8d1c84c70e3c1908aeb148e06bc1c341d78ce617fc149981f0d120c1a0cfc5ff012a036407482931a39060e850801480af19cc169826305b100e6174818303ae099c0cf800b007219cc14688dd136e0bb46a7935b113e214402b80a506960064241948b0b72352202bc183136e23741768ca30072015a176c18303ae099c01c8673051a26dcb188ccb0dae1bb4453881105da3fc468c42ed99961b5c052842900310ba60c1826711ba00e44db82af198236cc9ad87f30cf2229c33b8daf102223247f88d128307075c13380390ce60a341b480a500321c04174936303050ba620e86a2856719d42698fb309990a7e33a838f053200b46bd419d8342069405a83970cea25d410f819c84cf23741a741d58b2e0062094cc911dc9015e46e81d70dd604a446e86d70dd6018c3768673113e229c436881103aa54ac133824913e2) (q (ReplayFast.packedGroup 6 0xd0a02bc057005300a40314069a6360fc202bc0690e02023c02b88f90b12066a047c351075a01a4c5c8845067614ac047835d0e86002c050853a811f0cec03483510ce61c0420e808f11065edc0cd4069819219cc0348091071e0a640e888b11ce901a60648351075a0d74034818b06a602841d24069875a09541ee957d00d10516b348412816715fc88340a79af608d477f408d830a146a016c01d005a06bc1d9838f1a8500b601686c7003a5314c888aea805b0074045838f0ce60a642a382d515960c841ed823307c2058c0b585770c9e529cb65402386d2152c1af401d816e008c00e97c501160a64339828d071e029ca628d9304920154016918d145a00cca7e825b036202340cd40a78046007469a839901160a64479933500ae1b1c04484c10cee051445d835f06c23b6c1b840238aaa007604581690cfe197c00e98c5021a63141c780230655007614c993f067a0cfc33f816909f60e3c1c38673051a029c06b81af003a02cc0d9401d817200744f340d7853264fc19f867f02d213ec1c783870ce6058cc429269086a364a053c299327e0cfc1c7838702d2035c0539885082e28b20afc16b086a13320a2c31d060e1004193413d8dfe0d8a09ac6ff2eb9047e231835e8223409c88481bd211d038e128833681ab44f4069c44f1e9902fe7d6857f1f5d02a62278f8681430c7c09d833a8107017c0508083075e0f7404cc3ff1219020e1a985a90106028405485c500be02642098701073a0d9c1ff842281331c0438288110e321c5404c83cd06de0ce4188848906f902a6041805f06a60cec157835f073a0262050c5a906a61c040508083015258bc6b440a98e02178a050c0a10b520d4c38088ad25ca020c2d580bf2916128406a80a9095201b2054c5a906a61c0444a88ad25ca020c05080bf2916120c3af84a101a619dc054868d0d16295206ac1ad0189034e38a86670bea564205fc507017902861a987010e0a1fa402f85ab079e56841a840998a6255ac38088ad247614c435280988107028438585ad00261cec1cc85a906a61c0438a805f0e32020c05f85af1ad20d7424480c4817f0d4c380871500be1c641f383eb091201d2041c7010e0a1fa4456933f017e16bc6b48083068a0e041519254817f01d4aa0831a81532aec1fd40a18b5206641a940998e2a038c3938677316d025eb778374811f1074c8a405f8152028404b86710122090c3a281990b56023c0cb85c500bd025e04b80bf01aa034c1c882b5074a06dc04c812f03520d4c0ee40d381a603d444440d581420dd404b80bf04b20354b5940dd8042066a06ac0a1012e09643f4840f12b1034ea4c83d6817f028450e40438042010a05ac679033502c60f080748143022c10b8062812f022c031808b012e117c140867107aa0e0c0fa8316812f022c20d405f80be0d7c04583830122025c0cd86792eb6221c91d94190b720fca04bc097050202a204bc5ff074e017c1af8091017a16c438088ad2476025c24186670cee1c8436e8394812f022c1c1805f01221c0438287e906be02f42d880e30d665c12048c1a90121023e047805f051a0e440c3809701d60f2c05880bf012206ec1b283e3041e06441f783850ac21b1c33386870a0209cc0cc90d3236a476c885912502320b8c9c740978722125c27784f707c60b04ba6932d0261023e02f828d0162023a048c05f06a6024404b80d301ba037c070801f01420a045a3409187220d4c0c38091016a0354364838507120bf44e040d586a617b400c40b585020e441a9805f01d60f7c15c801881230e441a9818700be02c40488421014210e428092aa81630e4414d8389070e1b1cc8440918e9a023e1018b5680bf0e4414b8091016206a41a980bf030e02d406a84350842618c04b808f2e9a4cb4859805e81ab0d4c0d48391014210e4396887a816b0edc20b843881631c040458091033617dc21440a98116018a048c08b0042018a047c2c100661cb4174408d8e0249aa045c08b05420e440dd867311f2049c14c809103de193cac598c5011a4dcc1ad8001233a40a417382310ef23e340dc9251259601ec1dd815e8117022c042808f0342069405482ed001619cc00f97c10e560442054c5470116023c0d48197010a02a442988c10ce604f433f84830cee53041af82af2cde0e52054d2dd0116015c197808f010a5a74339801f02fe2b2a047c3911a86022c0428215011e007c1c88a2b1a6a1b1c1bd83c90981023e102808b81160d4c0d483910532035415b8387012e108425b874c8117022c05486ff072219cc14c94fd051a0e1c0ab86c70732131c02b8467011d02a60458197015206641f48f5f2a764f2c0cd40a98116065c37f80b10cfe19dc05440b18116065c1cc814481535e24456408b81520d4c045874d056d022e05883f70722084c04540a98e0202a405883910ce60a64a7e8387065e0e640b6842306e60924b529254815302d405881a103520a642ff867302c6644433680a913ce1cfc56540b1816a0dc40cd85f706c60fdc058811f111221b420c8608823f0a6413186730d2e5f2c33b83090223047c2e840b5853219cc05a85ab048625d43a68233040d02c62838362814306a41a9843e811f0d8c6b4840106e901ce253949b26de4b22021c0730162066c22f8c450336010c18b89f1062621d43e38329050501ce039819b08be) (ReplayFast.packedGroup 6 0x4b49468f8908b247bc318800108b64794a09852e826f13fc349412d8ca24802091c1270245028e0a080a30179049e0ba8127211e4d7c868817b26a23e22093c17d02f23e249e690d08247001c4cb9850823f00c45168295327d046e003838f145a4882071c007045e054206acf5d08b2456a064c00704ba5e34117832501a902fe003825d2f1a08bc1928e7a816302f40628139320502b605680b5017e001c15780bd296602c205fc0c901c602fc0058c111eae192c05d8cd2817f001c00580b50192038c3a082af017a02fc2748c69063256a495f825f1012141c6128c552afa001c12480892129040e0058007071e1d0437282990ce6201448840e3815a02d406ec449017903266368cd7017f001cae482ae816b002c00880b5016f31b4005801119ae001c00582af06320cc40088fc304aa03d44a083770fca22246f088710d3e5ec422e8610815b002c05b80bd002202b46e740b7800e02d405b82af257e002c2298f570c96318c05d80d0816f001c15794712b524afc38086a91012140c283886d1b661824338816c816b001c37f9471055d02c600386ff055e30443ab87052eba4b7440887b711d64bcc5db83d319260e641848299023502b600382af199a10046314007800e002a052c6c9087102861998331193d0266544826b02c1025e0058277036a1b14b2a408f817e3d1a045d21f0afe4442043c1a9147902161c8971d0ce6049c14c8acb29de05fc1c3406f84ee09d407493d080db0004a308541219d01a60688cdb02ba37b2031d12523365184143405f8e3e46d202bcf311f0e0304028c54501a1010e7b8845b235900e62059924805b11245e74029977a10046014023a5760312010c78d02850076455801381d2219a005c00b074e00741f38057143a002e01c80870026002c05081448017002c00980390e0a1fa401080bd076a27341ba40218072002c43488bf003a00840e88299054e19cc05b802302ae573c6f383f3061616c409d8a270059008601080130835002e00e838d00421bfc380802906fa010c00540298dfe00e400e81d1023e0e92010c08700720074150802105e20cec22a838d062600a437f8701011e0d7c1ec80438e8a05ac14e402980425bbc1ca4021810e00841f580210072007418583f102764a5c06e80288043004c043801d0086152c1ae837500424a5c0cd40438026152c09e80968027007400983930086007400980510e961c040964051803a117c1ff81588027014400e821d0025014600e805106be0da402bc551043a01b2028c6ff003a117c0ac931b01c5010e136800a807300740b48099003a00e4042808b082500e602f8039003a117c2068043069e5bbc1a64043aabe106a01cc40d02a900a60c2806907cd007600e802906fe015c0378327055e00e41b986ff082100e61bf807508221c04064854b1ad100a602b806f003a10141cf931b0ce61bfc380870306e60f74005843502d60d2c0e1401d80c600e402b806f003a19cc2068029063a1024028402980ae00e400e840d014a00a409d88b3108e1c143f4991930aa1acc29d83508053015c01c801d081a1c143f480a5027622cc42387b72c1e00a420a8d5d027100a63f4801d00de00a42a580b0807301bc05680390e0203245c6403980de02b4382881100724dec1d840398016048c056806f00ae1c143f48039008502b602b80a5027608acb7a8415257604ec00586710e0210d40b581c509a9029605280b50492040c00580ad08a9040e05a80a5003a115205ac31900ae0e54b2496b2814b0cec18c98c90729015e037810300ad020e222843480df017c052806f01060d7c15784010729020e052842f026e01bc7eb8083016a04fc6568336827f3f5c05a840108e20df205ac39f06e60dfc09f83bf0dba061c05a88ba827f1c0c20e96f8810701bc7eb81370e060294041839f06e61b7438288bb0ffe19dc33c94492ebe066a041c06f1fae29dc09b406f814a002c09b8703115a1c1499f87e9010604fc037837e827f04dcaaf80a4810704dc05287030e0a1fa444a87d90016020cb51818b051253840cb8191027e1c0c38287e9115a4cfc037800a83232f14919812f1b8e0cda0c5c00b121a09241b580e2826f02940c58191069e002c1a68671026e5eb40db8434826f04dc0cd419180160e5c136841283170f741a6840106dd0296052805f0759061e36e8703115a22ec99f867706da0a2468340a5875e0ea41cd8703115a4cfc91a8289030e029400591c512e9061e1d783a90e060e6caa08316830b1bfc1b4416d882a057a0b1c1ff088502c61f5830b07e60da4781807480874d4c05083488053107c156401382da058c058804301921d0c014801307d6061c1f940b182c6032438087430052002c0c280fb016106160b6833502c603240148013030a0fac0648743030f0fe4185418586764b7c178416d82c600a4005816d01921d0c00581cd0e0202c20b6c743039505a60e7800a82c700a41f4806d0ac60fcc014c06d0ade154406487010e86002c0149669067603ec70683828053032438087430016117c19a82af039a1c14b608382801700a400540918a9601d2005c2850015015e0fc83ae8017002c0628029810e015a005c0290ce61d0c064800b0dd21a144bf85ff14a25eb421992d303f5002e3a180290016040c02b83331282066a047c6ad08c2)))) (q (q (ReplayFast.packedGroup 6 0x96e02496b90259037611180dc84b3096490884512419096601f80152415095e0b39898837b113c00a8f86825304a40de8cca84a30944228845b1eed09467ba8459238100ee01f844f00763e7a126d44f026101a60a881c3133a01a2122c13902bd022e0459222800f001c16c4235800e5d0a119c007061908be00389108023001c1a0400b8022002a116c5350015089e0038292844b001c9bc4221800e0b4a094c0070251039e00380e6843b5e140054219800e0c8a10bc28f0015085600382ba8427001c5e7420f800e5632105c30f0015081e003822e840b53e400541338016001c0994203800e5f0207bc0f7001507fe003956883fb115c00541fba8ce002a0fcc0072ec507de003834683eb001c9d441f1a486002a0f4c0071e5d0786003937283bb001cc274089800e02220e8c0071f81073e00393448397001c8a841c5800e34d20e1c0071a5507060038ca6837b001c64841bb800e36420dcc007044106de0038cb280d7001c03541b5800e2be20d9c00715c906c6003838a835f001c92841ad800e3df20d2c0071a4506860039860833761ac0054199800e55ba00fc007003d064600397c4831f5e5c005418bace6002a0c3d5670015061637e800a82ff4a34005417b800e22c20bcd27f001505b637a800a82d31bcc00541678e8e002a0b2c6ef0015058e373800a82c3001c651415f800e0aba0acc0071a95055e0038c3482ab001c5914151800e0f020a2c0070449050e003832a8283001c113413f800e2b8209ec007187d04b60038c42824f192c0054123800e302a08cc0070649045e37d800a822b1be40054113800e2e82088c00717a503ce0038caa813b001c6584093800e35ba048c0071ad501f6003835880f71cfc2254079800e0c9412e913c80eb3d5c0054045a97e0062012c0ad169100660128019008e001c2a596388033002c0128019008a425cb1392150c9601d42a585390f520342010c0070121006601682cf004a011400c802100f2001c0cb83990e3a0f040d4979518c501e600381f70e3a0bb40cb83990bbe152c03c8175078234d41e3836503520b7418085b102c656140e090a521be463c8d48c0b02ca5af411882190f2901e62b1811c804300840124019804a0064010c0070bbe1c74be299368033009400c811d0aae0bac08e4019800e06ec02280250bbe1c740ba83c11a6a0d9400c85b102c6429486f9115022a4e64a96854b00421e9200cc0070e3a0f041c885df06a607c451586c9003101d60039755055d01560038074808b001c022817506b200b2022c11d031e00b2012c0c5000e009437f804525e6302a022c00b000e00b41ac80552f62009410880410dfe1b7443481392a221fb495480452b21015600380250dfe01549798c3e80ab00940ae805480b3002c3a385a72f3e17ca02ac00718164fac60c4025800e002c0168359042201043a383990092009402a84e918322b645ce838f05520a6410481fc80ab001c01683590016084437f805918322b645ce80550cfd016602c989500cb04e4954402580920e840124059801608444648055ab8e18d2012c007004a00b41ac82110082088c03a40258016001c01683590e8e13a41558211008201d402a8059217600942a0918e80b3001c61f83b915b22e82012c00b217615148c384fd004a509494591850a7241fa02ac1890059012600396c32fc5011e00382af07423042020c0ad166900de338815e806b0cb42f9402d824e00dc8a4860d0016001c01693ad2402192c01b9149008200d402492028083001c01b8041229100d60169201006e452433b8257049a094c01a80930ce6637402a800100ca011c29791990cd201e4239846d31ca26f48f291ef0f9a044c1fa824480ab002c01692010c9609d2024d861236609ecb738000806f002c01693c900164eb401a8e07000e1cfc124812721a200dc08e80490a8201d45608f591615012609391ff28aa47bc2a280d10a4a2c2a01bd5f704ba00d44688261046e08ec01b91ff1f9a19cc5934037a332000486882a1024e07a42a084c10ce6639416387cd060a1e5c84e8166806b48040038037229200d4020c32500823df201ac00b006e00b49e48035233209e40008047800e452413d852f2b0e46ca01ac007054200dc8a4802d006a442411680470002019413d852f236601ec239846d24a201648f291ef05ee01241fa91d9048a1f3414540478016001c01b802d275a4f243398427071e54bc13a806f04ee476401890d101da329c2259932806f562c39f95f904ba01541058033045208dc11a9199006e001c005802d2b1657e439f8055006608d40008065046e4664114825d04160a8401a93ad221201ec239846d23ca47bc1fa8059008e09143e6828b30a5011e0239351211d016608c811721a201f484740378016001c150802d275a44240938f892dd246cc9b982c526fe409c8ec80f3006e0a2c9d3807680ab00b401a910900f2017402a80591f1247948138111211e03cc79f4035805a049c08e812d02460a841c7825522924b44130804f006a015402c8f89204e0444079809d270601da00cc019087213e43ad412d825a04ee9d6800a825b001c093838b30a500b60058007025a1b9c37c87090e1a04ec738813d2b2a002c003812d02761b9c37c87090e1a04f48a49467064a641401691b2827b06e412e413b8016) (q (ReplayFast.packedGroup 6 0x45438486c5005a001409d815125362c9c0758ea900d217848f3912509423d7c663407b807a0024c4f403d808600f40bc8117030a1c2438686bf010609c4c368237043e01eca8b947c810700f40bc870d022e1afc384804f00b6020c1308237043e12eca3e4083808600f402d95b5009e584403dc18500ce120c08b86bf02f21c24336405b822e1afc0bc8709008610c4c369863046e19b201ec04f00a611b423a84730e7e57e4130823b046e00f4384870b0e1a059c0b2824100b6020c266407780ee60aa02dd1f700cd00f6027805304c208dc239847508da041c98b803d0422016c38a87190b4e364a02dc05308ea013c083931708da11cc01e85df04c208dc11c8229005a57e439f8225054204ec0d599310be6647403793ff0b5a016c077844705ba01ec1b2838f258e2bbc1e28d47184248ac226883f26664df48cf8695232501ee02182a1000a04ec0a880731ebe06ca039c07b23ad016e112813b01da13e4280811b184201ca01ec261046e08ec01695f90e7e0894150813b007a03b407581c5023605cc02d81ab00de019c00a8483184204a403dd01f23aa64e4866405b827603b40218715228500f61308237047600f4c52805b097a51f203bd08b0a720694140405b8e2a04ec021806709064a6a01ec1150d82098411b82390e7e092409d81ab00de019c241805b1842075403b8151025246ac01e91da80ef01bc002838f258e2bbc0cb83992f2a01546618f5918ad01ce0a8812923bd01be33a84d680a7010c037805300e2003a029c0530ca205e2037c0430ca20614045404382c605fc093811502ce010c0fa81dd00a600b4047943103790026037986700e601dc0b1811500123bfa03bc2752dce6372039c1e103ea4ed2037d8670876058c08a87090e1a0fb4053405383ea0a22002c053000a04ec04f81a1023207841019603000201bc13580bb183901be644809319e25b5c33f81b280a701bc02980718ca20612029c0b100a60012037c00502c604540b380b100a70774229802c800b0014021c16302fe049c08a800782ce003a002c13b000a322404983191d724aea002c13b000a05e4386870900ee07bc000980704d6010a002c13b00a60004135804300de001403b8053000209ac00380e901b229740518249060a0bfc0388073011a25d40db40738276066c60e80d7014256f2038c077027609ac06f85030296098408f8c1d3066327a037c00500a6001c076846d00f62972002c00500a7001c18080ed00a604ec8d58275047e00c413c8077327e112c03799350381014e0038275060604ecc6e8206800f09dc09d800104d6001c021c071183a0ddc04e4005827600041358ce104460012003ca5d000e04eca048137005a06f40a5826100ee08dc11d86732285001e52e9807000209ac07880a3000e3dc4021846908ca1cfc01691ad09c2112c03b82a109fa13dc8da91b10bc2556409080730afe05d40be901521fa014c842404384e6010c278941e800f04ec00340a3800202bc078408d827600b40e5851b1b3a027ca04827700020234234847501e2028c057c0c10c3244ba051cc890196024a046c13b0396146c04f8d9d00ee09dca049807313e013cc6e826080ef04ec12e978d01c5019e09d808d00ce55c46ce8fb700ee47e2033c13b001e027c00a808d014600b407e84dd015e019c0598d87015200748fe40b3a40e47e432c865f0cc60b1a033c13b001e027c05180b300020b840338013240e47e433198f12336476c11887cb2216381c86981e706263f42059c13b0166004c18192068167027c13b40af805a04ec0468695014746c471991b4811b0054007809f027614fc068803d1d7246c4046802d09de42ca046c0550bc237b433c888c807b005429f80a2802b003c8d78015005a36747db803d23da01de0878b6e807b47cc09d957123e2027c0468d9d281247d4172945308ea11bc03b94691f0e478407c803d0b6e16d46dd409f824e05fa046c09f1b3a04eca0491f505ca47cc03bc4e51f6e11d423794691f0e478407c84a52046041401e81e5220e07240a2403d807a093c3b381f902ea01da00ad1af001e04ec07e869523e647d4093902b19f202a400091f109be178404f8313011a00548f6408d8cc663c48cb91d703d64bd200ac4830946128481191e129760724059835323da128c250902323c255e405781c90872101c216400f811a003c8c58014813f0c640ac4015811a027c28d802d001e005401f91e1235a4a8c34a8282813f0234738813b013e0a3406e80150216509c016428da5423282085ce71002a114401691e923ce46b408592810a7e148c10984ef05de528206ed1af01ba028e18c8054813f041cc8d408d811a022e045802d013e0d52045d8a10a36022c25884c501ba028c32891fb205247cc5b98f8c811b058c08a870b0e1205fc1468629011a00b4139844f191d0a360b181150e1a1c2409d808b288206f40168b552926146c26282db051a3e1c29e91ae851b11647c58f71051714fc1094289821249cc73881fe850f19ac33787090d7e045201cc0392aa90a1610985b304690a0e01f91ea8153004ca8e409f811e005404f80a8811f00fc2278f848117022c7c3845b23c1022e22884591f0900ee01d808b08b6023a140c15f015a2e249f58b8484e700b42278f7084db09b422780151f2109b67c984592421) (ReplayFast.packedGroup 6 0x473c2a08ce100aa31dc16f8bfa801304640b1816d02ce01d4281810f0012037c0748d9d04ba251c0088035040e5e348a040358dfe00e42f140098002064c017816302da059c0048441216600d4c338637259a54a201cc2850b665bf402a403584ba04647b6400980ea058c23e800902c605b431f818d0e12619c98e801b0c0610b4258866c805f058c0b68167005e597c0bb84f509e2025c321402f82c600040b6816702321f74017803508a608d201ac075023200bc0228206805f47442278f7e805b049c3148357026100ae2838156804f4aec020401d8002059c2f981930499005e03e8000802713340ec82b2801f1c343849867014e0bd49ae822e8013190c3439450800f0c4c11340058a0e303a000c0070a06001437f95970086001c2818001000a1bfc33c82212a21001e000800902c605fc09381150232001a004c0090002004c08c800e802701c4004c0050012005c0068012802f000412e811900fe084c899400d82ce16b42dc8034801300b400680090027000412e8012802b6254a0a81ac8027000408c80051ebe08848998253175d00360008119015600342259309313e11b452e400d89fe13f409d81c50002001412e81e3312a06b4c8283a10bc2476a004c00104ba04642f09905228e0a2c899400384da646c12c40018012000c006800101d607d40b995f914b90006009800d1c0e000c0048043027600040b78171005e049407481e10896439434980268003004c00680030012010c09d801d002a07840d08173005e112c00b80012766056c0d94017801a00540f095f902e5005600e8013001a000c00480430276297400a844b004e57e400b8692804f00040ed80a303650076009800d1c0e000c004838f070a1b24361812502e64f040f081df14b9004e0068e07027607140c895e502a2273c963400d8006010c004813b001a0714a1682d70002005422580a300ae034413f9934801b010c09d800d002607a409d8043001a004c05486730072068433b8003001200040028195025e00740348a5d03b6092402481c10c8e22fcae7401d90e663140e981b68027003409d80430342000c004800102ce066c08a86c30a8e004c0ca819b000600245ef8a5c8027004c40188b514b9004e09d81b103b50036006804330c6004c03582868027003402180130896000c00480158e7e2972009c00d0006014c07080db01d610f40098145028206540a3814931ba00ca009c4fd09e207d40b38187078617cc38a85a9037206546fa80c6801b000c00480010086004c0068015003a015a00ac02701d6036c006800900860054001813b09e613e4098802b2b5e051404381a906a60292015c38f02ce03ec08a86c3327e0e1401e802b031500f6004804a804f0034004804300a600541c7971d000604ec013816701f60454361993f070a0a440f685f901de04c401e8447077a062c025c2bd14b900f612b802b92aa629a013c00d0012010c0008013000604ec02b93f5003b0014078827f00bd00360048043002a00040018005027607840fa810d144664fc361811502ce176c02b827d03c60b140fa81e10012000402180050276288c013993f0d921b0c19e81150e121c2c0b381ff0bb609840ef908b11a2085404c40038086002409d800303c207d40d081090406288c00693cd003a0054c9f86c3067a0454c3681fe803b0034001810900a607d4021942508da09c40bc805b03fd005600080050276004c0e081b300da16b47af4013a19a299c02891d6801b4d3c02980030212503402581e103ea06bc16482cb001a004c00a8117003a54c40a2401d80a6000c00a811708da04ec084940d009607840fa81af05920b2c00680130406010c0d08a2300120004150956d005a3e541c380690bc2018a00ac003008604ec0d081e103ea042451181a6802708440c380b8801b04ec009844702ce07ec19696448007014c004813b007a073c03d847508e600540b381150d861afc00181870b4e19d407b8c8d250a4f349a881f3099a0afc7e684f9048e60fc22383fd0065000e00a81670bbe014c03d8475005a11cc236803d054204ec00e991d05de0b44c9885f3020e000c015800d279a01ca006c02d00a60024000800500ce22ac9158c21089a003441e406780120004021800502760a440d9804904aa258a015c1c529b5003600683a30756058200ed40d01fe012c10880b8802b014c03d8475005a11cc236813b003a01bc03380150906020c07f804b01723e54045802b2b5e0d4c21c402b8906001437f843700560994250807681174d3c041c05300f601bc236847508e600f40cc82d100ce120c6108015008604ec0418cf915d2033407583970289020e00286ff218601de2a292bb18ad01be029807b08e611d401e807705de01ba03bc05300f654c423a847308da00f4004800100864d3c03b8083298a00b409d808b2b5e00da045c13b02a200140f180690bc209ec8da4083808604ec0dd8ae880ef19d4021813b1dfe045435f8077036e0b1a03bceff034e045200ec05300f611d4016847308da00f40218009000a04ec36086c5022a1c24385870d1dfe0b6c07f804b01061334a98866301160544046801d30ee01da00ec13b02a2001400e982b00d2422c2f08539224a0092046c1c702a5022e3648218810700f4029807b08ea11cc23680090086531403384830d82))) (q (ReplayFast.packedGroup 6 0x412e86ff00ea565c00a86770025001601186ff0bbe001c4348809005624d400240078046000412486ff00ea001c9358024802b01d412d80230002092499b8024800f000439f825d0bbe008c03a838f000e114c00c823303ba350c1bc8546800f000412e838f0e7e01d400b8007033a000c00a40178006000412e829f002b000412e80750342004a008d3eb02ba048a003d2d1000e013c02e80030305001e00f803314ca098c0c881c5139d000601186ff00ea001c0b3820502c60004008802d04b6005c4ff801502ae2b6407d8112802b008c1028163002e01d412d81670742009c60980fb312a005200bcc19074204f2006c15d027a0344a0a81010a06003200ac9f10bee0a92000c011000e08140b1802300ea00040d981c101ea17dc1f2400180220e6400b8007040a1b0c0b18015327e0ee414880011eda04340a140158022005c003820502c6046400a80011eda09d400d8031085a060a00ac017023208140b1802300023db40fe80ab002a03541d081ac8023001c10286bf02c601d400e81cf0022454c0d19165230209ec8df81f503c20684ca282f30981004600b820502c601d416b8010803b005c10281630232004600094771f2d001e01a802f003a008c00386dd00ea22ec33b867900220092017c01d005e01d41cc808504b5007601180070232007473981ad02260c4c8a0401d800e008ca99840125ba06b4b594007803a0464c4a800722810076011801d005e1bfc0e89597297e001600280c4805f00bc0628035a97e008a017c023297e00bc189830900ea008c37f8869101222fc07394c504b658dc012402f80461bfc9868035005e07dcb7e81ac806b01d401186ff02ae009c92a402f80ea022412d815102f646fa011c075010204b418c8c1d00466324618402380ea0204011802f025a004c33b888c805f01d4040812d06321c0c61880bf00260e3c14c86730cee3b2c34c82f911124134117402380ea081c011402d808e31b2013d7ed18c100960018c89027a05346164023af1a07da00ec01d297e048c0a68c08803b19dc00e86790dfe4aec60c401d8dfe52fc0918c1111920c64c4a81f7024e0192009d8dd0ce60e3c14c80130cfd005612e989501a9004e16b8d7a8023531433f82690532080c3638b40801f0174b08400183260002004c1690001000e0008003006a002409387dd084a04c4318800f002a004c0088f75089e470a00ad185089e3d8a009c001001e002409387dd006a000c212802d04fe3e7434a8fa280230464937820f03ea276c0eb400f800200240938003007200d43ee803f08b63dec9378045045a053a001c0010022009401a8009024e05a40b180230016169c2f9800f002e086c0a8825b00060b0ca27400f8002002400880250046003c2d3803502d217cc2d6800b024e1f740b1801702a2005433a801309f20b34158801d04da105411581b4802b003c00581270192005409c8f090495003e0208255001d008e00880250012008c05680270e062d62011c12700c20d743818022804b00ec0bd81bb036e00941c7802e804b00040048035024e1f740128043007a0f44c82403d824e00f411a81391e024aa2021c0ad164900960008009006a049c3ee804302be010416f80248087049c189803d00c2641201dc0010012049c01a87dd02d2002c2d385f301f603242d6801500760c4c01ec25d0232034c03c403b8dfe00f401d80b4807b2c8402c8154807751c4c4b81128023000400481690486000403e8001007600240b481cd0422049c22980108077000401d800902d20734093803d080600d43ee820b008a032201ec001001205a400b8201041a090c0b18671125a06fa01dc0010012049c3ee8035026205a42d581632542133c0e482430586513c01d843e80730c6412240358012049c0878035030210941ab816301ca010a01ac001021e0024093816902c600d427880cf007208f4158403980020024aad81270a061f7401c804904ba00f422d8f4c80930004004803904ba049caad803509e2140c01e9431226d00f644981ac807300f400481270071010e0008009024e1f74aad8251007a00e61118212806b043c004812704de597c01a8209002d00d633885ff012a058c28b8d05033e099c0df402986a60ada007c00b016e02b4020815f148a2d62004c16302da1c340b38009005205ec0dd81b7001e00bec6282992d2a2742007c001005e00a400b807502a2058c0b6816702f6064c004800f301900be03a816302da059c01781c28053058c0b68009001e005c004816302da1c34384959304020834014402f834a152c0e0402982c617fc6bb400980ea0024014802f006a00e42ab8dce807300e42ab8bea80731bfcbae815e806b057c08e8abf08022c02017c075001200a40178563006a152c58540358dfe00d42a583a12a822a6201ac54b158100be010802982c605b40b3800900ea02f40628029027e03cc04d809080530314017802926f610044048b170fc259d2017cbbd026a33b2004c16302da059c03a8009018a08d401783d310121f8401a83430d5a5bf201ac167320900be07981110c3a0242004c00102c605b40b38075032600bc004847f08824fd40c48035000201d40b1816d02ce064c017800908fe010c22093f50071010e109854b007b0c640af4039823217848e9403580ea011408c8207218e) (q (ReplayFast.packedGroup 4 0x240068007024e000c05f978d24d63222001c00902320004001800b018a0f441298004800f004400380110272000c006800906325e345d99787089e003a008c0090232000c84a8ba7000a31b40958c1080130024006c6ff00250026006800900060c640c78f4b042d003600480010022049c0018c892baa21d443688111112566433b92f7073219fc4ec8c3080130004004800d18da107463080130e021c0c0b5823d1861004ea388002801b10540008011024e0034020841d0026000c18c82170e0200dc28192be8027004c001400d80020044093800303e2003420e8013981e317418c825f1846030c081400d83e2002c06280010012000c62a8319001a4c32008c0010ca204cc636822318ed003e48095fd0099001e00580610189000e0078007025a1bfc0af8001000604e4093813d2afe2842001c001000e04b40018127027a575446a8a10800700040018650800f001c001813c800f184c003800f80160314010815e800f001c18c8123001e0c6409e8313061209ac089985b1301001e007825b0632001a007c319025900363808028800b087418a93008003008ca5f800100ea0014062800d0732096c10286c302c6097439f993f046e003cc368182801b0014062820502c600041248023266e003460c4007802204f2002c023000a) (ReplayFast.packedGroup 0 0x810002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37815 : (runProg 6 (evenMask 217) (s37815,get4 s37815 0) p37815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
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
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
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
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 54] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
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
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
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
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h50 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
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
  have u52 := (R u56 (R u50 (R u20 Z2679 20) 50) 56)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u56 (R u50 Z2783 50) 56) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37815 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3606,(R Z6961 u28 28),(R u1 Z3 1)⟩,⟨(R u80 Z785 80),Z4483,(R (R Z7761 u28 28) u52 52),(R u80 Z785 80)⟩,⟨(R u1 Z1678 1),Z5296,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2547 121),Z5846,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3823,Z7104,(R Z190 u84 84)⟩,⟨(R u20 Z982 20),(R Z4735 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1870 u108 108),(R Z5398 u90 90),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2834 56),Z6370,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4048,Z7348,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1172 71),(R Z4867 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z5519,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6718,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4295 u90 90),(R Z7603 u52 52),(R u80 Z573 80)⟩,⟨Z1490,(R Z5013 u106 106),Z1490,Z1490⟩,⟨(R Z2316 u46 46),(R (R Z5663 u106 106) u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3385,Z6838,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R Z6993 u28 28),(R u65 Z25 65)⟩,⟨(R u80 Z805 80),(R Z4560 u106 106),(R Z7806 u52 52),(R u80 Z805 80)⟩,⟨Z1734,(R Z5328 u90 90),Z1734,Z1734⟩,⟨Z2640,Z5994,Z2640,Z2640⟩⟩,⟨⟨Z270,Z3860,Z7155,Z270⟩,⟨Z1076,(R (R Z4784 u90 90) u91 91),Z1076,Z1076⟩,⟨Z1925,(R Z5431 u91 91),Z1925,Z1925⟩,⟨(R u57 Z2938 57),(R Z6442 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4095,Z7492,(R u65 Z422 65)⟩,⟨Z1222,(R Z4922 u91 91),Z1222,Z1222⟩,⟨(R Z2080 u120 120),(R Z5549 u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3232 u64 64),Z6745,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z628,(R (R Z4336 u91 91) u107 107),Z7654,Z628⟩,⟨Z1560,(R Z5195 u90 90),Z1560,Z1560⟩,⟨(R u126 Z2377 126),Z5691,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,(R Z6861 u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,Z7026,(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R Z4596 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,(R Z5350 u90 90),Z1797,Z1797⟩,⟨Z2661,Z6098,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z303 7),Z3883,Z7235,(R u7 Z303 7)⟩,⟨Z1112,(R (R Z4804 u91 91) u107 107),Z1112,Z1112⟩,⟨Z1961,(R (R Z5454 u91 91) u106 106),Z1961,Z1961⟩,⟨(R u121 Z2956 121),Z6506,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z462,(R Z4216 u106 106),(R Z7520 u52 52),Z462⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4951 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u44 Z2196 44),Z5590,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3291 126),Z6767,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4382 u106 106),Z7705,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1601 u91 91),(R Z5221 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2423,Z5736,Z2423,Z2423⟩,⟨Z3505,Z6892,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,Z7063,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4648,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u44 Z1836 44),(R Z5372 u90 90),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u117 Z2758 117),(R Z6194 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z326 71),Z3996,Z7308,(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),Z4831,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R (R Z5480 u91 91) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),(R Z6622 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,(R Z4260 u90 90),(R Z7568 u28 28),Z514⟩,⟨(R (R Z1445 u84 84) u91 91),Z4977,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u44 Z2254 44),(R Z5624 u107 107),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3337,(R Z6808 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),(R Z4431 u106 106),(R Z7741 u28 28),(R u7 Z716 7)⟩,⟨Z1641,Z5250,Z1641,Z1641⟩,⟨(R u44 Z2459 44),(R Z5782 u106 106),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3564,Z6916,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,Z6973,(R u1 Z13 1)⟩,⟨(R u80 Z791 80),Z4512,(R (R Z7768 u28 28) u52 52),(R u80 Z791 80)⟩,⟨(R u65 Z1695 65),(R (R Z5313 u90 90) u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R Z5915 u28 28),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3827,(R Z7126 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z4746,Z1023,Z1023⟩,⟨(R Z1894 u53 53),(R Z5411 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2864 117),Z6390,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4064 u91 91),(R Z7357 u28 28),(R u71 Z366 71)⟩,⟨Z1182,(R Z4874 u107 107),Z1182,Z1182⟩,⟨(R u56 Z2047 56),Z5524,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3201 126),Z6724,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4311 u90 90),Z7615,(R u80 Z578 80)⟩,⟨(R Z1498 u125 125),(R Z5020 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2323,(R Z5670 u106 106),Z2323,Z2323⟩,⟨Z3412,(R Z6843 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R (R Z6999 u28 28) u52 52),(R u65 Z29 65)⟩,⟨Z811,(R Z4570 u106 106),(R Z7817 u52 52),Z811⟩,⟨(R Z1761 u114 114),(R Z5332 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2645,Z6010,Z2645,Z2645⟩⟩,⟨⟨Z287,Z3866,Z7202,Z287⟩,⟨Z1088,(R Z4788 u90 90),Z1088,Z1088⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5435 u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2942 57),(R Z6455 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4116,Z7496,(R u65 Z430 65)⟩,⟨(R Z1232 u120 120),Z4932,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2086 57),(R Z5557 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3245,Z6750,Z3245,Z3245⟩⟩,⟨⟨Z635,(R Z4343 u91 91),Z7679,Z635⟩,⟨Z1566,(R (R Z5199 u90 90) u107 107),Z1566,Z1566⟩,⟨(R u126 Z2390 126),(R (R Z5708 u106 106) u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3447,Z6866,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3725,Z7035,(R u1 Z45 1)⟩,⟨Z864,(R Z4615 u107 107),Z864,Z864⟩,⟨(R Z1816 u107 107),(R (R Z5354 u90 90) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2665,Z6118,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z308 7),Z3947,Z7245,(R u7 Z308 7)⟩,⟨Z1116,(R Z4812 u91 91),Z1116,Z1116⟩,⟨Z1968,(R Z5462 u91 91),Z1968,Z1968⟩,⟨(R u121 Z2963 121),(R Z6526 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z477,Z4223,(R Z7526 u28 28),Z477⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4956 u91 91) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z5599 u107 107),Z2207,Z2207⟩,⟨(R u126 Z3303 126),Z6793,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4387 u107 107),(R Z7716 u52 52),(R u80 Z680 80)⟩,⟨(R Z1605 u91 91),Z5233,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2430,(R (R Z5754 u106 106) u107 107),Z2430,Z2430⟩,⟨Z3517,Z6896,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,Z7087,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z919 20),Z4667,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1850,(R (R Z5377 u90 90) u106 106),Z1850,Z1850⟩,⟨(R (R u117 Z2767 117) u125 125),Z6222,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4011 u106 106),Z7320,(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R Z4840 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R Z5489 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3055 121),Z6642,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z519,(R Z4271 u90 90),Z7583,Z519⟩,⟨Z1461,Z4983,Z1461,Z1461⟩,⟨(R u44 Z2258 44),Z5636,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3352,Z6813,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),Z4439,(R (R Z7746 u28 28) u52 52),(R u7 Z723 7)⟩,⟨(R u80 Z1646 80),Z5266,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2488,(R Z5797 u107 107),Z2488,Z2488⟩,⟨Z3570,Z6921,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R Z6980 u52 52),(R u1 Z17 1)⟩,⟨(R u80 Z797 80),Z4535,Z7777,(R u80 Z797 80)⟩,⟨(R u65 Z1703 65),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),Z5958,(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3831,(R Z7134 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z4769 u91 91),Z1051,Z1051⟩,⟨Z1902,(R Z5420 u91 91),Z1902,Z1902⟩,⟨Z2869,Z6406,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z370 71),Z4076,Z7372,(R u71 Z370 71)⟩,⟨(R u20 Z1193 20),Z4882,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2061,Z5531,Z2061,Z2061⟩,⟨(R u126 Z3205 126),Z6735,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z586,(R Z4319 u91 91),(R Z7632 u52 52),Z586⟩,⟨(R u126 Z1536 126),(R Z5027 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2334,(R Z5675 u107 107),Z2334,Z2334⟩,⟨Z3420,Z6849,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3671,Z7004,(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z4584 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z5339 u90 90),Z1765,Z1765⟩,⟨Z2649,Z6030,Z2649,Z2649⟩⟩,⟨⟨Z291,Z3875,(R Z7213 u52 52),Z291⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4792 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1951,(R Z5442 u91 91),Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z6471,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z450,(R Z4192 u90 90),(R Z7510 u52 52),Z450⟩,⟨(R u57 Z1239 57),(R Z4939 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),Z5567,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3255,(R Z6754 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z644,(R Z4364 u91 91),(R Z7691 u28 28),Z644⟩,⟨Z1581,(R Z5206 u90 90),Z1581,Z1581⟩,⟨Z2404,(R Z5715 u106 106),Z2404,Z2404⟩,⟨Z3454,(R Z6876 u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,Z7040,(R u65 Z65 65)⟩,⟨(R u20 Z875 20),(R Z4620 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u44 Z1820 44),(R Z5361 u90 90),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6142,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z3982,(R Z7252 u28 28),(R u7 Z317 7)⟩,⟨Z1123,(R Z4817 u107 107),Z1123,Z1123⟩,⟨Z1973,(R (R Z5466 u91 91) u106 106),Z1973,Z1973⟩,⟨(R u57 Z3019 57),(R Z6542 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4235,Z7531,(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1363 u28 28),(R Z4964 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2246 44),(R (R Z5608 u106 106) u107 107),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3319,Z6797,Z3319,Z3319⟩⟩,⟨⟨Z687,Z4403,(R Z7725 u52 52),Z687⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5239,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2443,(R Z5761 u106 106),Z2443,Z2443⟩,⟨Z3524,Z6903,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3780,(R Z7093 u52 52),Z141⟩,⟨(R (R Z964 u84 84) u91 91),Z4672,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1857,(R (R Z5383 u90 90) u107 107),Z1857,Z1857⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6255 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z334,Z4018,(R Z7333 u28 28),Z334⟩,⟨(R u7 Z1149 7),Z4848,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z5502 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3106,(R Z6666 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4278 u90 90) u107 107),(R Z7589 u28 28),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1471 u30 30),(R Z4992 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2262 44),Z5652,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3372,(R Z6829 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4451,(R Z7751 u28 28),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u80 Z1652 80),(R Z5272 u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2500 80),(R Z5810 u107 107),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3577,Z6926,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z6987,(R u65 Z21 65)⟩,⟨(R u80 Z801 80),(R (R Z4554 u106 106) u107 107),Z7798,(R u80 Z801 80)⟩,⟨(R u50 Z1724 50),(R (R Z5322 u90 90) u91 91),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2632,Z5974,Z2632,Z2632⟩⟩,⟨⟨Z247,Z3837,Z7145,Z247⟩,⟨(R u117 Z1058 117),(R Z4775 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),(R Z5424 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6418,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4086 u107 107),Z7396,(R u1 Z398 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z4896,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2074,Z5541,Z2074,Z2074⟩,⟨(R u126 Z3209 126),Z6739,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z609,(R (R Z4331 u91 91) u106 106),(R Z7647 u28 28),Z609⟩,⟨Z1553,Z5050,Z1553,Z1553⟩,⟨(R Z2344 u125 125),Z5682,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,Z6856,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R Z7020 u52 52),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R Z4591 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R (R Z5343 u90 90) u107 107),Z1790,Z1790⟩,⟨Z2656,Z6058,Z2656,Z2656⟩⟩,⟨⟨Z295,Z3879,Z7220,Z295⟩,⟨Z1105,(R Z4799 u91 91),Z1105,Z1105⟩,⟨Z1956,(R Z5446 u91 91),Z1956,Z1956⟩,⟨(R u121 Z2951 121),(R Z6495 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z458,Z4200,Z7515,Z458⟩,⟨(R u57 Z1250 57),(R Z4944 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u44 Z2151 44),Z5580,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3259 u125 125),Z6759,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z651,Z4371,(R Z7696 u28 28),Z651⟩,⟨Z1589,(R (R Z5213 u91 91) u107 107),Z1589,Z1589⟩,⟨Z2413,(R Z5723 u107 107),Z2413,Z2413⟩,⟨Z3498,Z6888,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,Z7044,(R u65 Z69 65)⟩,⟨(R u50 Z882 50),Z4643,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u44 Z1827 44),(R Z5365 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u117 Z2748 117),Z6166,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3988 u90 90),Z7258,(R u71 Z321 71)⟩,⟨Z1127,Z4825,Z1127,Z1127⟩,⟨Z1977,(R (R Z5473 u91 91) u107 107),Z1977,Z1977⟩,⟨(R u57 Z3029 57),(R Z6566 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z500,(R (R Z4254 u90 90) u91 91),Z7547,Z500⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z4969 u106 106),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2250 44),(R Z5616 u106 106),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3326,Z6801,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z692 80),Z4422,(R Z7736 u28 28),(R u80 Z692 80)⟩,⟨(R u80 Z1635 80),Z5246,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2451,(R Z5769 u106 106),Z2451,Z2451⟩,⟨Z3531,(R Z6907 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z182,Z3786,Z7099,Z182⟩,⟨(R Z969 u91 91),Z4707,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1866 u108 108),(R Z5390 u90 90),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2830 56),Z6358,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4030,Z7340,(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z4860 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z5512 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3120 u108 108),(R Z6710 u52 52),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4284 u90 90),(R Z7594 u28 28),(R u44 Z550 44)⟩,⟨Z1479,Z4997,Z1479,Z1479⟩,⟨(R u44 Z2267 44),Z5656,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3378,Z6833,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z746 71),Z4467,(R Z7756 u28 28),(R u71 Z746 71)⟩,⟨(R u1 Z1668 1),(R Z5283 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u50 Z2515 50) 57),Z5830,(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,⟨Z3593,Z6931,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,Z6965,(R u1 Z5 1)⟩,⟨(R u80 Z787 80),Z4484,(R Z7762 u28 28),(R u80 Z787 80)⟩,⟨(R u65 Z1689 65),Z5297,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z5852,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z191 u84 84),Z3824,(R Z7105 u52 52),(R Z191 u84 84)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4736 u91 91),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1871,(R Z5401 u90 90),Z1871,Z1871⟩,⟨(R Z2851 u53 53),Z6374,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z363 71),Z4055,Z7350,(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R Z4868 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z5521,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6719,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z574,(R Z4305 u90 90),Z7605,Z574⟩,⟨(R Z1495 u125 125),(R Z5014 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2318 u46 46),(R Z5664 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3386,(R Z6839 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R Z6994 u28 28),(R u65 Z26 65)⟩,⟨(R u80 Z806 80),(R Z4562 u106 106),Z7809,(R u80 Z806 80)⟩,⟨Z1751,(R Z5329 u90 90),Z1751,Z1751⟩,⟨Z2642,Z5998,Z2642,Z2642⟩⟩,⟨⟨Z272,Z3861,Z7158,Z272⟩,⟨Z1077,(R Z4785 u90 90),Z1077,Z1077⟩,⟨Z1928,(R Z5432 u91 91),Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R Z6443 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4102,Z7493,(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),Z4924,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2081 u120 120),(R Z5550 u106 106),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3233 u64 64),(R Z6746 u52 52),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z629,(R Z4339 u91 91),Z7657,Z629⟩,⟨Z1563,(R Z5196 u90 90),Z1563,Z1563⟩,⟨(R u126 Z2382 126),Z5692,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,Z6862,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,Z7028,(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R Z4602 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u107 107),(R Z5351 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2662,Z6099,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z304 7),Z3884,(R Z7238 u28 28),(R u7 Z304 7)⟩,⟨Z1113,(R Z4806 u91 91),Z1113,Z1113⟩,⟨Z1962,(R (R Z5455 u91 91) u107 107),Z1962,Z1962⟩,⟨(R u121 Z2957 121),Z6510,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z463,(R Z4218 u107 107),Z7521,Z463⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4952 u91 91),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2197 44),Z5591,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u126 Z3293 126),Z6768,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4383 u106 106),Z7707,(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1602 u91 91),Z5223,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2426,Z5745,Z2426,Z2426⟩,⟨Z3509,Z6893,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,Z7082,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z915 u90 90) u114 114),Z4654,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1845,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1845,Z1845⟩,⟨(R u117 Z2761 117),(R Z6195 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z327 71),Z3999,Z7309,(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z4836,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z5481 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z6626,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z515,(R Z4262 u90 90),(R Z7578 u28 28),Z515⟩,⟨(R (R Z1446 u84 84) u90 90),Z4978,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2255 44),Z5625,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3339,Z6810,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z719 7),(R Z4434 u107 107),(R Z7742 u28 28),(R u7 Z719 7)⟩,⟨(R u80 Z1642 80),Z5253,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5788 u106 106),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3566,Z6918,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,Z6975,(R u1 Z14 1)⟩,⟨(R u80 Z794 80),(R Z4519 u107 107),Z7769,(R u80 Z794 80)⟩,⟨(R u65 Z1698 65),(R (R Z5314 u90 90) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),Z5923,(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3828,(R Z7128 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z4749,Z1044,Z1044⟩,⟨(R Z1897 u53 53),(R Z5417 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2865 117),(R Z6394 u52 52),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z367 71),Z4067,(R Z7359 u28 28),(R u71 Z367 71)⟩,⟨(R u20 Z1183 20),(R Z4875 u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2052,Z5525,Z2052,Z2052⟩,⟨(R u126 Z3202 126),Z6731,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z580,(R Z4315 u91 91),(R Z7616 u52 52),Z580⟩,⟨(R Z1499 u125 125),(R Z5021 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2325,(R Z5671 u106 106),Z2325,Z2325⟩,⟨Z3413,(R Z6845 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,Z7001,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z4571 u106 106),Z7822,(R u1 Z814 1)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5333 u90 90),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2646,Z6018,Z2646,Z2646⟩⟩,⟨⟨Z288,Z3868,Z7203,Z288⟩,⟨(R Z1097 u30 30),(R (R Z4789 u90 90) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5436 u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2943 57),Z6462,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4119,Z7498,(R u65 Z431 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4935,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R Z5558 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3246,Z6751,Z3246,Z3246⟩⟩,⟨⟨Z637,(R Z4344 u91 91),(R Z7688 u28 28),Z637⟩,⟨Z1572,(R Z5200 u90 90),Z1572,Z1572⟩,⟨(R u126 Z2394 126),(R Z5709 u106 106),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3449,(R Z6867 u52 52),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3727,(R Z7036 u52 52),(R u65 Z62 65)⟩,⟨(R u20 Z866 20),(R Z4616 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1817 u107 107),(R Z5355 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2700,Z6122,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z309 7),Z3955,Z7247,(R u7 Z309 7)⟩,⟨Z1118,Z4813,Z1118,Z1118⟩,⟨Z1969,(R Z5463 u91 91),Z1969,Z1969⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6527 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z487 u90 90),Z4224,(R Z7528 u28 28),(R Z487 u90 90)⟩,⟨Z1353,(R (R Z4957 u91 91) u107 107),Z1353,Z1353⟩,⟨(R u44 Z2243 44),Z5601,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u126 Z3306 126),Z6794,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z681 80),Z4391,Z7717,(R u80 Z681 80)⟩,⟨Z1606,Z5235,Z1606,Z1606⟩,⟨Z2435,(R (R Z5756 u106 106) u107 107),Z2435,Z2435⟩,⟨Z3519,Z6898,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,Z7088,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z926 20),Z4668,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1851,(R (R Z5380 u90 90) u106 106),Z1851,Z1851⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6226 u52 52),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4012 u106 106),(R Z7322 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z4841,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R Z5492 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z6646 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4274 u90 90) u106 106),Z7585,(R Z540 u91 91)⟩,⟨Z1464,Z4989,Z1464,Z1464⟩,⟨(R u44 Z2259 44),Z5637,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3353,Z6815,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),Z4442,(R Z7747 u28 28),(R u7 Z725 7)⟩,⟨(R u80 Z1649 80),(R (R Z5268 u106 106) u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2489 80),(R Z5800 u107 107),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3572,(R Z6922 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z6981,(R u1 Z18 1)⟩,⟨(R u80 Z798 80),Z4547,Z7779,(R u80 Z798 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z5959,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3832,(R (R Z7135 u28 28) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1053 117),Z4771,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),(R (R Z5421 u91 91) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2876 u120 120),Z6407,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z387,Z4079,(R Z7375 u52 52),Z387⟩,⟨(R u56 (R u20 Z1195 20) 56),Z4884,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2067,(R Z5532 u106 106),Z2067,Z2067⟩,⟨(R u126 Z3206 126),Z6736,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z589 80),(R Z4322 u91 91),(R Z7633 u28 28),(R u80 Z589 80)⟩,⟨(R u126 Z1541 126),Z5034,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,(R Z5678 u107 107),Z2336,Z2336⟩,⟨Z3422,Z6851,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,Z7006,(R u65 Z34 65)⟩,⟨(R u1 Z828 1),(R Z4586 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1787,(R Z5340 u90 90),Z1787,Z1787⟩,⟨Z2651,Z6046,Z2651,Z2651⟩⟩,⟨⟨Z292,Z3876,Z7216,Z292⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4794 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1952,(R Z5443 u91 91),Z1952,Z1952⟩,⟨(R u57 Z2947 57),Z6482,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,(R Z4195 u91 91),(R Z7512 u28 28),Z452⟩,⟨(R u57 Z1242 57),(R Z4940 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z5570,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3256,Z6755,Z3256,Z3256⟩⟩,⟨⟨Z646,(R Z4366 u91 91),(R Z7692 u28 28),Z646⟩,⟨Z1582,(R Z5207 u90 90),Z1582,Z1582⟩,⟨Z2407,(R Z5716 u106 106),Z2407,Z2407⟩,⟨Z3455,Z6884,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,Z7041,(R u65 Z66 65)⟩,⟨(R u50 (R u20 Z877 20) 50),Z4623,(R u50 (R u20 Z877 20) 50),(R u50 (R u20 Z877 20) 50)⟩,⟨Z1822,(R Z5362 u90 90),Z1822,Z1822⟩,⟨(R (R Z2717 u84 84) u120 120),Z6150,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z3983,(R Z7254 u28 28),(R u71 Z318 71)⟩,⟨Z1124,Z4819,Z1124,Z1124⟩,⟨Z1974,(R (R Z5468 u91 91) u106 106),Z1974,Z1974⟩,⟨(R u57 Z3020 57),(R Z6550 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4247,(R Z7537 u52 52),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1364 u28 28),(R Z4965 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2247 44),(R Z5610 u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3321,Z6798,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z689 80),Z4415,(R Z7730 u52 52),(R u80 Z689 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5240,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u107 107),(R Z5763 u106 106),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3527,Z6904,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3782,Z7096,(R u20 Z158 20)⟩,⟨(R Z966 u84 84),Z4701,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1860,(R (R Z5385 u90 90) u107 107),Z1860,Z1860⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6271,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4020,Z7336,(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z4849 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R Z5508 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3115,(R Z6682 u52 52),Z3115,Z3115⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4279 u90 90) u107 107),(R Z7590 u28 28),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1472 u30 30),(R Z4993 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2263 44),(R Z5653 u106 106),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3373,Z6830,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4462,(R (R Z7752 u28 28) u52 52),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1654,(R Z5275 u106 106),Z1654,Z1654⟩,⟨(R Z2501 u108 108),(R Z5816 u107 107),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3579,Z6927,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z6989,(R u65 Z22 65)⟩,⟨(R u80 Z802 80),(R (R Z4555 u106 106) u107 107),Z7800,(R u80 Z802 80)⟩,⟨(R u50 Z1726 50),(R (R Z5325 u90 90) u91 91),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R Z2634 u52 52),Z5978,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z267,Z3854,Z7146,Z267⟩,⟨(R u117 Z1064 117),Z4777,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),(R Z5426 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6422,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4087 u107 107),Z7489,(R u65 Z415 65)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z4897,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2077 u120 120),(R (R Z5542 u106 106) u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6740,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z620,(R (R Z4332 u91 91) u106 106),(R Z7649 u28 28),Z620⟩,⟨Z1554,Z5056,Z1554,Z1554⟩,⟨(R Z2345 u125 125),Z5685,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,Z6857,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3679,Z7021,(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z4592 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,(R Z5344 u90 90),Z1791,Z1791⟩,⟨Z2657,(R Z6062 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z296,Z3880,Z7222,Z296⟩,⟨Z1108,(R Z4800 u91 91),Z1108,Z1108⟩,⟨Z1957,(R Z5447 u91 91),Z1957,Z1957⟩,⟨(R u121 Z2952 121),Z6498,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z459,Z4203,Z7516,Z459⟩,⟨(R u57 Z1251 57),(R Z4945 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5586,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3260 u125 125),Z6761,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z652,Z4375,Z7698,Z652⟩,⟨Z1594,(R Z5214 u91 91),Z1594,Z1594⟩,⟨Z2415,(R Z5724 u107 107),Z2415,Z2415⟩,⟨Z3500,Z6889,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3750,Z7050,(R u65 Z70 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4644,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z1829 44),(R Z5366 u90 90),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u117 Z2749 117),Z6178,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3990 u91 91),Z7262,(R u71 Z322 71)⟩,⟨Z1128,Z4826,Z1128,Z1128⟩,⟨(R u7 Z1981 7),(R (R Z5474 u91 91) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),(R Z6594 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z503,(R (R Z4255 u90 90) u91 91),(R Z7550 u52 52),Z503⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z4970 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2251 44),(R Z5617 u107 107),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3328,Z6803,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z693 80),Z4424,(R Z7738 u28 28),(R u80 Z693 80)⟩,⟨Z1637,Z5247,Z1637,Z1637⟩,⟨(R Z2452 u107 107),(R Z5772 u106 106),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3533,Z6908,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z185,Z3787,Z7100,Z185⟩,⟨(R u20 Z971 20),Z4731,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1867,(R Z5392 u90 90),Z1867,Z1867⟩,⟨(R u56 Z2831 56),Z6359,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4042,Z7342,(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z4861 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z5513,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3121 u108 108),(R Z6711 u52 52),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4286 u90 90),(R (R Z7595 u28 28) u52 52),(R u44 Z555 44)⟩,⟨Z1484,Z5001,Z1484,Z1484⟩,⟨(R u44 Z2268 44),Z5658,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3380,Z6834,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z748 71),(R Z4474 u106 106),(R (R Z7757 u28 28) u52 52),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5284 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 (R u50 Z2516 50) 57),Z5831,(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,⟨Z3594,Z6950,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z6968,(R u1 Z7 1)⟩,⟨(R u80 Z788 80),Z4486,(R (R Z7766 u28 28) u52 52),(R u80 Z788 80)⟩,⟨(R u65 Z1692 65),Z5305,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5868,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z192 u84 84),Z3825,(R Z7118 u28 28),(R Z192 u84 84)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z4739,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1873,(R Z5402 u90 90),Z1873,Z1873⟩,⟨(R u117 Z2862 117),Z6378,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4059 u90 90),(R Z7354 u28 28),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R Z4869 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2042 56),(R Z5522 u106 106),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z6720,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨Z575,(R Z4307 u90 90),Z7607,Z575⟩,⟨(R Z1496 u125 125),(R Z5016 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2319 u46 46),(R Z5665 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3388,(R Z6840 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R Z6995 u28 28),(R u65 Z27 65)⟩,⟨(R u80 Z808 80),(R Z4563 u106 106),(R Z7810 u52 52),(R u80 Z808 80)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R Z5330 u90 90) u106 106),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2643,Z6002,Z2643,Z2643⟩⟩,⟨⟨Z284,Z3862,Z7164,Z284⟩,⟨Z1079,(R Z4786 u90 90),Z1079,Z1079⟩,⟨Z1931,(R (R Z5433 u91 91) u106 106),Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z6446,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4103,Z7494,(R u65 Z427 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4927 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5552 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3234 u64 64),Z6747,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z631,(R Z4340 u91 91),(R Z7665 u52 52),Z631⟩,⟨Z1564,(R Z5197 u90 90),Z1564,Z1564⟩,⟨(R u126 Z2384 126),Z5700,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,Z6863,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,Z7030,(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z4603 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,(R Z5352 u90 90),Z1814,Z1814⟩,⟨Z2663,Z6102,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z306 7),Z3886,Z7239,(R u7 Z306 7)⟩,⟨Z1114,(R Z4808 u91 91),Z1114,Z1114⟩,⟨Z1963,(R Z5457 u91 91),Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z6514,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z464,(R Z4219 u107 107),(R Z7522 u28 28),Z464⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4953 u91 91),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2198 44),Z5596,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3294 126),Z6771,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4384 u106 106),Z7713,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1603,(R Z5225 u106 106),Z1603,Z1603⟩,⟨Z2427,Z5752,Z2427,Z2427⟩,⟨Z3512,Z6894,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,Z7084,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4655,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1847,(R (R Z5374 u90 90) u106 106),Z1847,Z1847⟩,⟨(R u117 Z2764 117),Z6202,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4002,(R Z7310 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z4837,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z5486 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3045 121),Z6627,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z517,(R Z4263 u90 90),Z7581,Z517⟩,⟨Z1447,Z4979,Z1447,Z1447⟩,⟨(R u44 Z2256 44),Z5627,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3341,Z6811,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),(R Z4435 u107 107),(R Z7743 u28 28),(R u7 Z720 7)⟩,⟨Z1643,Z5257,Z1643,Z1643⟩,⟨Z2482,(R Z5791 u107 107),Z2482,Z2482⟩,⟨Z3568,Z6919,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,Z6976,(R u1 Z15 1)⟩,⟨(R u80 Z795 80),Z4523,Z7771,(R u80 Z795 80)⟩,⟨(R u65 Z1700 65),(R (R Z5315 u90 90) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u50 Z2584 50) u52 52) u58 58),(R Z5947 u52 52),(R (R (R u50 Z2584 50) u52 52) u58 58),(R (R (R u50 Z2584 50) u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,(R Z7130 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),Z4750,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1899,(R Z5418 u91 91),Z1899,Z1899⟩,⟨(R u117 Z2866 117),(R Z6395 u52 52),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4068,(R (R Z7360 u28 28) u52 52),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u20 Z1187 20),Z4876,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2057,Z5527,Z2057,Z2057⟩,⟨(R u126 Z3203 126),Z6732,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4316 u91 91),Z7618,(R u80 Z583 80)⟩,⟨(R u126 Z1530 126),(R Z5022 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2330,(R Z5672 u107 107),Z2330,Z2330⟩,⟨Z3415,(R (R Z6846 u28 28) u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,Z7002,(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z4582 u106 106),Z7824,(R u1 Z817 1)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5335 u90 90),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2647,(R Z6022 u52 52),Z2647,Z2647⟩⟩,⟨⟨Z289,Z3873,Z7204,Z289⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4790 u90 90) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5438 u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2944 57),Z6466,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z436,Z4120,(R Z7499 u52 52),Z436⟩,⟨(R (R Z1234 u84 84) u120 120),Z4936,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),Z5564,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3247,Z6752,Z3247,Z3247⟩⟩,⟨⟨Z638,(R Z4350 u91 91),(R Z7689 u28 28),Z638⟩,⟨Z1574,(R Z5201 u90 90),Z1574,Z1574⟩,⟨Z2401,(R Z5710 u106 106),Z2401,Z2401⟩,⟨Z3451,Z6869,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,Z7037,(R u65 Z63 65)⟩,⟨(R u50 (R u20 Z868 20) 50),(R Z4618 u107 107),(R u50 (R u20 Z868 20) 50),(R u50 (R u20 Z868 20) 50)⟩,⟨Z1818,(R Z5356 u90 90),Z1818,Z1818⟩,⟨(R (R Z2713 u114 114) u120 120),Z6126,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z3975,(R Z7248 u28 28),(R u7 Z315 7)⟩,⟨Z1119,Z4814,Z1119,Z1119⟩,⟨Z1971,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1971,Z1971⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6530,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z488 u106 106),Z4226,(R (R Z7529 u28 28) u52 52),(R Z488 u106 106)⟩,⟨Z1355,(R Z4958 u91 91),Z1355,Z1355⟩,⟨(R u44 Z2244 44),Z5606,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3315 u120 120),Z6795,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z683,Z4394,Z7718,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5237 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2437,(R (R Z5759 u106 106) u107 107),Z2437,Z2437⟩,⟨Z3521,(R Z6899 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,Z7090,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z4670,Z943,Z943⟩,⟨Z1854,(R (R Z5381 u90 90) u106 106),Z1854,Z1854⟩,⟨(R (R u117 Z2770 117) u125 125),Z6247,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4014 u107 107),Z7326,(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z4842,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z5493 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6647 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4275 u90 90) u106 106),(R Z7586 u52 52),(R Z541 u107 107)⟩,⟨(R Z1469 u30 30),Z4990,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2260 44),Z5645,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3355,(R Z6816 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4443,(R Z7748 u28 28),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1650,(R Z5269 u106 106),Z1650,Z1650⟩,⟨(R u80 Z2490 80),(R Z5801 u107 107),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3574,Z6923,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z6982 u28 28),(R u65 Z19 65)⟩,⟨(R u80 Z799 80),Z4548,(R Z7789 u52 52),(R u80 Z799 80)⟩,⟨Z1712,(R (R Z5319 u90 90) u91 91),Z1712,Z1712⟩,⟨Z2625,Z5962,Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R Z7136 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,Z4772,Z1054,Z1054⟩,⟨(R u117 Z1905 117),(R (R Z5422 u91 91) u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 Z2888 56),(R Z6410 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4083 u106 106),Z7389,(R u1 Z389 1)⟩,⟨(R u56 Z1197 56),Z4887,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2069,Z5534,Z2069,Z2069⟩,⟨(R u126 Z3207 126),Z6737,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4328 u91 91),(R Z7641 u52 52),(R Z596 u108 108)⟩,⟨(R u126 Z1542 126),Z5040,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2339,(R Z5679 u107 107),Z2339,Z2339⟩,⟨Z3424,Z6853,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3674,Z7016,Z35⟩,⟨(R u65 Z840 65),(R Z4587 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R Z5341 u90 90),Z1788,Z1788⟩,⟨Z2652,Z6050,Z2652,Z2652⟩⟩,⟨⟨Z293,Z3877,(R Z7217 u28 28),Z293⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4797 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1953,(R (R Z5444 u91 91) u106 106),Z1953,Z1953⟩,⟨(R (R u57 Z2948 57) u58 58),Z6490,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z453,(R Z4196 u91 91),Z7513,Z453⟩,⟨(R u57 Z1244 57),(R (R Z4942 u90 90) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),Z5571,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3257,Z6756,Z3257,Z3257⟩⟩,⟨⟨Z647,(R Z4367 u91 91),(R Z7694 u28 28),Z647⟩,⟨Z1583,(R Z5209 u91 91),Z1583,Z1583⟩,⟨Z2408,(R Z5718 u107 107),Z2408,Z2408⟩,⟨Z3456,Z6885,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,Z7042,(R u65 Z67 65)⟩,⟨(R u50 (R u20 Z879 20) 50),Z4624,(R u50 (R u20 Z879 20) 50),(R u50 (R u20 Z879 20) 50)⟩,⟨(R u44 Z1823 44),(R (R Z5363 u90 90) u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6158,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),Z3984,(R (R Z7255 u28 28) u52 52),(R u71 Z319 71)⟩,⟨Z1125,Z4821,Z1125,Z1125⟩,⟨Z1975,(R (R Z5471 u91 91) u106 106),Z1975,Z1975⟩,⟨(R u57 Z3021 57),(R (R Z6562 u28 28) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4248,Z7539,(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1365 u28 28),Z4966,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2248 44),(R Z5612 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3323,Z6799,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z690 80),Z4416,(R Z7733 u28 28),(R u80 Z690 80)⟩,⟨Z1633,Z5242,Z1633,Z1633⟩,⟨(R Z2449 u107 107),(R Z5766 u106 106),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3528,Z6905,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3783,(R Z7097 u28 28),(R u20 Z161 20)⟩,⟨(R (R Z967 u84 84) u91 91),Z4703,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1863,(R (R Z5388 u90 90) u107 107),Z1863,Z1863⟩,⟨(R u126 Z2818 126),(R Z6286 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4022,Z7337,(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z4857,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z5510,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3118 u108 108),Z6686,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z546,(R (R Z4280 u90 90) u107 107),(R Z7591 u28 28),Z546⟩,⟨Z1475,Z4994,Z1475,Z1475⟩,⟨(R u44 Z2264 44),(R Z5654 u107 107),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3375,Z6831,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),Z4463,(R Z7753 u28 28),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R Z5276 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z5818,Z2507,Z2507⟩,⟨Z3589,Z6929,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z6990 u52 52),(R u65 Z23 65)⟩,⟨(R u80 Z803 80),(R (R Z4556 u106 106) u107 107),(R Z7801 u52 52),(R u80 Z803 80)⟩,⟨(R u50 Z1729 50),(R (R Z5326 u90 90) u91 91),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2635 u52 52),Z5986,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z268,Z3858,Z7147,Z268⟩,⟨(R u117 Z1067 117),Z4779,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1919,(R Z5429 u91 91),Z1919,Z1919⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6426,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4088 u107 107),Z7490,(R u65 Z418 65)⟩,⟨(R u56 Z1202 56),Z4903,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2078,(R Z5543 u106 106),Z2078,Z2078⟩,⟨Z3211,Z6741,Z3211,Z3211⟩⟩,⟨⟨Z621,(R (R Z4334 u91 91) u107 107),(R (R Z7650 u28 28) u52 52),Z621⟩,⟨Z1557,(R (R Z5193 u90 90) u91 91),Z1557,Z1557⟩,⟨(R Z2346 u125 125),Z5686,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,Z6858,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,Z7024,(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R Z4594 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1792,(R Z5345 u90 90),Z1792,Z1792⟩,⟨Z2658,Z6071,Z2658,Z2658⟩⟩,⟨⟨Z297,Z3881,Z7224,Z297⟩,⟨Z1109,(R Z4802 u91 91),Z1109,Z1109⟩,⟨Z1959,(R Z5452 u91 91),Z1959,Z1959⟩,⟨(R u121 Z2953 121),Z6502,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z460,Z4211,Z7517,Z460⟩,⟨(R u121 Z1279 121),(R Z4947 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2191 44),(R Z5588 u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3261 u125 125),(R Z6762 u52 52),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z657,Z4376,Z7699,Z657⟩,⟨Z1595,(R Z5215 u91 91),Z1595,Z1595⟩,⟨Z2420,Z5730,Z2420,Z2420⟩,⟨Z3501,Z6890,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,Z7055,(R u65 Z71 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4646,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1831,(R Z5368 u90 90),Z1831,Z1831⟩,⟨(R u117 Z2755 117),Z6182,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3992 u91 91),Z7277,(R u71 Z324 71)⟩,⟨Z1129,Z4827,Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R (R Z5476 u91 91) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),Z6610,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z509,(R (R Z4256 u90 90) u91 91),Z7552,Z509⟩,⟨(R (R Z1443 u90 90) u91 91),Z4971,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u44 Z2252 44),(R Z5618 u107 107),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3333,(R Z6804 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z703,Z4427,(R (R Z7739 u28 28) u52 52),Z703⟩,⟨(R u80 Z1638 80),(R Z5248 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2453 u107 107),(R Z5773 u106 106),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3534,Z6911,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3789,Z7101,(R Z188 u84 84)⟩,⟨(R u20 Z973 20),Z4732,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1868 u108 108),(R Z5395 u90 90),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2832 56),(R Z6362 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z344 7),Z4044,(R Z7343 u28 28),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R Z4863 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z5514,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3123 u108 108),Z6713,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4288 u90 90),(R Z7596 u28 28),(R u44 Z561 44)⟩,⟨Z1485,Z5010,Z1485,Z1485⟩,⟨Z2295,Z5661,Z2295,Z2295⟩,⟨Z3382,Z6836,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),(R Z4478 u107 107),(R Z7758 u28 28),(R u71 Z749 71)⟩,⟨(R u1 Z1674 1),Z5290,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2522 57),Z5837,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3595,(R Z6957 u52 52),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R Z6969 u52 52),(R u1 Z12 1)⟩,⟨(R u80 Z790 80),Z4510,(R Z7767 u28 28),(R u80 Z790 80)⟩,⟨(R u65 Z1694 65),Z5312,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5907,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z194,Z3826,Z7119,Z194⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z4742 u107 107),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1893,(R Z5410 u90 90),Z1893,Z1893⟩,⟨(R u117 Z2863 117),Z6382,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4060 u90 90),(R Z7355 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1177,(R Z4871 u107 107),Z1177,Z1177⟩,⟨(R u56 Z2044 56),(R Z5523 u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3200 126),(R Z6721 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4308 u90 90),Z7613,(R u80 Z577 80)⟩,⟨(R Z1497 u125 125),(R Z5019 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2320 u46 46),(R Z5667 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3390,(R Z6841 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R Z6996 u28 28),(R u65 Z28 65)⟩,⟨(R u80 Z809 80),(R Z4564 u106 106),(R Z7815 u52 52),(R u80 Z809 80)⟩,⟨(R Z1760 u106 106),(R (R Z5331 u90 90) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2644,Z6006,Z2644,Z2644⟩⟩,⟨⟨Z285,Z3864,(R Z7178 u28 28),Z285⟩,⟨Z1082,(R Z4787 u90 90),Z1082,Z1082⟩,⟨Z1937,(R (R Z5434 u91 91) u107 107),Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z6450,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4115,Z7495,(R u65 Z428 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4929,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2083,(R Z5554 u107 107),Z2083,Z2083⟩,⟨(R Z3235 u64 64),Z6748,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z632,(R Z4342 u91 91),Z7673,Z632⟩,⟨Z1565,(R (R Z5198 u90 90) u106 106),Z1565,Z1565⟩,⟨(R u126 Z2388 126),Z5707,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,Z6864,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R Z7034 u52 52),(R u1 Z44 1)⟩,⟨Z859,(R Z4614 u107 107),Z859,Z859⟩,⟨(R Z1815 u107 107),(R (R Z5353 u90 90) u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2664,Z6114,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z307 7),(R Z3939 u107 107),Z7243,(R u7 Z307 7)⟩,⟨Z1115,(R Z4811 u91 91),Z1115,Z1115⟩,⟨Z1966,(R Z5459 u91 91),Z1966,Z1966⟩,⟨(R u121 Z2962 121),Z6522,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z467,(R Z4220 u107 107),(R Z7524 u28 28),Z467⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4954 u91 91),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2204,Z5597,Z2204,Z2204⟩,⟨(R u126 Z3302 126),Z6774,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4386 u107 107),Z7715,(R u80 Z679 80)⟩,⟨(R Z1604 u91 91),(R Z5226 u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2429,(R (R Z5753 u106 106) u107 107),Z2429,Z2429⟩,⟨Z3515,Z6895,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,Z7086,(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z4666,Z917,Z917⟩,⟨Z1848,(R (R Z5375 u90 90) u106 106),Z1848,Z1848⟩,⟨(R (R u117 Z2766 117) u125 125),Z6206,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4010 u106 106),Z7314,(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R Z4839 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z5487 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z6634,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z518,(R Z4266 u90 90),Z7582,Z518⟩,⟨Z1459,(R Z4981 u106 106),Z1459,Z1459⟩,⟨(R u44 Z2257 44),Z5630,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3351,Z6812,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),Z4438,(R Z7745 u28 28),(R u7 Z722 7)⟩,⟨(R u80 Z1644 80),(R Z5259 u107 107),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2484 80),(R Z5794 u107 107),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3569,Z6920,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,Z6979,(R u1 Z16 1)⟩,⟨(R u80 Z796 80),Z4527,(R Z7774 u52 52),(R u80 Z796 80)⟩,⟨(R u65 Z1701 65),(R (R Z5316 u90 90) u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z5954,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,(R Z7132 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u53 53),(R Z4768 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1900 117),(R Z5419 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2868,Z6398,Z2868,Z2868⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4071,Z7365,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u56 Z1191 56),Z4881,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2058,Z5530,Z2058,Z2058⟩,⟨(R u126 Z3204 126),Z6734,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4318 u91 91),Z7624,(R u80 Z584 80)⟩,⟨(R u126 Z1535 126),(R Z5024 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2332,(R Z5673 u107 107),Z2332,Z2332⟩,⟨Z3417,(R Z6847 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,Z7003,(R u65 Z32 65)⟩,⟨(R u1 Z821 1),(R Z4583 u106 106),(R Z7825 u52 52),(R u1 Z821 1)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5338 u90 90),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2648,Z6026,Z2648,Z2648⟩⟩,⟨⟨Z290,Z3874,Z7207,Z290⟩,⟨(R Z1099 u54 54),(R Z4791 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5441 u91 91),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6470,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,(R Z4191 u90 90),Z7503,Z440⟩,⟨Z1235,(R (R Z4937 u90 90) u91 91),Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z5565,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3254,Z6753,Z3254,Z3254⟩⟩,⟨⟨Z641,(R Z4363 u91 91),(R Z7690 u28 28),Z641⟩,⟨Z1577,(R Z5203 u90 90),Z1577,Z1577⟩,⟨Z2402,(R Z5712 u106 106),Z2402,Z2402⟩,⟨Z3452,Z6875,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,Z7039,(R u65 Z64 65)⟩,⟨(R u50 Z873 50),(R Z4619 u107 107),(R u50 Z873 50),(R u50 Z873 50)⟩,⟨Z1819,(R Z5358 u90 90),Z1819,Z1819⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6130 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z3976,(R Z7250 u28 28),(R u7 Z316 7)⟩,⟨Z1121,(R Z4816 u106 106),Z1121,Z1121⟩,⟨Z1972,(R (R Z5465 u91 91) u106 106),Z1972,Z1972⟩,⟨Z3018,(R Z6538 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4227,(R Z7530 u28 28),(R (R Z489 u90 90) u106 106)⟩,⟨Z1358,(R Z4961 u91 91),Z1358,Z1358⟩,⟨(R u44 Z2245 44),Z5607,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3317,(R Z6796 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z686,Z4396,Z7724,Z686⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5238 u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2441,(R (R Z5760 u106 106) u107 107),Z2441,Z2441⟩,⟨Z3522,Z6900,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,Z7092,(R u71 (R u65 Z127 65) 71)⟩,⟨Z956,Z4671,Z956,Z956⟩,⟨Z1856,(R (R Z5382 u90 90) u107 107),Z1856,Z1856⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6254 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4016 u107 107),Z7332,(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),Z4847,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R Z5501 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3102,Z6650,Z3102,Z3102⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4276 u90 90) u106 106),(R Z7588 u28 28),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1470 u30 30),Z4991,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2261 44),Z5646,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3359,Z6818,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4450,(R Z7749 u28 28),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1651 80),(R Z5270 u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2495 80),(R Z5809 u107 107),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3575,Z6925,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z6986,(R u65 Z20 65)⟩,⟨(R u80 Z800 80),Z4551,(R Z7796 u52 52),(R u80 Z800 80)⟩,⟨(R u50 Z1720 50),(R (R Z5320 u90 90) u91 91),(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2630,Z5966,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,Z7140,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1056 117),(R Z4774 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),(R Z5423 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6411 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4084 u106 106),(R Z7390 u52 52),(R u1 Z392 1)⟩,⟨(R u20 Z1199 20),Z4888,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2071,Z5540,Z2071,Z2071⟩,⟨(R u126 Z3208 126),(R Z6738 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z599,(R (R Z4330 u91 91) u106 106),(R Z7645 u28 28),Z599⟩,⟨(R u126 Z1546 126),Z5049,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2342 u125 125),Z5680,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,(R Z6854 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,Z7019,(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R Z4590 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R (R Z5342 u90 90) u106 106),Z1789,Z1789⟩,⟨Z2655,Z6054,Z2655,Z2655⟩⟩,⟨⟨Z294,Z3878,Z7219,Z294⟩,⟨Z1103,(R Z4798 u90 90),Z1103,Z1103⟩,⟨Z1954,(R (R Z5445 u91 91) u107 107),Z1954,Z1954⟩,⟨(R u121 Z2949 121),(R Z6494 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z456,Z4199,Z7514,Z456⟩,⟨(R u57 Z1248 57),(R (R Z4943 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5579,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R Z3258 u125 125),Z6757,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z649,(R Z4368 u91 91),(R (R Z7695 u28 28) u52 52),Z649⟩,⟨Z1588,(R (R Z5212 u91 91) u106 106),Z1588,Z1588⟩,⟨Z2411,(R Z5720 u107 107),Z2411,Z2411⟩,⟨Z3458,Z6887,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R Z7043 u28 28),(R u65 Z68 65)⟩,⟨(R u50 (R u20 Z880 20) 50),Z4631,(R u50 (R u20 Z880 20) 50),(R u50 (R u20 Z880 20) 50)⟩,⟨Z1825,(R (R Z5364 u90 90) u107 107),Z1825,Z1825⟩,⟨(R u117 Z2746 117),(R Z6162 u52 52),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3986 u90 90),(R Z7256 u28 28),(R u71 Z320 71)⟩,⟨Z1126,Z4824,Z1126,Z1126⟩,⟨Z1976,(R (R Z5472 u91 91) u106 106),Z1976,Z1976⟩,⟨(R u57 Z3022 57),(R (R Z6563 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,Z4251,Z7541,Z493⟩,⟨Z1439,Z4967,Z1439,Z1439⟩,⟨(R u44 Z2249 44),(R Z5615 u106 106),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3325,Z6800,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z691 80),Z4419,(R Z7734 u28 28),(R u80 Z691 80)⟩,⟨Z1634,Z5245,Z1634,Z1634⟩,⟨(R Z2450 u107 107),(R Z5767 u106 106),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3530,Z6906,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z163,Z3784,Z7098,Z163⟩,⟨(R (R Z968 u84 84) u91 91),Z4704,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1865 u108 108),(R (R Z5389 u90 90) u107 107),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2825,Z6350,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),Z4024,Z7338,(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R (R Z4859 u106 106) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R Z5511 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3119,(R Z6702 u52 52),Z3119,Z3119⟩⟩,⟨⟨Z548,(R Z4283 u90 90),(R Z7592 u28 28),Z548⟩,⟨Z1476,Z4995,Z1476,Z1476⟩,⟨(R u44 Z2266 44),Z5655,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3376,Z6832,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z745 71),Z4466,(R Z7754 u28 28),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R Z5280 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z5821,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3591,(R Z6930 u52 52),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R Z6992 u28 28),(R u65 Z24 65)⟩,⟨(R u80 Z804 80),(R Z4559 u106 106),Z7803,(R u80 Z804 80)⟩,⟨(R u50 Z1732 50),(R Z5327 u90 90),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R Z2637 u52 52),(R Z5990 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z269,Z3859,Z7153,Z269⟩,⟨Z1070,Z4782,Z1070,Z1070⟩,⟨Z1924,(R Z5430 u91 91),Z1924,Z1924⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6430,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4091,(R Z7491 u28 28),(R u65 Z421 65)⟩,⟨Z1210,(R Z4921 u90 90),Z1210,Z1210⟩,⟨(R Z2079 u120 120),(R Z5544 u106 106),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3231,Z6743,Z3231,Z3231⟩⟩,⟨⟨Z625,(R (R Z4335 u91 91) u107 107),(R Z7651 u28 28),Z625⟩,⟨Z1559,(R Z5194 u90 90),Z1559,Z1559⟩,⟨(R Z2347 u125 125),Z5688,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3437,Z6860,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R Z7025 u52 52),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z4595 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R Z5347 u90 90),Z1794,Z1794⟩,⟨Z2660,Z6079,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z302 7),Z3882,Z7227,(R u7 Z302 7)⟩,⟨Z1110,(R (R Z4803 u91 91) u106 106),Z1110,Z1110⟩,⟨Z1960,(R Z5453 u91 91),Z1960,Z1960⟩,⟨(R u121 Z2955 121),Z6503,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z461,(R Z4215 u106 106),Z7519,Z461⟩,⟨(R u121 Z1280 121),(R Z4950 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2194 44),(R Z5589 u107 107),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R Z3263 u125 125),Z6766,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4379,(R Z7703 u52 52),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1600 u91 91),(R Z5220 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2422,Z5733,Z2422,Z2422⟩,⟨Z3503,(R Z6891 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3753,Z7057,Z88⟩,⟨(R (R Z913 u84 84) u114 114),Z4647,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u44 Z1833 44),(R Z5371 u90 90),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u117 Z2757 117),Z6190,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z325 71),Z3995,Z7284,(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z4830,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R (R Z5479 u91 91) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),Z6611,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z512,(R Z4259 u90 90),(R Z7566 u52 52),Z512⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z4972,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2253 44),(R Z5620 u107 107),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3335,Z6807,Z3335,Z3335⟩⟩,⟨⟨Z705,(R Z4430 u106 106),(R Z7740 u28 28),Z705⟩,⟨(R u80 Z1640 80),(R Z5249 u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2454,(R Z5781 u106 106),Z2454,Z2454⟩,⟨Z3563,Z6914,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z189,Z3818,Z7102,Z189⟩,⟨(R u20 Z976 20),Z4734,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1869 u108 108),(R Z5396 u90 90),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2833 56),(R Z6363 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4046,Z7347,(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R Z4866 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z5516,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6717,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R Z4294 u90 90),Z7602,(R (R Z567 u16 16) u28 28)⟩,⟨Z1487,(R (R Z5012 u106 106) u107 107),Z1487,Z1487⟩,⟨Z2310,Z5662,Z2310,Z2310⟩,⟨Z3384,(R Z6837 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),Z4481,(R Z7760 u28 28),(R u71 Z751 71)⟩,⟨(R u1 Z1675 1),Z5293,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5845,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3596,Z6959,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37815 ok37815)
