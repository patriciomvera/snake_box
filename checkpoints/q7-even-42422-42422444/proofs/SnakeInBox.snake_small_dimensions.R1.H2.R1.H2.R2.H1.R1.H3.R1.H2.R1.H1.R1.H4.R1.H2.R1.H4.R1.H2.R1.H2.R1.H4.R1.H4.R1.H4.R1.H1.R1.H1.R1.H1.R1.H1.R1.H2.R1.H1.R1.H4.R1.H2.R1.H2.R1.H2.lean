import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s36854 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 936833390257373210) (lf 57349)) (node (lf 1026915284114751620) (lf 1026915283510263836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 1144026463994544204) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735147) (lf 138004682702958) (lf 8523735147) (lf 8523735147))) (node (node (lf 7379382255801213173892) (lf 94568470077468) (lf 7674728331454972461094) (lf 7379382255801213173892)) (node (lf 1387172460461588500) (lf 1116994973712973882) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12544308434414017740820) (lf 137999716098084) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040503) (lf 7453160220494521352200) (lf 1040503) (lf 1040503))) (node (node (lf 14161207443) (lf 1026930672914726919) (lf 8781695128555888640080) (lf 14161207443)) (node (lf 140200686117023) (lf 123151745450036) (lf 140200686117023) (lf 140200686117023)) (node (lf 105785658228184424664121374) (lf 137998641659924) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17249018081) (lf 7674521151578461880332) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618172539877081226) (lf 1116987275789402136) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 44535120453701) (lf 1008918479602712652) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643239) (lf 138001997414432) (lf 128108608643239) (lf 128108608643239)) (node (lf 3195179) (lf 8781541973183208931348) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597573) (lf 3375473) (lf 7674755346455666966554) (lf 1597573)) (node (lf 303113) (lf 105563585937436) (lf 303113) (lf 303113)) (node (lf 7449747535) (lf 119853881704532) (lf 7449747535) (lf 7449747535)) (node (lf 909417) (lf 936857581996605510) (lf 909417) (lf 909417))) (node (node (lf 9887797112474035109892) (lf 126455381057638) (lf 8781541985277836836906) (lf 9887797112474035109892)) (node (lf 1107989974287270054) (lf 1008918478260535372) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 794649) (lf 1103473177297993736) (lf 794649) (lf 794649)) (node (lf 1153058410315284664) (lf 7231862342004387381256) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85772108734610) (lf 139647037456468) (lf 85772108734610) (lf 85772108734610)) (node (lf 1597507) (lf 1117018059967332404) (lf 1597507) (lf 1597507)) (node (lf 6510223393) (lf 1103512760522489876) (lf 6510223393) (lf 6510223393)) (node (lf 3260681) (lf 7305658327697637818380) (lf 3260681) (lf 3260681))) (node (node (lf 990895282651873420) (lf 9150422813661565763608) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5436416009) (lf 1026943873228505184) (lf 5436416009) (lf 5436416009)) (node (lf 9076843046387410583718) (lf 1130514568150859812) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211583) (lf 747680004065984534) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 1044949469739221024) (lf 4630585349)) (node (lf 837764100167843978) (lf 981870486714220572) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040845519) (lf 139646433312852) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 1130525566220091472) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 105565599621178) (lf 1071967774337515594) (lf 1187975)) (node (lf 11585104751532957909018) (lf 123156845903968) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909905995) (lf 999873891919446024) (lf 52232909905995) (lf 52232909905995)) (node (lf 2056381) (lf 936849886690279432) (lf 2056381) (lf 2056381))) (node (node (lf 1677910025) (lf 1117018059967332363) (lf 1677910025) (lf 1677910025)) (node (lf 46734412161093) (lf 8043681238323460374586) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 1130514567211335702) (lf 15369789635) (lf 15369789635)) (node (lf 3195157) (lf 7010438369321756573716) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 918817892505059352) (lf 14966579355) (lf 14966579355)) (node (lf 1044949476249747592) (lf 918844282260521032) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 991337) (lf 1103490771497566246) (lf 991337) (lf 991337)) (node (lf 3162443) (lf 8781415873493153955862) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 94568201642008) (lf 8560181053094384680996) (lf 1105927)) (node (lf 12819226791) (lf 102266124582964) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 9150621011627589025888) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859795) (lf 5534689829625983565832) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 123158187999243) (lf 8781541999571487998020) (lf 14026940553)) (node (lf 12953559197) (lf 12885590068) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956933029675162) (lf 1130494775330652172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544902529118) (lf 5534689831825006821388) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50031738724379) (lf 7526974227183351070744) (lf 50031738724379) (lf 50031738724379)) (node (lf 918844288368394372) (lf 1026922976736215098) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108474179749) (lf 1130512368456482842) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440925) (lf 891794094777696276) (lf 3440925) (lf 3440925))) (node (node (lf 11208532131) (lf 8486511163792654336024) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 1008916274808094792) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261609002) (lf 1130517867088445482) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408215) (lf 8191246163922941165590) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548869) (lf 3539301) (lf 7453232287984164061210) (lf 548869)) (node (lf 1368103) (lf 1144008873822109724) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 9371954907919625748556) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324327) (lf 1130517868430622782) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1138699) (lf 1035913683047514123) (lf 8560181054193896308774) (lf 1138699)) (node (lf 12819308711) (lf 119859653738586) (lf 12819308711) (lf 12819308711)) (node (lf 974919) (lf 138003608412254) (lf 974919) (lf 974919)) (node (lf 2040055) (lf 693629111553441800) (lf 2040055) (lf 2040055))) (node (node (lf 1220629) (lf 112159246417996) (lf 1220629) (lf 1220629)) (node (lf 140200551866543) (lf 136347495596084) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862863) (lf 1130494775867523092) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162371) (lf 828747003226963980) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 83568521281560) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436416071) (lf 123158187999316) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288199) (lf 122053643190304) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326251) (lf 8191291198819703324692) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597575) (lf 3359091) (lf 101166210138144) (lf 1597575)) (node (lf 1333122666856742920) (lf 1035933477881298972) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 6375989319) (lf 1035951066443415636) (lf 6375989319) (lf 6375989319)) (node (lf 1657385143260479568) (lf 1103503967784779846) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 112710479126669) (lf 136350985551883) (lf 999903583229689918) (lf 112710479126669)) (node (lf 1107989973884518550) (lf 119858310889556) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510256201) (lf 134702523547656) (lf 6510256201) (lf 6510256201)) (node (lf 1040507) (lf 828753600028393480) (lf 1040507) (lf 1040507))) (node (node (lf 1237015) (lf 1026943869403299936) (lf 1237015) (lf 1237015)) (node (lf 6644359235) (lf 136347495776308) (lf 6644359235) (lf 6644359235)) (node (lf 1153045214564942032) (lf 1103472078725873686) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244301) (lf 1044936278015803404) (lf 3244301) (lf 3244301))) (node (node (lf 2214846491) (lf 981890282084319256) (lf 2214846491) (lf 2214846491)) (node (lf 110514274869385) (lf 1144037463540351072) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274597) (lf 1130525563267301412) (lf 7047274597) (lf 7047274597)) (node (lf 3350935) (lf 1044917583901622294) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 7305658340891777351716) (lf 4630683653)) (node (lf 130303739125901) (lf 85769021194268) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223437) (lf 9371954915616207143002) (lf 6510223437) (lf 6510223437)) (node (lf 2023669) (lf 1103512764549021776) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 1008908580172857402) (lf 1044957171689521246) (lf 1302667)) (node (lf 105015911276715) (lf 1117018063457157220) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696389844703002698) (lf 1130531058946473992) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2105533) (lf 7305793433487435923464) (lf 2105533) (lf 2105533))) (node (node (lf 2214797321) (lf 1117019159478976523) (lf 2214797321) (lf 2214797321)) (node (lf 46734412128261) (lf 9150485882748046737466) (lf 46734412128261) (lf 46734412128261)) (node (lf 1035953273856082082) (lf 1103503964563554326) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162391) (lf 8781325800401094754324) (lf 3162391) (lf 3162391))) (node (node (lf 999903581552459926) (lf 981868287690965016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 58829174317131) (lf 1026930672914825288) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835915977) (lf 1103496269055787046) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342667) (lf 1044936278686892054) (lf 3342667) (lf 3342667)))) (node (node (node (lf 581639) (lf 105563317919768) (lf 828755801064947750) (lf 581639)) (node (lf 1466419) (lf 11543412788) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9372063005305799114848) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 6124985639985762959368) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 126456722931723) (lf 7674755370644922777670) (lf 1812111379)) (node (lf 174826577149982) (lf 136352327729204) (lf 174826577149982) (lf 174826577149982)) (node (lf 15101305051) (lf 1103490769752735756) (lf 15101305051) (lf 15101305051)) (node (lf 141304358953183) (lf 6124985642184786214924) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 85232590831888008332066826) (lf 8412417942723020161048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026932878649892996) (lf 9371981919621785370682) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003056068993060733092) (lf 936833392740794394) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211553) (lf 828753600833699860) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 8486529178191163850776) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1026930673317609544) (lf 1679437) (lf 1679437)) (node (lf 893035) (lf 138001461477438) (lf 893035) (lf 893035)) (node (lf 3359067) (lf 8560199059796312801302) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 936849887898239002) (lf 286739)) (node (lf 15503581351) (lf 85769020932124) (lf 15503581351) (lf 15503581351)) (node (lf 8707800064226900869260) (lf 1035940071595622476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452463) (lf 1103490773510832196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 614411) (lf 11543830580) (lf 8560226090190170095654) (lf 614411)) (node (lf 16577405079) (lf 12886311018) (lf 16577405079) (lf 16577405079)) (node (lf 6375923735) (lf 1130484879457419272) (lf 6375923735) (lf 6375923735)) (node (lf 2039929) (lf 747672307484590088) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 119852807913479) (lf 46732801187861) (lf 46732801187861)) (node (lf 9371810785588751483038) (lf 119853881704500) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1144037465621479582) (lf 1130507970007253012) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227907) (lf 8559982881516640485388) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 83569997676568) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899528713) (lf 136352327729236) (lf 4899528713) (lf 4899528713)) (node (lf 131407143526567) (lf 1130494776941264932) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473717) (lf 8781650059574266019860) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3506547) (lf 111063023042592) (lf 1335443)) (node (lf 1342130965958639626) (lf 7527172387765978988572) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14027448519) (lf 1035953265466703956) (lf 14027448519) (lf 14027448519)) (node (lf 958515) (lf 1103512763877933126) (lf 958515) (lf 958515))) (node (node (lf 112711552835717) (lf 9060384820) (lf 1044942878038360132) (lf 112711552835717)) (node (lf 136902151184537) (lf 139649520484436) (lf 136902151184537) (lf 136902151184537)) (node (lf 5704851481) (lf 1103489669972656136) (lf 5704851481) (lf 5704851481)) (node (lf 2089211) (lf 8560036922513145774088) (lf 2089211) (lf 2089211))) (node (node (lf 10671546515) (lf 1117015860944044039) (lf 10671546515) (lf 10671546515)) (node (lf 15235326147) (lf 105565599203386) (lf 15235326147) (lf 15235326147)) (node (lf 140752589668560) (lf 1130496975025029142) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162383) (lf 8191246158425383026700) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 1116998270905679896) (lf 2080595991) (lf 2080595991)) (node (lf 128107132035269) (lf 136352327729258) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274569) (lf 1130496976098770982) (lf 7047274569) (lf 7047274569)) (node (lf 3227973) (lf 7674584207470803320854) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 936849888569327652) (lf 11074084997)) (node (lf 1062952877763674276) (lf 9150593952646429409308) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709085573325) (lf 1035947768177016922) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007219) (lf 1130534363252768862) (lf 2007219) (lf 2007219))) (node (node (lf 1433735) (lf 1116994970222805003) (lf 8560181067388035842110) (lf 1433735)) (node (lf 9224227824150620029082) (lf 136350985551978) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350227) (lf 1103463281961631756) (lf 122610379350227) (lf 122610379350227)) (node (lf 1941725) (lf 8191246156226359771144) (lf 1941725) (lf 1941725))) (node (node (lf 101715094446217) (lf 136347495776267) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681115943860034904068) (lf 1116994970223018042) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280612) (lf 1130534358420930582) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293463) (lf 7305604288900155785236) (lf 3293463) (lf 3293463))) (node (node (lf 1297054836638056472) (lf 83569997938712) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 99739700883462732043010058) (lf 1144024264971288648) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093896) (lf 1130531060959739942) (lf 136355080093896) (lf 136355080093896)) (node (lf 3178833) (lf 7674701301061115166742) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 918817895927611416) (lf 882806693175001126) (lf 1630343)) (node (lf 1532083) (lf 11543593012) (lf 1532083) (lf 1532083)) (node (lf 680003) (lf 1117018059967381604) (lf 680003) (lf 680003)) (node (lf 958517) (lf 8781316786604770230280) (lf 958517) (lf 958517))) (node (node (lf 5570256915) (lf 136352327729163) (lf 8560226107782356140102) (lf 5570256915)) (node (lf 12953575611) (lf 1008916274136809524) (lf 12953575611) (lf 12953575611)) (node (lf 15101304989) (lf 999876090942701580) (lf 15101304989) (lf 15101304989)) (node (lf 9445881521099734106334) (lf 7231790286609372577804) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 102814874558611) (lf 94568200962072) (lf 102814874558611) (lf 102814874558611)) (node (lf 127007083520195) (lf 918844288031883336) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029942616135) (lf 1130534358689366042) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326241) (lf 936849887495585812) (lf 3326241) (lf 3326241))) (node (node (lf 15235113123) (lf 9371981900930087698456) (lf 15235113123) (lf 15235113123)) (node (lf 59928820162629) (lf 9371981927318366765128) (lf 59928820162629) (lf 59928820162629)) (node (lf 893005) (lf 138002266783818) (lf 893005) (lf 893005)) (node (lf 3490139) (lf 8560289131788860375062) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 7674737332057157451802) (lf 1106053)) (node (lf 7046750245) (lf 8043618171436002656284) (lf 7046750245) (lf 7046750245)) (node (lf 1695823) (lf 9372062994310682837068) (lf 1695823) (lf 1695823)) (node (lf 139654017433774) (lf 1103509465208782916) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1663115) (lf 123156846141536) (lf 999900283755282474) (lf 1663115)) (node (lf 12819161239) (lf 981894681473007688) (lf 12819161239) (lf 12819161239)) (node (lf 991317) (lf 134699301470216) (lf 991317) (lf 991317)) (node (lf 136905775456441) (lf 6125057697579801018376) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86321931657363) (lf 126450682986507) (lf 86321931657363) (lf 86321931657363)) (node (lf 1153027620231151800) (lf 1117015860944044084) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 1103496267847827476) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 891789696731185164) (lf 3383707) (lf 3383707))) (node (node (lf 121506572181645) (lf 7379535382582227583000) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047028805) (lf 1035947773948379226) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 1103489671851704356) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391803) (lf 7305604289999667413014) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3424633) (lf 1044942872669356064) (lf 1089541)) (node (lf 102815948431523) (lf 8412616103305648078876) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 126450951569492) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 999910175803162698) (lf 974899) (lf 974899))) (node (node (lf 7527046280383705464964) (lf 136348502523956) (lf 1044943977549987910) (lf 7527046280383705464964)) (node (lf 34638576115739) (lf 1117012565899018330) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120967193) (lf 1103492968507588616) (lf 8120967193) (lf 8120967193)) (node (lf 208915397509228) (lf 8191120055436793167880) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 13745439023113) (lf 1144037459715145824) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 105565599383610) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 1103489670912180246) (lf 7181475939) (lf 7181475939)) (node (lf 3293455) (lf 5682272796012252938260) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 8265042148516679974936) (lf 6375596055) (lf 6375596055)) (node (lf 1044949476249747652) (lf 8043699260418551283784) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047258185) (lf 138001058676774) (lf 7047258185) (lf 7047258185)) (node (lf 3211591) (lf 7674593214670058078230) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 7674701308757696561188) (lf 13221601413)) (node (lf 1062952877763625100) (lf 9371981903129110954012) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085556881) (lf 9372063002007264231514) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 5534653800828964536328) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 12886007892) (lf 8781695118660283990078) (lf 1695919)) (node (lf 12953559227) (lf 981886979388424244) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 1130488178260787212) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 8191264170624869285896) (lf 2089087) (lf 2089087))) (node (node (lf 828746454143238280) (lf 1144050654123114616) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 112713432342661) (lf 9371927876426256826426) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108474425541) (lf 1130496975293464602) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244315) (lf 738671705165398036) (lf 3244315) (lf 3244315))) (node (node (lf 1297089471455658008) (lf 981868288764755992) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 113813212455107) (lf 9150566955237920948296) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076801099) (lf 1130507971483648042) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375445) (lf 7674728322658879438870) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205143286557491204) (lf 1116976278524854279) (lf 999900283486847014) (lf 9740205143286557491204)) (node (lf 12550824083) (lf 918836590108311610) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 1144040757645885542) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 6124994647185017716744) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 109956800512007) (lf 8781587038866296668234) (lf 12013707411)) (node (lf 12953575599) (lf 1026932871938015284) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034767) (lf 1103464382010146836) (lf 53332690034767) (lf 53332690034767)) (node (lf 9408965512754617893054) (lf 8191020978444014092300) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6862900449933387776138) (lf 94568201224216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1035937878814244998) (lf 1035937878343729224) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563847118798918) (lf 16443179040) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408169) (lf 7674701299961603538964) (lf 3408169) (lf 3408169))) (node (node (lf 125905692565667) (lf 94568469397532) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124496039062568972) (lf 1008918473160163404) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906480301) (lf 134705745166440) (lf 15906480301) (lf 15906480301)) (node (lf 3408225) (lf 101165404782618) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90117) (lf 3424613) (lf 7305649328194964455450) (lf 90117)) (node (lf 125355399856260) (lf 1035922482765021212) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306155323589) (lf 9150566957436944203852) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960527) (lf 1130512370872401982) (lf 7449960527) (lf 7449960527))) (node (node (lf 900799099506311300) (lf 94568470110236) (lf 7453376409769309945894) (lf 900799099506311300)) (node (lf 12819308723) (lf 1144016571477246010) (lf 12819308723) (lf 12819308723)) (node (lf 680007) (lf 138000118751274) (lf 680007) (lf 680007)) (node (lf 974951) (lf 7674521149379438624776) (lf 974951) (lf 974951))) (node (node (lf 12013756563) (lf 1026930672914726923) (lf 12013756563) (lf 12013756563)) (node (lf 12819325103) (lf 125351037141044) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195727) (lf 1103472078591655956) (lf 123710025195727) (lf 123710025195727)) (node (lf 17249018049) (lf 8559964867118130970636) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 105563317239832) (lf 1286173) (lf 1286173)) (node (lf 4899528773) (lf 1035940077366984780) (lf 4899528773) (lf 4899528773)) (node (lf 135805726957799) (lf 138002265882656) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244331) (lf 7674755343157132083220) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138823) (lf 3408241) (lf 8191291202118238208026) (lf 1138823)) (node (lf 860197) (lf 981890282352754716) (lf 860197) (lf 860197)) (node (lf 5302214727) (lf 1117012562409111636) (lf 5302214727) (lf 5302214727)) (node (lf 909393) (lf 1103496271203270726) (lf 909393) (lf 909393))) (node (node (lf 1207006482449645572) (lf 11543830634) (lf 7674755355251759988778) (lf 1207006482449645572)) (node (lf 1107989974287270038) (lf 1026932876770050124) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 991305) (lf 1130494775062216712) (lf 991305) (lf 991305)) (node (lf 1121531563521933496) (lf 7305649318299359805448) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 83572884127876) (lf 1035947767908483083) (lf 83572884127876) (lf 83572884127876)) (node (lf 4765294659) (lf 1144039658134208564) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 1130534358286712852) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326217) (lf 891813890684928012) (lf 3326217) (lf 3326217))) (node (node (lf 8117414155484147122316) (lf 900825488791502872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047028745) (lf 1035951072483262560) (lf 7047028745) (lf 7047028745)) (node (lf 9076870068535266164902) (lf 1103496268921569316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244351) (lf 101165136347158) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1071971067906097184) (lf 1409392645)) (node (lf 837765199679471754) (lf 1008892084881096732) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092566125297862) (lf 1144050653250650196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811059) (lf 1103509466014089296) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 105565599653946) (lf 999913478834339920) (lf 1302673)) (node (lf 11585104751532957843482) (lf 1117015864433901664) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909905947) (lf 1103503963624030216) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105589) (lf 999900281473581064) (lf 2105589) (lf 2105589))) (node (node (lf 18143619751945) (lf 1117018061242564708) (lf 18143619751945) (lf 18143619751945)) (node (lf 55530505183301) (lf 8265042167208377647162) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 936831193717538838) (lf 15369789603) (lf 15369789603)) (node (lf 3227925) (lf 7305586274501646270484) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 8043699234030272217112) (lf 12819095703) (lf 12819095703)) (node (lf 1044949476249731208) (lf 9150503904843137646664) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 860233) (lf 1130512369261789222) (lf 860233) (lf 860233)) (node (lf 3195211) (lf 891813891356016662) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 94568201674776) (lf 8781541981979301953572) (lf 73735)) (node (lf 16040452263) (lf 12886310964) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 9371981940512506298464) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859763) (lf 5682263782215928414216) (lf 1859763) (lf 1859763))) (node (node (lf 114358941221000) (lf 125357211574372) (lf 7674755369545411149892) (lf 114358941221000)) (node (lf 12684992669) (lf 119859653066804) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 1130496974353940492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544902529086) (lf 5682263784414951669772) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738740763) (lf 702645110390882328) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412634141899923931268) (lf 9150611983537613340730) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 909811794976522266) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490077) (lf 936830091722489876) (lf 3490077) (lf 3490077))) (node (node (lf 11476967587) (lf 1008889886529028120) (lf 11476967587) (lf 11476967587)) (node (lf 981897982156300426) (lf 9150593976835685220424) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 109412288176133265261412394) (lf 1130525563669954602) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424599) (lf 8560181045397803286550) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3359079) (lf 7453250302382673575962) (lf 155655)) (node (lf 1324114368157466630) (lf 900805692213329948) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886822541) (lf 1026932872340865100) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324303) (lf 1130525565012131902) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 106507) (lf 1116978478555529244) (lf 8781541983078813581350) (lf 106507)) (node (lf 12819308695) (lf 123158188621920) (lf 12819308695) (lf 12819308695)) (node (lf 581655) (lf 1103458883646619656) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 6051225685288554807304) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004497941) (lf 1035940071326973963) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200551866527) (lf 139646433132596) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862815) (lf 1130496974890811412) (lf 140202833862815) (lf 140202833862815)) (node (lf 3187075) (lf 7231817308207136849932) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 1008889885857579032) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729796874311) (lf 125357211287636) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805324288167) (lf 138003608223776) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375413) (lf 8560226080294565445652) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3391859) (lf 891803990382395424) (lf 1204363)) (node (lf 1400875) (lf 105563586117660) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 123152416637012) (lf 7449731143) (lf 7449731143)) (node (lf 974965) (lf 1130525565549002822) (lf 974965) (lf 974965))) (node (node (lf 112711552868493) (lf 136350985707640) (lf 891820490707484740) (lf 112711552868493)) (node (lf 12953526425) (lf 123156845822036) (lf 12953526425) (lf 12953526425)) (node (lf 8120967253) (lf 138001058430984) (lf 8120967253) (lf 8120967253)) (node (lf 1007723) (lf 7231871349203642138632) (lf 1007723) (lf 1007723))) (node (node (lf 10256524826167014998022) (lf 1035951068658057312) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13356277955) (lf 139646433312820) (lf 13356277955) (lf 13356277955)) (node (lf 123709958095056) (lf 1130493676490096662) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260685) (lf 8560145011103226118156) (lf 3260685) (lf 3260685))) (node (node (lf 2214846487) (lf 1008911879848591384) (lf 2214846487) (lf 2214846487)) (node (lf 128107132035271) (lf 1117018064799334500) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500755045) (lf 1103509463061299236) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 1071939182068498454) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 7674593222366639472676) (lf 4630814725)) (node (lf 103915460010125) (lf 1116978477548601372) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223433) (lf 1026940568922259546) (lf 6510223433) (lf 6510223433)) (node (lf 2056437) (lf 1130534362313244752) (lf 2056437) (lf 2056437))) (node (node (lf 1433739) (lf 1035930175722176523) (lf 1071978769453793374) (lf 1433739)) (node (lf 105015911211163) (lf 1144039661221429348) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844703002650) (lf 1103512759717183496) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2007277) (lf 7674728314962298044424) (lf 2007277) (lf 2007277))) (node (node (lf 84122774184073) (lf 1117019160754192486) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926090784102505085681668) (lf 9371846811632964010042) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1130525562327777302) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 6051225691885624573972) (lf 3211543) (lf 3211543))) (node (node (lf 53328528793629) (lf 1008889885857841176) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829979623499) (lf 1035937872303784008) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835899593) (lf 1130517866820010022) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375437) (lf 1071957876451164182) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1122439) (lf 105563317010443) (lf 7305676356389798494246) (lf 1122439)) (node (lf 3959857203) (lf 119858310889524) (lf 3959857203) (lf 3959857203)) (node (lf 696403) (lf 1035953265735155812) (lf 696403) (lf 696403)) (node (lf 991349) (lf 828743704423596040) (lf 991349) (lf 991349))) (node (node (lf 1812127763) (lf 126456723234918) (lf 8560199086184591867974) (lf 1812127763)) (node (lf 1432213954964701214) (lf 918844280247222324) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 14832853197) (lf 1130512367516958732) (lf 14832853197) (lf 14832853197)) (node (lf 141304358953151) (lf 6272559594774731063308) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 85232590957989897477251082) (lf 8486204919017992585240) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1630279) (lf 1116994970223198266) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 1130517866014703642) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244321) (lf 7674593213570546450452) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 1026904285038542872) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 9150611991234194735176) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742821) (lf 134703329247300) (lf 7315742821) (lf 7315742821)) (node (lf 3391835) (lf 8191291199919214952470) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3359083) (lf 999900282681540634) (lf 548883)) (node (lf 1035923583015338118) (lf 1116978477548339228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 9150621000632472748108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017630414) (lf 1130512371275055172) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1155211) (lf 102266125213754) (lf 8781587019075087368230) (lf 1155211)) (node (lf 12819259559) (lf 136352328155256) (lf 12819259559) (lf 12819259559)) (node (lf 12618104422855913029654) (lf 1103464381204840456) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 1693419988264583272) (lf 101164196823048) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 83417800140907063963435012) (lf 123154362794068) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115691421881) (lf 1117012562409111604) (lf 106115691421881) (lf 106115691421881)) (node (lf 9371954918371161129118) (lf 1130512368053829652) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3252619) (lf 738667307118886924) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186389) (lf 1116976278525083672) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259986953) (lf 139650862661716) (lf 57729259986953) (lf 57729259986953)) (node (lf 127008828350631) (lf 1130496975964553252) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506485) (lf 8781695095570539806740) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3252619) (lf 114361557975072) (lf 1597587)) (node (lf 1342130966965346314) (lf 900805693018800156) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 14966989007) (lf 125351439925332) (lf 14966989007) (lf 14966989007)) (node (lf 1007735) (lf 1130534361642156102) (lf 1007735) (lf 1007735))) (node (node (lf 112711552966797) (lf 123154362794036) (lf 909835988728627270) (lf 112711552966797)) (node (lf 136352328261784) (lf 1008926174841929818) (lf 136352328261784) (lf 136352328261784)) (node (lf 8120868889) (lf 1130511267736879112) (lf 8120868889) (lf 8120868889)) (node (lf 2056411) (lf 8781397851398063046664) (lf 2056411) (lf 2056411))) (node (node (lf 711652314142883974) (lf 1117015861950873696) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13624729795) (lf 981890284366020666) (lf 13624729795) (lf 13624729795)) (node (lf 140752589652176) (lf 134702523662358) (lf 140752589652176) (lf 140752589652176)) (node (lf 3211535) (lf 8560181039900245147660) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 1144019868669952024) (lf 4228112411) (lf 4228112411)) (node (lf 114912455598217) (lf 139650862661738) (lf 114912455598217) (lf 114912455598217)) (node (lf 860263) (lf 101166210785318) (lf 860263) (lf 860263)) (node (lf 3260741) (lf 8560027923010472411158) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 999900283352629284) (lf 13221568645)) (node (lf 1062944631225090188) (lf 9150611967044938924060) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573321) (lf 9371981937213971415130) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056439) (lf 1103512766159634536) (lf 2056439) (lf 2056439))) (node (node (lf 1695879) (lf 1116994971498381370) (lf 8781541996272953114686) (lf 1695879)) (node (lf 9224227824150619963546) (lf 139649520484458) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350219) (lf 666609718919331852) (lf 122610379350219) (lf 122610379350219)) (node (lf 1941693) (lf 8560181037701221892104) (lf 1941693) (lf 1941693))) (node (node (lf 828746454143238280) (lf 136348770959466) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907571876035) (lf 8265123232001670463546) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678058756990325784612) (lf 137999044313114) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3326231) (lf 7674539170375017906196) (lf 3326231) (lf 3326231))) (node (node (lf 10625756950164884652056) (lf 1116976278525345816) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 99740291179273090748661770) (lf 8265123239698251857992) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080077512) (lf 1103512761730449446) (lf 136355080077512) (lf 136355080077512)) (node (lf 3211601) (lf 8560145016600784257046) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 83571944095768) (lf 891813892429758502) (lf 1122313)) (node (lf 1466531) (lf 136350985551924) (lf 1466531) (lf 1466531)) (node (lf 679955) (lf 1144039658134257764) (lf 679955) (lf 679955)) (node (lf 2040053) (lf 5682272789415183171592) (lf 2040053) (lf 2040053))) (node (node (lf 82814444134824463330082835) (lf 136352327884920) (lf 8781587036667273412678) (lf 82814444134824463330082835)) (node (lf 106115691405487) (lf 1117002666804314164) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832738461) (lf 1130525561656688652) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099734106302) (lf 7305577262904345001996) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 120407060603027) (lf 837764098891923480) (lf 120407060603027) (lf 120407060603027)) (node (lf 127007486189767) (lf 109964048367688) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616103) (lf 137999715434528) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227943) (lf 999900282278887444) (lf 3227943) (lf 3227943))) (node (node (lf 8338730055520019054755) (lf 1116976278525526040) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 1117002666804592712) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 134704134553680) (lf 7315693645) (lf 7315693645)) (node (lf 3539291) (lf 8781650060673777647638) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3506539) (lf 8191246166121964421146) (lf 1138821)) (node (lf 319497) (lf 837755299711893532) (lf 319497) (lf 319497)) (node (lf 5436465227) (lf 1008926169741606996) (lf 5436465227) (lf 5436465227)) (node (lf 1144045712428351662) (lf 1103512763743715396) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1155085) (lf 125355869397092) (lf 1044936280029069354) (lf 1155085)) (node (lf 16577454231) (lf 1026930677746794568) (lf 16577454231) (lf 16577454231)) (node (lf 696345) (lf 137997836353544) (lf 696345) (lf 696345)) (node (lf 141303956185273) (lf 6272631650169745866760) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86321931657349) (lf 136348502523988) (lf 86321931657349) (lf 86321931657349)) (node (lf 140750441922748) (lf 1144037459110920244) (lf 140750441922748) (lf 140750441922748)) (node (lf 6510338129) (lf 1130517865612050452) (lf 6510338129) (lf 6510338129)) (node (lf 3178761) (lf 936825693675978764) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 837753099212242968) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4899512329) (lf 119859653197914) (lf 4899512329) (lf 4899512329)) (node (lf 9076870068535266394310) (lf 1130511269615927332) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 7674539171474529533974) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3449251) (lf 936857579513495584) (lf 872488965)) (node (lf 102816082649251) (lf 9150485866255372320796) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 1117019159478976596) (lf 16040714443) (lf 16040714443)) (node (lf 1007715) (lf 1130525565817438282) (lf 1007715) (lf 1007715))) (node (node (lf 647199) (lf 136347495333899) (lf 1071965575314260038) (lf 647199)) (node (lf 34638576050203) (lf 1144034163663290458) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120770585) (lf 1130514566271811592) (lf 8120770585) (lf 8120770585)) (node (lf 2105595) (lf 882806691161735176) (lf 2105595) (lf 2105595))) (node (node (lf 1677910037) (lf 1035953265466703883) (lf 1677910037) (lf 1677910037)) (node (lf 15235375299) (lf 1116998273187381306) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 1130511268676403222) (lf 7181492323) (lf 7181492323)) (node (lf 3326223) (lf 675621310113693716) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 900803495471939608) (lf 6375858207) (lf 6375858207)) (node (lf 936859236700815496) (lf 8265060189303468556360) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 860261) (lf 1130507971215212582) (lf 860261) (lf 860261)) (node (lf 3227975) (lf 8191102048734865047574) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 3473791) (lf 7305793448880598712356) (lf 11074183301)) (node (lf 11745452199) (lf 1116978477548781596) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 1026943867457142880) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056419) (lf 5682227753418909384712) (lf 2056419) (lf 2056419))) (node (node (lf 7600842271574581133446) (lf 12885590027) (lf 7674737355146901635140) (lf 7600842271574581133446)) (node (lf 12685107373) (lf 1008908577555300404) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 137998104789004) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826975227967) (lf 8191291192222633558024) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 101165338640520) (lf 774704908015468568) (lf 101165338640520) (lf 101165338640520)) (node (lf 125907571875973) (lf 8412724206189379584058) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474425509) (lf 138001058578458) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277083) (lf 747678904554356756) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 9150566928849641881624) (lf 1335331) (lf 1335331)) (node (lf 120410416455883) (lf 9371927884122838220872) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 1130511270018580522) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424597) (lf 8560172038198548529174) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110511187370117) (lf 1116976279532273688) (lf 1044936279760633894) (lf 110511187370117)) (node (lf 1387172460461703204) (lf 981886984891613242) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569875) (lf 9372063008604333998182) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 828744803935240200) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 109960223162440) (lf 8560289160376162697290) (lf 14161191059)) (node (lf 12953575583) (lf 1117004865827602484) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701915) (lf 1130485979774369812) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249067257) (lf 8559955859918876213260) (lf 17249067257) (lf 17249067257))) (node (node (lf 8043492070650799079562) (lf 981879286968041496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1035941177416278150) (lf 109964048547912) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108203214782563847118798886) (lf 16845832224) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457321) (lf 7674728321559367811092) (lf 3457321) (lf 3457321))) (node (node (lf 125905692565637) (lf 105564660269084) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124497688531337228) (lf 1026932871938080844) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 130307430383788) (lf 138004280049768) (lf 130307430383788) (lf 130307430383788)) (node (lf 3490145) (lf 855768595756744730) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 828753601236353050) (lf 155653)) (node (lf 1026915284114751620) (lf 94568469839900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 8412724216084984234060) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 1130514569895690302) (lf 8523735143) (lf 8523735143))) (node (node (lf 900803497552822404) (lf 85770967089180) (lf 7674737338654227218470) (lf 900803497552822404)) (node (lf 12416606375) (lf 109964049088584) (lf 12416606375) (lf 12416606375)) (node (lf 778311) (lf 138001460928574) (lf 778311) (lf 778311)) (node (lf 17114800375) (lf 8191029983444245594120) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161240211) (lf 1117002667811340360) (lf 14161240211) (lf 14161240211)) (node (lf 12819325087) (lf 126450682986548) (lf 12819325087) (lf 12819325087)) (node (lf 140202833862875) (lf 1130493676355878932) (lf 140202833862875) (lf 140202833862875)) (node (lf 17248821441) (lf 8781325796003048243212) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888236565) (lf 900803493190074392) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729259987013) (lf 1117004870659801164) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777095) (lf 114357061681184) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260715) (lf 8560199058696801173524) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204359) (lf 3457393) (lf 8781650062872800903194) (lf 1204359)) (node (lf 7046733833) (lf 1008911880117026844) (lf 7046733833) (lf 7046733833)) (node (lf 6375989323) (lf 1144034160575987796) (lf 6375989323) (lf 6375989323)) (node (lf 893009) (lf 1130517868967493702) (lf 893009) (lf 893009))) (node (node (lf 1207006483456303114) (lf 136350985551879) (lf 8781650071668893925418) (lf 1207006483456303114)) (node (lf 1107986675349635222) (lf 112161729626188) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 598041) (lf 1103475376321282056) (lf 598041) (lf 598041)) (node (lf 1153058410180968632) (lf 7674584199774221926408) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85771907383428) (lf 1117012562409111563) (lf 85771907383428) (lf 85771907383428)) (node (lf 5033730115) (lf 1117019159478976564) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 1130488178931875862) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178765) (lf 936849886958714892) (lf 3178765) (lf 3178765))) (node (node (lf 990895282651824268) (lf 918839887301017624) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 114912455614661) (lf 123158188081248) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870067985174806694) (lf 1130517866685792292) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277119) (lf 855766396733489174) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 1044957166320730144) (lf 2483134469)) (node (lf 95119232770189) (lf 1026906483659014172) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1008926170412744794) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 1130531063778312272) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 102263641767994) (lf 1044949475108126800) (lf 1433745)) (node (lf 11585104749883086422042) (lf 1144037462198173792) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 1130525561388253192) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105581) (lf 1044936277747367944) (lf 2105581) (lf 2105581))) (node (node (lf 2214797333) (lf 1144039658738401380) (lf 2214797333) (lf 2214797333)) (node (lf 55531042054213) (lf 8412616119798322495546) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 1103496267982045206) (lf 15504007363) (lf 15504007363)) (node (lf 3277077) (lf 7674521155976508391444) (lf 3277077) (lf 3277077))) (node (node (lf 14966579351) (lf 8412634115505134338072) (lf 14966579351) (lf 14966579351)) (node (lf 1663051) (lf 981894675970031688) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 1103492970520854566) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244363) (lf 936849887629803542) (lf 3244363) (lf 3244363)))) (node (node (node (lf 188423) (lf 83571943833624) (lf 8560226089090658467876) (lf 188423)) (node (lf 16040583343) (lf 109962706092084) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 1117015860944126048) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1728691) (lf 666607513789169672) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 125357211607140) (lf 8560226106682844512324) (lf 1204243)) (node (lf 1564735) (lf 123158187999284) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 1130507969470382092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902398014) (lf 666609712812425228) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50031738707987) (lf 8043483061248158040088) (lf 50031738707987) (lf 50031738707987)) (node (lf 1026930679425286276) (lf 1035930175990972474) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 909811795379175450) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522845) (lf 6125057704176870785044) (lf 3522845) (lf 3522845))) (node (node (lf 12013838499) (lf 9150593950447406153752) (lf 12013838499) (lf 12013838499)) (node (lf 981896882577490058) (lf 9371954905720602493000) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 109412288167125515646877738) (lf 1130531061228175402) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3211609) (lf 8781541974282720559126) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548871) (lf 3408231) (lf 8191120065332397817882) (lf 548871)) (node (lf 11745419427) (lf 1026906483658752028) (lf 11745419427) (lf 11745419427)) (node (lf 8707854109071898132676) (lf 9150611993433217990732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438291535) (lf 1130531062570352702) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 221195) (lf 1116978477548142603) (lf 8781559997477323096102) (lf 221195)) (node (lf 12416508055) (lf 125357211877476) (lf 12416508055) (lf 12416508055)) (node (lf 6376022087) (lf 1130480481410842632) (lf 6376022087) (lf 6376022087)) (node (lf 2089207) (lf 8191047997842755108872) (lf 2089207) (lf 2089207))) (node (node (lf 46731190542357) (lf 1117004866834595916) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325167) (lf 1008926169741606964) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621479630) (lf 134702523645972) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195139) (lf 7305604284502109274124) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635348) (lf 1026904284635496472) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 44535120453641) (lf 126456722931796) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608413863) (lf 138004682096672) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391797) (lf 8781587009179482718228) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3424627) (lf 107764488110112) (lf 1335435)) (node (lf 58827831861283) (lf 1116998271174115356) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449862223) (lf 1117015860944044116) (lf 7449862223) (lf 7449862223)) (node (lf 958563) (lf 1103509465343000646) (lf 958563) (lf 958563))) (node (node (lf 95118293049477) (lf 12886007860) (lf 936856486981271620) (lf 95118293049477)) (node (lf 16711688377) (lf 11543593044) (lf 16711688377) (lf 16711688377)) (node (lf 6510256153) (lf 1103486371437723656) (lf 6510256153) (lf 6510256153)) (node (lf 1007707) (lf 7305658325498614562824) (lf 1007707) (lf 1007707))) (node (node (lf 10268893331) (lf 1035951066443415563) (lf 10268893331) (lf 10268893331)) (node (lf 13624713411) (lf 1144050653250650164) (lf 13624713411) (lf 13624713411)) (node (lf 140752589668572) (lf 1103473178237517846) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293453) (lf 7305793435686459179020) (lf 3293453) (lf 3293453))) (node (node (lf 4228128799) (lf 1026926278358106136) (lf 4228128799) (lf 4228128799)) (node (lf 114912455614601) (lf 126456722964582) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274597) (lf 1103512761596231716) (lf 7047274597) (lf 7047274597)) (node (lf 3178821) (lf 6125057705276382412822) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 8560036937906308562980) (lf 9463472261)) (node (lf 130303739076749) (lf 9150566931048665137180) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292552) (lf 9150612001129799385178) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2007267) (lf 1103509466953613406) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 102263910383674) (lf 1071984267011932264) (lf 1695883)) (node (lf 102816351084699) (lf 126455380787302) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696389844702937114) (lf 1130534357481406472) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2007261) (lf 8560172030501967134728) (lf 2007261) (lf 2007261))) (node (node (lf 101715094462613) (lf 1144040757645852683) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926681079912863791333380) (lf 9150503897146556252218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 1103509462121775126) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 6125012668180596998164) (lf 3227927) (lf 3227927))) (node (node (lf 53328528793625) (lf 1026904284635758616) (lf 53328528793625) (lf 53328528793625)) (node (lf 58829979639883) (lf 109958277005384) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080093924) (lf 1130525563401519142) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457357) (lf 7231979443291280621590) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 105563317952536) (lf 8781415882289246978086) (lf 1237127)) (node (lf 3959840803) (lf 123156845822004) (lf 3959840803) (lf 3959840803)) (node (lf 6107603027) (lf 9150621013826612281444) (lf 6107603027) (lf 6107603027)) (node (lf 958565) (lf 7305577260705321746440) (lf 958565) (lf 958565))) (node (node (lf 3422740499) (lf 12885770247) (lf 8781560015069509140550) (lf 3422740499)) (node (lf 174830805049374) (lf 109956800512052) (lf 174830805049374) (lf 174830805049374)) (node (lf 14832853149) (lf 1130514566540247052) (lf 14832853149) (lf 14832853149)) (node (lf 141304358756543) (lf 828743704692031500) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 85232590957989897410068490) (lf 702645111867277336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6912811079) (lf 1144016568390074426) (lf 6912811079) (lf 6912811079)) (node (lf 9003074085041038983332) (lf 1130525562596212762) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277089) (lf 7674611227969055965204) (lf 3277089) (lf 3277089))) (node (node (lf 15235080355) (lf 9150611964845915668504) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 1035937872572366920) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742797) (lf 134703463465030) (lf 7315742797) (lf 7315742797)) (node (lf 3440987) (lf 8560226081394077073430) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3391851) (lf 1044936278955327514) (lf 548899)) (node (lf 319525) (lf 864793393505976348) (lf 319525) (lf 319525)) (node (lf 8707854107422429315212) (lf 1117004865827848268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017630382) (lf 1103496271069052996) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1269899) (lf 11543830612) (lf 8781650069469870669862) (lf 1269899)) (node (lf 12819259543) (lf 139650863038590) (lf 12819259543) (lf 12819259543)) (node (lf 794709) (lf 1130485978969063432) (lf 794709) (lf 794709)) (node (lf 141303956300009) (lf 891787497707929608) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 83418980732527781374738436) (lf 123154631229524) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115624304824) (lf 1144034160575987764) (lf 106115624304824) (lf 106115624304824)) (node (lf 1144037465621381278) (lf 1130514567077117972) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3350935) (lf 101164465258508) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230805) (lf 1143997876691959832) (lf 121506572230805) (lf 121506572230805)) (node (lf 5436416069) (lf 1008926176184107098) (lf 5436416069) (lf 5436416069)) (node (lf 135805726941383) (lf 134702523777060) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522869) (lf 693636808134836246) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3375481) (lf 122058139484192) (lf 1597603)) (node (lf 10994736881380117200906) (lf 8043681221830785957916) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040730831) (lf 1117018059967332436) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 936859781019861066) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 123154631229492) (lf 936857586492899398) (lf 6346382602072256233604)) (node (lf 1531963) (lf 1026940573351444570) (lf 1531963) (lf 1531963)) (node (lf 8120967241) (lf 1103490769484300296) (lf 8120967241) (lf 8120967241)) (node (lf 2056379) (lf 828755799051681800) (lf 2056379) (lf 2056379))) (node (node (lf 1253401) (lf 1117015860944044043) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 1008911882130292794) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 138001058545686) (lf 1859683) (lf 1859683)) (node (lf 3244303) (lf 8781541968785162420236) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 900803493995544600) (lf 6375596059) (lf 6375596059)) (node (lf 128106595131529) (lf 1144050657679884408) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032807) (lf 134702523793446) (lf 8121032807) (lf 8121032807)) (node (lf 3342661) (lf 828753600967917590) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 1044936279626416164) (lf 10000375941)) (node (lf 1062952877763674252) (lf 1035913683316555804) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085556937) (lf 1117012562409242714) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 1130534363923857512) (lf 2023651) (lf 2023651))) (node (node (lf 1433759) (lf 109964048785480) (lf 7674755366246876266558) (lf 1433759)) (node (lf 9224218816401005428890) (lf 1144050656337707128) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610379350171) (lf 1130484879725854732) (lf 122610379350171) (lf 122610379350171)) (node (lf 1810621) (lf 8781541966586139164680) (lf 1810621) (lf 1810621))) (node (node (lf 84122707067016) (lf 139647037456490) (lf 84122707067016) (lf 84122707067016)) (node (lf 125907840311491) (lf 981886980462428218) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076771388835266596) (lf 1130493676758532122) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162395) (lf 8559982885914686996500) (lf 3162395) (lf 3162395))) (node (node (lf 1297089471455674396) (lf 1143997876692221976) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 99740291233317385855918090) (lf 8412697192288196706376) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030211084363) (lf 1130534359494672422) (lf 61030211084363) (lf 61030211084363)) (node (lf 3244369) (lf 8781505945485701529622) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4899020805) (lf 1008889888475185176) (lf 909828290939273254) (lf 4899020805)) (node (lf 1466515) (lf 139649520484404) (lf 1466515) (lf 1466515)) (node (lf 6107586627) (lf 9372063007504822370404) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 675614713043927048) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 139650862735486) (lf 8781650087062056714310) (lf 10134659219)) (node (lf 106115691405471) (lf 112155823800372) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 1103512759985618956) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 7453151215494289850380) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 120409073885339) (lf 105564660236312) (lf 120409073885339) (lf 120409073885339)) (node (lf 927851487757353094) (lf 1008916280579457096) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273252903) (lf 137999849668640) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260711) (lf 1044936278552674324) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 1143997876692402200) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386436) (lf 1144024264971468872) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676941) (lf 138002669437008) (lf 15906676941) (lf 15906676941)) (node (lf 3277151) (lf 8781695096670051434518) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 8560181047596826542106) (lf 1204357)) (node (lf 860199) (lf 9150422815860589019164) (lf 860199) (lf 860199)) (node (lf 5436465223) (lf 1026940568519524436) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712428351662) (lf 1130534361507938372) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 42333143932933) (lf 126455381024870) (lf 7674737340853250474026) (lf 42333143932933)) (node (lf 16577257623) (lf 1117002670294368328) (lf 16577257623) (lf 16577257623)) (node (lf 794697) (lf 1103472077786349576) (lf 794697) (lf 794697)) (node (lf 1153058410315284712) (lf 828752500516749320) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 702645114753925252) (lf 136347495596043) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 140750441922744) (lf 1035953265466703924) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510338081) (lf 1103509461987557396) (lf 6510338081) (lf 6510338081)) (node (lf 3211529) (lf 7231862344203410636812) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 8264979098121896673304) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259970569) (lf 1117012567241195610) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266394278) (lf 1103490771363348516) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506491) (lf 8559982887014198624278) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1044943972181000224) (lf 1409359877)) (node (lf 783720904639398026) (lf 918820091528314908) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 1144040757645852756) (lf 14966972615) (lf 14966972615)) (node (lf 1007699) (lf 1130534361910591562) (lf 1007699) (lf 1007699))) (node (node (lf 1216014782356865030) (lf 136348770959412) (lf 999910180299456586) (lf 1216014782356865030)) (node (lf 32439015923739) (lf 1026943871886327904) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900407449651839000) (lf 1103496267042521096) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2056429) (lf 891813890416492552) (lf 2056429) (lf 2056429))) (node (node (lf 18143619768329) (lf 125353654567012) (lf 18143619768329) (lf 18143619768329)) (node (lf 8338874188302428700867) (lf 1144019870951653434) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181459523) (lf 1103490770423824406) (lf 7181459523) (lf 7181459523)) (node (lf 3424531) (lf 6124994653782087483412) (lf 3424531) (lf 3424531))) (node (node (lf 10671579287) (lf 9150485864056349065240) (lf 10671579287) (lf 10671579287)) (node (lf 8560226109437932765320) (lf 8412634141893413404744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121032805) (lf 1103489671985922086) (lf 8121032805) (lf 8121032805)) (node (lf 3260743) (lf 7674611229068567592982) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 7674728330355460833316) (lf 13221666949)) (node (lf 12819226795) (lf 1144000075715657756) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322191048) (lf 9150612004428334268512) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056403) (lf 630578716770140168) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 12886040660) (lf 8191246189211708604484) (lf 9731940489)) (node (lf 12685107357) (lf 1116994970222805044) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 1130493675819008012) (lf 120410684874907) (lf 120410684874907)) (node (lf 69826975096895) (lf 8560226073697495678984) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 101165338624136) (lf 864776900562878488) (lf 101165338624136) (lf 101165338624136)) (node (lf 125907840311429) (lf 8486511182484352008250) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 1130507970409906202) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293467) (lf 101165002129428) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 9371927857734559154200) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 8412724213885960978504) (lf 120410282221763) (lf 120410282221763)) (node (lf 58830516477995) (lf 1130512369530224682) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473749) (lf 8781532967083465801750) (lf 3473749) (lf 3473749)))) (node (node (node (lf 110511187435657) (lf 1116976279800709144) (lf 1071957877524906022) (lf 110511187435657)) (node (lf 1387172460461703188) (lf 1026922981165400122) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 119860928987282) (lf 1144050653250650218) (lf 119860928987282) (lf 119860928987282)) (node (lf 991351) (lf 7231799291609604079624) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 1008916276754251848) (lf 8781695125257353756746) (lf 10403111059)) (node (lf 17114341567) (lf 1144026463994478644) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 1130488178797658132) (lf 8523620447) (lf 8523620447)) (node (lf 17249067233) (lf 8781316788803793485836) (lf 17249067233) (lf 17249067233))) (node (node (lf 8043618172539944263818) (lf 1008900884732313624) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1035941177349128326) (lf 1117002671636545608) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777123) (lf 138001460477984) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522857) (lf 7674737328758622568468) (lf 3522857) (lf 3522857))) (node (node (lf 94569074278532) (lf 918828892453175324) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 112157300260940) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 130854232694894) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 882790193923620890) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 7305658335394219212826) (lf 286725)) (node (lf 125355869642884) (lf 1116987276057837596) (lf 125355869642884) (lf 125355869642884)) (node (lf 121510062301325) (lf 9150593979034708475980) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 1103496270666399806) (lf 8523735119) (lf 8523735119))) (node (node (lf 900803498022609030) (lf 85770967351324) (lf 8191246172719034187814) (lf 900803498022609030)) (node (lf 12416606359) (lf 12886310996) (lf 12416606359) (lf 12416606359)) (node (lf 778263) (lf 138001997799494) (lf 778263) (lf 778263)) (node (lf 16712130791) (lf 8559964864919107715080) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 1117002668079775816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325179) (lf 7114227764) (lf 17114325179) (lf 17114325179)) (node (lf 123710025195679) (lf 1103473178103300116) (lf 123710025195679) (lf 123710025195679)) (node (lf 1157564758855778496) (lf 6051225687487578062860) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 18143888236557) (lf 918817891967991832) (lf 18143888236557) (lf 18143888236557)) (node (lf 40136939708425) (lf 119859653066836) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777063) (lf 138002668584992) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309867) (lf 8781559987581718446100) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3482023) (lf 747687700647411744) (lf 1335431)) (node (lf 860169) (lf 1026926278626541596) (lf 860169) (lf 860169)) (node (lf 7449731147) (lf 1026943867054456916) (lf 7449731147) (lf 7449731147)) (node (lf 860241) (lf 999907976779907142) (lf 860241) (lf 860241))) (node (node (lf 95118293082253) (lf 136350985674872) (lf 936853188446388286) (lf 95118293082253)) (node (lf 1107989974287171734) (lf 1117004869317623884) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 991257) (lf 1130496974085505032) (lf 991257) (lf 991257)) (node (lf 2056315) (lf 8560027915313891016712) (lf 2056315) (lf 2056315))) (node (node (lf 85772108734596) (lf 1117012563684425818) (lf 85772108734596) (lf 85772108734596)) (node (lf 5033746499) (lf 1144040757645852724) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490641) (lf 137998775877654) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195149) (lf 999900281742016524) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 105563317501976) (lf 1302559) (lf 1302559)) (node (lf 128106595147973) (lf 1117015865776078944) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1103503965503078436) (lf 1908841) (lf 1908841)) (node (lf 3309887) (lf 936831191234117654) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 828753601907441700) (lf 4630618117)) (node (lf 130303739125925) (lf 1035913683047972892) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448841) (lf 9150593986731289870426) (lf 5436448841) (lf 5436448841)) (node (lf 111830139851395718072385586) (lf 1071971068376105040) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695889) (lf 1008908577555300359) (lf 1071971072872398928) (lf 1695889)) (node (lf 105016045559963) (lf 125355869159524) (lf 105016045559963) (lf 105016045559963)) (node (lf 50033349713947) (lf 1103509461182251016) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105565) (lf 1071957875511640072) (lf 2105565) (lf 2105565))) (node (node (lf 1677893641) (lf 126450951569419) (lf 1677893641) (lf 1677893641)) (node (lf 55531042086981) (lf 900822187169611834) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1130517865746268182) (lf 15504007331) (lf 15504007331)) (node (lf 3326229) (lf 8559964871516177481748) (lf 3326229) (lf 3326229))) (node (node (lf 14966841503) (lf 9150503878454858579992) (lf 14966841503) (lf 14966841503)) (node (lf 50033081294923) (lf 1008916274136907848) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608659657) (lf 1130514568285077542) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293515) (lf 999900282413105174) (lf 3293515) (lf 3293515)))) (node (node (node (lf 319495) (lf 837753102634795032) (lf 8781587017975575740452) (lf 319495)) (node (lf 1071961176664260774) (lf 112161729380404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1008921229187940496) (lf 1144037459111002208) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9224480056518695862450) (lf 6051198663690790535176) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 126456723202150) (lf 8781650085962545086532) (lf 1543675923)) (node (lf 69823216705567) (lf 12885770292) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956382669815962) (lf 1130511268005314572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544365527102) (lf 6051198665889813790732) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 85231410240267290920763402) (lf 8264843990133075312664) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026932878448541828) (lf 9150620990736868098106) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229092) (lf 1130514567479771162) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178785) (lf 7674584206371291693076) (lf 3178785) (lf 3178785))) (node (node (lf 15235063971) (lf 9371954879332323426328) (lf 15235063971) (lf 15235063971)) (node (lf 981897982089117834) (lf 8486529204579442917448) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 1130534359763107882) (lf 1941613) (lf 1941613)) (node (lf 3277145) (lf 7674755344256643710998) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3424615) (lf 8781415875692177211418) (lf 155659)) (node (lf 15503515811) (lf 1035913683047710748) (lf 15503515811) (lf 15503515811)) (node (lf 8117504253868195217548) (lf 9371972922318135263308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773452495) (lf 1130534361105285182) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 352267) (lf 1116978478823964700) (lf 8191291208715307974694) (lf 352267)) (node (lf 16577405095) (lf 126456723505254) (lf 16577405095) (lf 16577405095)) (node (lf 7986733127) (lf 1103463281693196296) (lf 7986733127) (lf 7986733127)) (node (lf 2023655) (lf 738665108095631368) (lf 2023655) (lf 2023655))) (node (node (lf 46732801155093) (lf 1117004867103031372) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325151) (lf 1026940568519524404) (lf 17114325151) (lf 17114325151)) (node (lf 1008928926708908190) (lf 138001058529300) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3219847) (lf 7674539165976971395084) (lf 3219847) (lf 3219847))) (node (node (lf 1279038238836817932) (lf 1035911484024455192) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7047028807) (lf 12885770324) (lf 7047028807) (lf 7047028807)) (node (lf 131407143526599) (lf 1103473179177041956) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424565) (lf 8560289130689348747284) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3473779) (lf 108863999754272) (lf 1597579)) (node (lf 1342104577679573002) (lf 1144019868938387484) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 14027448523) (lf 1144037459110920276) (lf 14027448523) (lf 14027448523)) (node (lf 958547) (lf 1130531063107223622) (lf 958547) (lf 958547))) (node (node (lf 112710479093893) (lf 12886040628) (lf 999906881764573252) (lf 112710479093893)) (node (lf 16711622809) (lf 136350985551956) (lf 16711622809) (lf 16711622809)) (node (lf 8120868937) (lf 1130507969201946632) (lf 8120868937) (lf 8120868937)) (node (lf 1007675) (lf 7674593206973476683784) (lf 1007675) (lf 1007675))) (node (node (lf 10671562903) (lf 123154362876000) (lf 10671562903) (lf 10671562903)) (node (lf 14161584323) (lf 900825491073204282) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564942032) (lf 1130494776001740822) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326221) (lf 7674737324360576057356) (lf 3326221) (lf 3326221))) (node (node (lf 6375612447) (lf 105563317682200) (lf 6375612447) (lf 6375612447)) (node (lf 128106595147913) (lf 1117019164310962278) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032807) (lf 1130534359360454692) (lf 8121032807) (lf 8121032807)) (node (lf 3195205) (lf 7231862349700968775702) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 891813892295540772) (lf 10000343173)) (node (lf 846771849111306380) (lf 9371927859933582409756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912858317001) (lf 9371972930014716657754) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007251) (lf 1071978764957499486) (lf 2007251) (lf 2007251))) (node (node (lf 1302663) (lf 1116994971229945914) (lf 7674737351848366751806) (lf 1302663)) (node (lf 9224227824150620029098) (lf 1144040760733057126) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696388194831515674) (lf 666609718516678668) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2007229) (lf 7674737322161552801800) (lf 2007229) (lf 2007229))) (node (node (lf 101715094462601) (lf 136348502524010) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681115941660810297348) (lf 1008908577555513402) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280644) (lf 1130531059885998102) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 7231817312605183361044) (lf 3277079) (lf 3277079))) (node (node (lf 53328528777241) (lf 1035911484024717336) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979607107) (lf 1117002666804412488) (lf 58829979607107) (lf 58829979607107)) (node (lf 128108541542600) (lf 1103509463195516966) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490125) (lf 7305766419586253045782) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 900803497418096664) (lf 855785095410728998) (lf 1368199)) (node (lf 3959840787) (lf 125355869110324) (lf 3959840787) (lf 3959840787)) (node (lf 745555) (lf 9371981942711529554020) (lf 745555) (lf 745555)) (node (lf 958549) (lf 7674512142180183867400) (lf 958549) (lf 958549))) (node (node (lf 3422773267) (lf 136352327852152) (lf 8191291226307494019142) (lf 3422773267)) (node (lf 1432213954964701214) (lf 981894675969933364) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 15101305037) (lf 936825696159399948) (lf 15101305037) (lf 15101305037)) (node (lf 140203773386943) (lf 7010429357724455305228) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102815008792731) (lf 9150287705672744402968) (lf 102815008792731) (lf 102815008792731)) (node (lf 98531217785703672605851654) (lf 9372062984415078187066) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1130531060154433562) (lf 1892455) (lf 1892455)) (node (lf 3293473) (lf 891813891221798932) (lf 3293473) (lf 3293473))) (node (node (lf 12013887651) (lf 9150620972045170425880) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 9150620998433449492552) (lf 42336231399437) (lf 42336231399437)) (node (lf 893029) (lf 138001998348358) (lf 893029) (lf 893029)) (node (lf 3473755) (lf 8781587010278994346006) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 7453340374375221149722) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 7527109337371195686940) (lf 2617548809) (lf 2617548809)) (node (lf 8707854109071898083468) (lf 1144026463994724428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407076245678) (lf 1130525565414785092) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1400971) (lf 11543863380) (lf 936849888971980842) (lf 1400971)) (node (lf 12013854871) (lf 109962706190408) (lf 12013854871) (lf 12013854871)) (node (lf 696393) (lf 1130488177992351752) (lf 696393) (lf 696393)) (node (lf 141303956299961) (lf 936823494652723208) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 83418980840614172431630340) (lf 125353386082388) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1153027620231151800) (lf 123152416636980) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1144036915530023070) (lf 936830094205911060) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3482023) (lf 882782497342226444) (lf 3482023) (lf 3482023))) (node (node (lf 103914386137229) (lf 864793393237540888) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120437257) (lf 1026940574693621850) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941351) (lf 138001058660388) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359035) (lf 7010456384819777716246) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 127555697704992) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 8265042150715703230492) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 1144039658134208596) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 1130517869235929162) (lf 974931) (lf 974931))) (node (node (lf 7526974222789667537028) (lf 126450682724363) (lf 999907981276201030) (lf 7526974222789667537028)) (node (lf 34638576115755) (lf 119858311020634) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510157849) (lf 1130512367248523272) (lf 6510157849) (lf 6510157849)) (node (lf 1007725) (lf 7674611221371986198536) (lf 1007725) (lf 1007725))) (node (node (lf 18143619768341) (lf 1117015862219309152) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235342531) (lf 1035933479894564922) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 1130507970141470742) (lf 6913040483) (lf 6913040483)) (node (lf 3260687) (lf 8191291194421656813580) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 8043681219631762702360) (lf 4228112407) (lf 4228112407)) (node (lf 128107132035209) (lf 918844280784126024) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032805) (lf 101166210834470) (lf 8121032805) (lf 8121032805)) (node (lf 3162439) (lf 7305658333195195957270) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 1071957877390688292) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 9150620974244193681436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724066449) (lf 1144034160576118874) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 12885590023) (lf 8781587032269226901566) (lf 1695903)) (node (lf 9224227823600260169882) (lf 900822184887795764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066955) (lf 1130485979237498892) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445858999802391134396) (lf 7674755336560062316552) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 101165338640532) (lf 1144050653854679160) (lf 101165338640532) (lf 101165338640532)) (node (lf 125907840344261) (lf 9150566947541339553850) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304034852) (lf 1130494776270176282) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195163) (lf 8781343814799604269076) (lf 3195163) (lf 3195163))) (node (node (lf 1297089471455674392) (lf 8412697165899917639704) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 99740291233317385788735498) (lf 981894677043822664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 59930564976683) (lf 138001058709546) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342673) (lf 7305793441184017317910) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4899151881) (lf 1026904286984699928) (lf 936849888703545382) (lf 4899151881)) (node (lf 12550824099) (lf 105565599924282) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 1117019159479009382) (lf 6107586579) (lf 6107586579)) (node (lf 2023543) (lf 6051207670890045292552) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 918844280247222279) (lf 8781695123058330501190) (lf 10403094675)) (node (lf 140200686117051) (lf 1008918473160097844) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510338139) (lf 1130534357749841932) (lf 6510338139) (lf 6510338139)) (node (lf 9445881521099197104318) (lf 7674512144379207122956) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 120409073868947) (lf 900814493675225112) (lf 120409073868947) (lf 120409073868947)) (node (lf 8486430125394151096454) (lf 1026930679088971848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 138000118136864) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326247) (lf 1071957876316946452) (lf 3326247) (lf 3326247))) (node (node (lf 6778429477) (lf 9372062965723380514840) (lf 6778429477) (lf 6778429477)) (node (lf 12249124497688531386380) (lf 9372062992111659581512) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676909) (lf 138003608961118) (lf 15906676909) (lf 15906676909)) (node (lf 3318163) (lf 738675003700281370) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 8781541976481743814682) (lf 1335429)) (node (lf 7046750217) (lf 900825489059938332) (lf 7046750217) (lf 7046750217)) (node (lf 6376005711) (lf 1035947767908483156) (lf 6376005711) (lf 6376005711)) (node (lf 7449944145) (lf 1130514570432561222) (lf 7449944145) (lf 7449944145))) (node (node (lf 1206980094170578948) (lf 126455380754443) (lf 8560181056392919564330) (lf 1206980094170578948)) (node (lf 855785096216887446) (lf 112161729445964) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 991329) (lf 1130493675550572552) (lf 991329) (lf 991329)) (node (lf 9445854497302812360888) (lf 7010501413119470108680) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 702645114753925252) (lf 136348770959444) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 140750441906360) (lf 125351439925300) (lf 140750441906360) (lf 140750441906360)) (node (lf 53332689952801) (lf 1130531059751780372) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 828753600296828940) (lf 3227913) (lf 3227913))) (node (node (lf 990895282651873428) (lf 837753100688637976) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7047094345) (lf 1144034165005467738) (lf 7047094345) (lf 7047094345)) (node (lf 8781695141208057757862) (lf 1103492970386636836) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522875) (lf 8781343815899115896854) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 1071965570347876384) (lf 2483101701)) (node (lf 837765199746654346) (lf 9150503880653881835548) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040714439) (lf 136347495776340) (lf 16040714439) (lf 16040714439)) (node (lf 1007667) (lf 999913474338046032) (lf 1007667) (lf 1007667))) (node (node (lf 1187979) (lf 139647037456436) (lf 1044946176573243466) (lf 1187979)) (node (lf 11585104751532957909034) (lf 1035951071141085280) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1794139) (lf 1130517864806744072) (lf 1794139) (lf 1794139)) (node (lf 2056413) (lf 909828288926007304) (lf 2056413) (lf 2056413))) (node (node (lf 2214797335) (lf 1117018060974129252) (lf 2214797335) (lf 2214797335)) (node (lf 1613893) (lf 900822185693216826) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 1130512368188047382) (lf 15504023779) (lf 15504023779)) (node (lf 3178773) (lf 828744804740546580) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 9371846792941266337816) (lf 12819095707) (lf 12819095707)) (node (lf 1044945627757707400) (lf 8486421118188385828936) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8121032777) (lf 1130511269750145062) (lf 8121032777) (lf 8121032777)) (node (lf 3342663) (lf 8560054944608236683286) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 702645113813434392) (lf 7674737337554715590692) (lf 13221798021)) (node (lf 16040452267) (lf 9372062967922403770396) (lf 16040452267) (lf 16040452267)) (node (lf 8265082710607389065360) (lf 1035951066711900256) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056371) (lf 7674476113383164837896) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 123158188318816) (lf 8560181070686570725444) (lf 14026940557)) (node (lf 12953559213) (lf 109964048269364) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675210) (lf 1103473177566429196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69826438225983) (lf 8781650052977196253192) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 7379400274593406222360) (lf 1269787) (lf 1269787)) (node (lf 1026932878649893058) (lf 9150593969139103825978) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 130307766132901) (lf 1130511268944838682) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375389) (lf 882786895388737556) (lf 3375389) (lf 3375389))) (node (node (lf 2886000675) (lf 8412724187497681911832) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 8486511190180933402696) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609034) (lf 1130514568553513002) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490133) (lf 7674737329858134196246) (lf 3490133) (lf 3490133)))) (node (node (node (lf 684626317392527492) (lf 1143997877296545816) (lf 7305793449980110340134) (lf 684626317392527492)) (node (lf 11363716796102272647188) (lf 102266124976186) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5704818709) (lf 137997837049864) (lf 5704818709) (lf 5704818709)) (node (lf 8523800679) (lf 7305586267904576503816) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 1008916274136809483) (lf 8560289163674697580624) (lf 12013723795)) (node (lf 140200686117039) (lf 119852807913524) (lf 140200686117039) (lf 140200686117039)) (node (lf 8523604059) (lf 134700106776596) (lf 8523604059) (lf 8523604059)) (node (lf 17249067201) (lf 7305586270103599759372) (lf 17249067201) (lf 17249067201))) (node (node (lf 8043618171440365453450) (lf 1026915283241828376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1646665) (lf 1144024269400817736) (lf 1646665) (lf 1646665)) (node (lf 128108608643271) (lf 138001863180320) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162411) (lf 8560181044298291658772) (lf 3162411) (lf 3162411))) (node (node (lf 125355869642914) (lf 94568469659676) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 1117004865827668044) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960551) (lf 134706147819630) (lf 7449960551) (lf 7449960551)) (node (lf 3375461) (lf 891797393312579610) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p36854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c46a9472790861c9a88fc6470d72447c41452718e321b92937c66b0e3246aa936d10b0ffd49ae4218780a4d310f49244acf8d622b343008acea4cf06a40c39265817a0284931c73110821c92930c093009a02d292fc6b50d622da43008b64a4bb1b0435f804d009e068a8eec42f23b9496e213842b1c3d1c563df80bd0e2a1cea92cc71324af1cd405e52558c463782929c0bd06de1cd4928c8330f75493e03380691b8549361458df6a3bb024c35991dca497197c32982a4a4931acc3588516a48f15dc1b75245a3760974921c0310485490612e8242a3a702548e951efa2ee38aa69ad1ef240a477c1448d351bad48d63a6812aa44b039407591e91ab134d68d9828904c201bc36086bb0d6a1ac4047831f06220a6406181a7038e06fc69a8d7b244a48d409a813700fe013c687523f9ac245dc6b3523d81d648e291dc051228148b63118df4a42b013c03f5213813210bc06d51ef851247bc13091b3242a48b40d381c7038606fc9095239a46602f291bc8330e99484e0499213242248dc02b806f00fe04d4912cd351ab60194075812b244a1d344198734a46f484469a9235995601946bd8d5b244a04f407592338e6e48c68b1812aa45f0eb42cd522d84c21b0435d86b50d62471a915c623197d48a63118d6aa44706c40da8d4aa42302340478d58a3df098436086bb0d6a1ac48f79210a44321043a451ef8d821af41308093242609448d980c3034e071c0e181bf2442023c911806f1a5635546b98da9085a48a48f78135026e04f46828c9f00aa01fa914c0930306061405a80551a0947be03291eea44f02f48e8d1d10e35488e8d982610126484c91081dd0386069c06b82892445489669a8df700ca10b405e522381261acc3118d351bea019490f91dd1be148861448dd68eb7207c3ad521f811e109c90ec5db243708c43c0870f24331ccc05e52178d82098435d86b50d62484290ac6c10d761ad435880c3238d484e35a81e9048548461888289063d483e0d8812aa41b171c101520b80d601fa904c8430ead481636086bd0d6a095412c809704ba4812903c259240b078c1214e1d87d21acc358917708020ffc7198e1d1c960e049008e51240710e428b47b790821eda900c41d00d206d405e87310e161f4427b844ca3ff210c39951fd8e1647ee3b381d2a3931b0435d86b50d6247228fcc1d123ef02f48fad1d10ecd47ce35a86b323e302540be51ef81d602f439887330e161c3c3b3875703a613dc0b451ed843637528f5c05701261b0435f80dd03fa02d403f803102a2067c8f4c1bf2375479e0a8807ea3cb1d24420871aa3c71da48f0c8430e81477e35a91d9812e47628eec3ff07c5454e04c9152a3b7215c40ac8491029474e35a86b323a5476612e823e83ff07fc00f8206a3af02548e951d58a2e39428e9c0fd030147464208730a39f1acc2148425239b38cc8bb8e3ca39701ac042482580de09840f082128e2f1c5c41251c9818a471e18f8310a38b1af432d864b00a2014c2b551c380e20cac1bc51c1804200d40fe51bf80a644d28dec6e30e33214c38c91b7908a1ae28d9d1b3236d46ee35a86b3237302540c051b79aa21acc35884870916394471981c7236b10f428b510d8cf244328d9c28b1c0146c606b8310a33346643cb41eb83d607b433351af85c2462a054c0a9082d46b60b0818ca35719e48cd51a9906e469e424878ca34b036428a519d8d72148c8ce8846a3471a243398703055a1a828d0c1e7006d467e0f180570401467642487f8a3371aa4372519990aa1e2a8abc27d0f1f1ae48ab878e905b20b432347db90761f6a8cbc6b10d0a1bca8cac7d90fd321543f451938d6a0b441698277047946463b0918f90761e3a8c6c031006615228c5c4f3230d46260f8825f0479461e05481a0a30b0b8436b518384b608f2233c6a90dc218a442988551041117622e80c708cd460637d869ea2ff00740198360a2fb07940f19170a2f70b448b8809703c6097411e517985ee0b4289cc333227145de04c843706660f9a8bac5a90b6e304a352c7010d4945ce8b38edd071e3b3a16ac6b505b60b528b8c6b505a945be06180c70a1d45468a886a2a2db10f40e2850ea2d71ac437f916985be1b5a8b3c39f07123b4a8b2c07106e9458e40f874ea2c30ddc2c4c57f0b12199a8afc68d0a19457606680d3006d456e2f7866d0aae456635c880322af20ec42541e783ca079c333515580e210dc1ba515388720f9a8a8c6850a19453e038869d0d0e0df28a6c44101b5452e07d847ca29313bc20951478d0e1a8a8a2c0330249450e2778416a28301ac1db8082a27f19cc352513d8ce61a14350513b80d60ed40415139813210dc1ef51378d761afc29945278a4e149436b513199761314662451181320cb4898450d8a22035c286512d886244b289ac06b01c20ecc041513380d603841d98080a2630ff421783dea25f10c41d68374a25b0eb4232512b8bf21974327912989e60b8c36b512789e61b5a892c6ad079617b4891c4c922431ae43f4911f90aa211288ec6ad0bda0f2c2f1511b8cd61a4c2a8883710032124400511989de1b5a88bc6ad0796133a88ac0fb222704140cf511188a6116c06d510f8cd619e435485a10b4a169c2fe910d8d261b8c41a910b90aa214a884c10502f5441e35684f708de1322882c5f107e9440e223844b180d) (ReplayFast.packedGroup 6 0x4444b652958a321432949c69325131ae441b8849108d1dee413877aa4f70e348e8c0bd23a201e293cc01d009a06940bf5273a3ee0752930c81f0e6d48c69188d2702923252918c141027e326a90ac0c3019e4852916c6c10d760c6a912c6191aa1487e33c8692a3d7215c3f5c8490fd5477e67e8d53026e0a2c6924839907620e239cc7390179474e6ae91311a6d4726338826b04f9471e1218dd8a38b197c32982a88dcb1a0427e86e4a35709ac13d51999c0a109c7075131837a474a6cdc0950d661ad407b819102fd365e09e81391a01364e35882651b2310d430c4d7390aa214c8d547418e82210c38e47759ab2176c6b3417d8eea34d48d9817d1b72085410d821d1b2e32ac6fd8d73018647226b9d23b24591dd60be86c10d621aec35a82650eea471a682d131192d336622086188eeb05f436086bb038e0c7c35986b1152a2a2427f8df68e27378c2488ddc82fb05f4922826505161dd466c8d05051234bc6ba8d571a12328c110813d1b22016c0fe80310e2534260278c809a0b0a2c14486c10d7e067c6978d751aae342409b818512b53366922826523d200c400e82891902328c0fe8cd784423642541c0dd24c129fe1328a758d621862504c0f723d11dd60be8775248925ce0f081fc840f081c4b98cd5030a33624b9c18b030e33f2103cd011aa6062466d417d85ca1b0435f817d0bfa0994103897302a20abc53f81bf033e29d45044a7f8d621ad453f4a758bfa0b9435986a70d6a085453a8ab9150229cc0b0877f8ce21dfa53ac66b0d661a9c35886b5042a08748868a83157629d40b0877e94131a9c35889f91412281c10e8671221925ce103817d04ca320400e804f00a24a248f4828b12e6085468281371a5525ce10a8972990301ac358807f018e18624b9c6b512e61acc4bd805124ba35540b0895a840f1b0435f8207003a47a4640828b0436327c64d8c9500ae016c0d08c8d1922062c09b895a990305f43bac2650d621ad43ba420782fa099435886b5040e1dd63ba8a7f85560c423bac2650d621c2a103c28b040e47a410d8c9b192a325c3898137024632423a4c6b10c291c4e36086bf0d661ad44bd897302c2256c091819e8e17035c30c420780621d220bec2070eea1c4c0d391bb01ee007404a86b30d6a05f453f806b23661b0435f81a501ba01fc300870a959f360c0d58d4094ff081c0d386b30d6a2adc53f821502c62b3c389c28b0e252b3e35a8a7f05ca1a9c8dd8031003a07f46408a710eff09ac8cc4775840e069c1458713237600c400e874983fa327a389d2731a4a06a4693460d834e35dc0d481ab1ab2474c6984207843646cc10491df040e329c9499296840f0854042870b026a46cc145806723be05441038d931a56341404781df01ce48c4306420780d6477c103808f011647ac6714207810a04d48d9828b00ce477c1038d31244a04ac3a7881f0e6e02f4213842b2521081e02880850d7e05440358713043a1c2c09a91b30516019c36086b30d6a077c8f5820703fa0694016803102fe183440f874f0e92353c67d85611a7611fc66b818b13fd1d2609580eb01ce33f2306c0670e6e1dd405e860d04151c4e10a821b010a04d4145806723be1b0435f86b30d6a349c6bb8c9b251235cc047806b02a23404073812b0e9247ac0fe884119b6069401680310e4a010c0bf809f0312354a387c8410efd1c2e35882ab152902168d9924500ce1c3c94d8acf012202f4398870b0e4a021401c804d00a2014c10a8cdd1b360fbc05140859a6a194c32d870f2366491494d8acf00ce024405e91c50b4a1cd4389877300d61af435a86b10c9601fc04280c3018a03740708311240a0ab48ef927b0b9a0ed42b581fd03b6082c2bb921f1bb9471603591b3238a01fc04280e1075e49ea8e2d1b3238a0ebc1d6927aa38b4714010806b1a6a1ad4358865b0ca6021c06180c5018e0c441bb82ad0ba61672567c70f23662b3c3119294959f01ac9228d3523661afc35e86b30cb6194c2d29279159e4a7404c83e707c600841968417253f037403f529d8c4638da567c06b0d6a1ac406380d701b201fc188804d238a0ab490285cd159d49e669a86530cb6169403591b301c201fc043804d076e4814567d279159d4a6e35986b108321084213842d08564a547159299838e145a94ac06b0d6645dc71b80e1075a021a387d1b3248a086c3879293884e10ac93b470fa366491410d80671a6a4a4c653808f017a1ccc3878781252a4a6294bc0672366023c05e87330e1e1e040ef9296a533077c04792978d66196c32982310bb632ec93b91770aee1694567529583be023c90282310bb632ec8ee922aa5271ad404b825d047e48141228c9ea5231acc6ef91771bb94a3e35983e324ea0fa401d80a0a51b20cc3b9528b9a62342c65381390255327e10a821b193d4a2602882151ae54a1e3b5871f90661c7a93bc6b3197645dc65b5245851634d49228d2f24ee06ac6ba52458d6a0224046808f1aae36c40df9244a4ef34d46978065236649fc05e87350e261d3493b8d74a50b188c6e55277827e49dc941c06502554a0609e81d0a4ff1acc213842b1b8e45dc6e1527781ca03ac93b527d8d661ac424885171b99466613d919905811e5e42a8796a4f7188c3108e44a4f315cc2bb8e2ea4ef47a46ab52758d6602648bb83e319d60ffc71252738356)) (q (ReplayFast.packedGroup 6 0x1d259ac2bb0a3e2cd26c3c6b3084a10a491f4d2b8d6610942148e0522ee380a03acd2b03864b3c06a80c90d6a01d46ea8e0f1ca2361c6f3824303c6085c6d74d878e9e35c404681a700c6473c05e873310861e0415d81df045d01d669581c3259e1d3c35980751b9a382c6b68d871bc60aec6d484270856385e8f78e3a9b53361c6f181df0e9e35b404681a701ae032403186b3017a1ccc39a884310661e043dd82350bb638ec8bb83e71c560c84196857725a6385a6c3c0d501921ad41218ce783c6085c6d440759a56070c0d380630d821acc35886bb085a0c6c03a8d87011a02f439a88330f76339c10d8dbb1b8e491e36f84c5173d361e3a78d0080eb1d3c03a8d018436355a675c48f091a447a673c0d701aa032403186b30d6a0f141f3803506420cb41218ddb1b62491c9484075885a069c031808d017a1cdc40f87a50e6a20cc3dd873310861e0439888410e4a34ac0e180d701921acc680917707c60f9c1f483211b0e0cb422291dd258a339c03a8ceb030e4a3a673c08d1b7e33840208187014101d604680630aee0dbc03a838724ce339a962c0631aea36046bf92478aee4b4a6c3c0c901ae1acc69581c3085a069c031808d017a1ccc42187810e6e207c3d28d0107ce0c848bb873510661eec9628d751b0e36041c69246a58b34ac06486b301ae070c21681a700c6023405e873310861e0439b881f0f4a34041f183e922ee1cc442087d1243a3824701851f071a1132680c08d034e48746dd8d011c0a48962ed8230a43b1b7c8e3c2bb05dd34ee2ed8b549a57471c06a80c90d6a34bc69d8d310486078c10b8d2a9a77471c06b80d50d6248948e38d2f259e352c96392c50e9e349404681a700c634ec90e8d409a771d3c692808d034e035c06480630d6645dc1f38d3f06420cb42bb8d3b070e494a967c65f0ca6071c965c1c505514b1606a80c90d6a076c0ef82431a61492e359842708564b2a918c0d50c3120ae424882b0c8d471e8e3821b0252035c06a86b12496186492251c782524712680c0d501921ad40ed81df238d336e2b7861c8e9f197c3299131037e0aa496780d701aa1ac495a92c519b64b543a74cdb811e024424892908e9f4b3c89881a70192018c35986b50e9e48c409e8cdb1a0200ec07b80bd02fe1cc40c188410e4a027a3a7d2cf034e018c3a7800524711d3e96781a70192018c35986b50e9e05fc96fc0e524714b7639b80bc8e9f060c96281a700c602f496e92cf037e44c40d380630d66197c32986b10e621cd439b88411066207c38d87670e9a01e409580e719b61d3c0e984fd13ba0a8c15784b518b1336e66d8d9b1a014b760d3806324c7498c04f52c5a56a4b3c0e081a700c6362c6f1808f25ba02f43988735108220cc3b3874d25894b760e080d701aa1acc35892db1c7645dc715842b0c32394296dc0d701aa1ac421184271c56394496cc5990c394b5e0318041073a01e296ac42d0c32473a969c38706dd4b462b78212a59f44c40e08d4b258e06fc69b92cf1a5e4ad469881a700c6023c05e8737103e1e9411382ed1a9e1b7c6a880d701aa1ac42c3861ca59f06fc898865f0ca6082415452cd885a473a965cd8322ee36023a7c76d0e9e069c06480630d661ad409e812b01ca13dc0bf818303a54b2640f87a4a58b069c06480630d661ad409e812b03a2039496251f5817a47d40eb52c78d6610942148d4122ee34fa962c18302fd4b0e21280bca3ff48dc3ac470d802e02f48ff870c8f0f1fdc3c352c180da04cc0e182a0a57f03d495e52bba57635c295ec06d038a04ca95dc2bb1bcd1d760d9808d0eb91ec641987b0a573078c12a47bf8f521efa3aec2e902ce1e9c3fb875ca4c7498c05e52b780ae09140f181fca56b025c9165231827248c2959c28906354ac602d8972a55f018c04f8079252f1c7c39451df81d604aa573c2bb045d282623784f709951e36047822e82a701cc68482211412477c94b815305561e323bdc77b10791e363358227243e20dc424878d15cd498693080bc95cf1ad459c91ab15cd487e335921ea53746ec07b81a4a52f477c684807302a60abc1558bb0a45b1ad494b4a099a1201cc8ef81530d620aac5d94153a262197c329815314120a8a8efcd09253606fc91691dea55b21243cc52ab80c606ac0e8812b255348dc3b5529ba3be342467d89910d6a267c36086a70d760c6c11082e50efd33ee8dd80f72262365c67d92318286349a8efcd09135e44c46adc0732461342636086bb2536354c6848c970436356c6ab8289051a0c6c692813d135d342694d91df19fa01ac027807f018a038468492a79ad6188c6b8529ba3be33f494d92a7192d4a6e8ef8cfd044e086c6ad8d6f1aae053494d8d24a54f05446ad52a58d7e1acc35886bb0a1a145c2298532a5471f5c3d4872e86eb01c4218832b06e94a8602d81228e5b1e1c3fb872ca53701bc35f86b30d621aec243848b1ada3584286843d0b1a14cc1d5837aa3bf1b0435f8109033e477c6ad82ab1456477c6ad82ab15ce04445c751dfa536477c9508c96a3bf477c0a389aea5430424524806b0d821afc0d1925d253d4a6e57391dfa536477c4c8529ba536477e6ad810923be48b294dc6a70d6a267c94d8d57042a1dfc172922ca537356c144922ca52f07a412d8242942329244c88b07021a2842524d2970216043c524529793a2) (q (ReplayFast.packedGroup 6 0x46cc7074713814a1acc17791771bb21c4c698828b1bad0296177809914ea4b340da808d00c61acc66e80d907c60f9c1f4832d014a4ad49638ddb25e2010497184c3817a1cc442087250145029617780990d66337406c83e7006a1ad4261824114ea194c35982ef22ee196c2d2809907ce0cb41f192cd036a1ac435a91ed0dbe29648ee8b69011a018c05e873110821c9404c86b307c60fa40b080a50436338252cc6bf0d621af435a8417016638743588a58898729d42618de699bb0bbc04c8a75259a06d404680630d66337403792b5258e02f49268511085e376c6bf83e6a49b4ad490ecde119cf188c6f34cdd94ea194c35982ef22ee196c2d28099259a06d404680630d621ad405e873110821c9467386df098608fc121803503c60f9466e8e1d82c22da65b685ff16d137c601d80a299bb0fa403180bd0e62210439286530cb6169435880a518f202cc52cca5d0bfe296263ccce1042e3372261c6df14ea4b3404681b500c602f439a88330f761cc442087250ca61acc17791770cb6169404c84c30d4e1ac435a92c7190636c42bb8c7916d2058415c85e91be23784971842f00764b140504df1a5a20ca492d4ce78132023403a86b30d6a379c121803503c60f946d783e91c3a00fc0518cf685df131467382ef1c0a098493242ef898a37c46ef8a751c7a4b340da808d00c60aec36f82ee9be3339c26280cb245a4992673ca75259a06d40468063017a29d42628df11bbe339c702821b1a6a371a673c737103e1e946734df1898a37c2673cce71c7937c635a8df099cf06d490e4a7599ce29d497e92fe94eb339c97e8a7519ce493497ec26325d7086c6e6524d8d62493430c52598836018c1939258a5a3018c92cc38d06dd49366738e3b1c8210fc71592d11c1649649269222a4b31ac41c68ce71c760c9c20d806324b238ec20d808d00c61c52968cce7087e38ac1c683270836023403186b1036602f439a88330f7649661b78dbf8ade1852673d2d119ce098c06c80cb098a06d404686b325d645dc1f183fd07ce0c8435886130ade499c031842924b2018c3dd836f070e086c6df52ed843636c2975c26324c94b46673826301b2032c26286b324ca45dc1f183e925a24b5610d8dcaa5a34bc4933c21b1b85499610d8dc699cf1ac46c88ce6a4c71ad404b8243004e4b42673c6b124ca498c26281b519ce023403186b11c6e107c05e87330e6a210c41987810f76186471b841f01a6499a968c6c10d7a1ad404b823f0486036c0f192fca4cf10fc70f838d24ce08ba967c079026a04ca933c06303b600540ef836f25a2371a931c4c524c64bec9339290a4c71ad46ef8df1812e48b49764ce782c205946738df11a9636a46c54df182c2058c046806325d637c422292d504ca473c695803b24c529d621a8a74a40300a406d4df1a5d6023435f86b30d7a37c404c843b07c60f9c1f4832d082e026c96a8265239e480496752d5a5fe37c62628ce702ca058496a8da91b05339e6f88ce7249a382a673c6b50576378c04b922d04be090c6738dcc9be34bac6f892cf04ca4c02932c43b0c3137c697584c502c2058c04680630d6610a46f88445086a364c8e78e05007602641f183e924c937c626292eb0d7e1acc35e8df1013210ec1f183e707d20cb420b809b2602099497891cea60313146f892ff887629d2979c2650c3137c6702828b1be14bae26286b505764bcc9638097245a097c12181e325f64baa97ec0df04b14bee35a809704be090c01a86b308760f9a975d2eb1b8d4bce15d92678852131404680630d664bcc222843525f2377c6bb92e301320f8c01d83e924cd4be621a92f78d624bd612f8618a5e7131435f86b30d7a1ad4977809908760f8c1f383e9006a0cb420b809b25e24b8c12f8242a5e30234900c38d24014bbe35a8ddf012e48b412f92ed8486371c0f192eb842e3682974ce5109223542973cd3125cb12446f151cf9c16382467284c5239d4b8e6f18ce31bc213148ee8ddea4eb38cc6c0923f0842061c93a473b8e7602f2970c2bb25b3176c11952d59a9613146a052d39aa2109c6a051cd8d664732967c6b31c06382c8bb84c51c094b1e94884c51bc54b161f483e2a5570e3409c8078a51f03d4092525b891e447a925c4911a8148d60a987758eea35c28efc5db07ad293e35986b10dbe13145274d7f8e6a20cc3dd8321006a018c1c392d106dd34de1448df697671c7c3ea474f8d624b621e7c2bb002600540b683cf046901d606b80d50d6218645d980751a6a35f403a92b51a6a2ecc3a79211034e018c36086b10d761ad46c6924b017a1cd46a98d77063620cc15d8b3d16721eec2ed8d369ab702f439b881f0f4a0ba269bd24b01ae032403186b30c12360c8bb83e71b020c84196836f070e35fa177c0bd0e6e207c3d282ee976701d406b86b101aa186469a86bb0d820c6c69b8bb300ea4ad43a792bb1ae2069c0318e01051a0ba46a887a3027a03ac419923497671d3c03a92b52422069c0318bb3017a1cdc40f87a50e6221043b386b305da0ba43008d0917360aec0b08dd703a20a346ad4d378e9e01d495a9211034e018c6ae8e0f176634dc05e4bb38d62180c3038bb29b5304f49554d378e6a36a44198d370e9a04f48ef523fa4b638cc2118e3ca3df1cc405e51cfa3ba38126f4c2bb14ed36a61468de880eb035c06a86b10c32) (ReplayFast.packedGroup 6 0x3bc6f7808d00c6336c05e8737103e1fd40528075043637546e18db1248a372c2188dcd24c61b7c629850099af37bc0468063017a1ccc42187810eae383c10d8db119ae48b42428dcc99af036466b4df7811a018c05e873310861e043ab80a519cd336e66d8def836606a46be4cdb99b602940468063017a1ccc42187570f02086c6dd8ce78576384a66dccdb25f24bb2670c3e908c1336e07792d498a7146406286b30d62315c218865b0ca611942ff83ab0b3a314a077c0ef083a108420d92d90f4a4732643c21b19c103be31180ef19b64ad4046806324b606cc05e873310861e043ab815f190d336e07791ec990f379c95d922281df336c0778c87249a0a246f74c8799ce29fa077ccdb014a023403186b30d4e1ac435a8df7256a4934220843b087e49d46438e1f1c56380c0778ddc9bef336c03a86b30d62339c9788c79011a018c05e873310861e043ab8df71c6f0aec9114df78d62336c673861904be4bb2673c43f24cd336e66d8ce70c4646ca673cdf700ea1acc35892f119b638dc95a8ce69c6f47b466dcdf70d624bcc6fb924d00ea1acc35892f1011a018c66d80bd0e66210c3ab87811c1f488c15d8c7899b737dc04680630d6202f497692fb04be336c7074df79bee4b1c71b92b51bee339e0468063017a1ccc42187570f02339c91182bb24b5488e052808d1c2705b4008822e9bef38dc2208df724ea0a649114df78876110471b80d91c260a2414c8df724d2492a963c1b324b538de71b91ed8c4647b271bc4411c6e06d49755269811a018c05e873510661eec35892c69c6f023406c843b00c602f439a88330f761d242b7821b24b2371a709c43b01b2023403186b11c2602f21f1d26907c534ee71b92ff26024c0c98393051a754c1e70484311c054c1635986b10d6a0aec36f8b58a6074bfc72584311c654c066f084311bb94bfe21a843f1c494bf605e92e30e65176622084351c8117562ec85d5223d03be15d80eea5e3145c93a4d3b8d661ad47158de31ca245dc15d8d3b1c752da6052808d1ca2378c5b492d11c7537be21f8deea5534aa40eb52d1864e477a077cb5516b202f42eb85dd0dba1ccc421875701de05b293ac1b3036a382a709cdbf1c1f1cd441987bb0e66210c3ab925925a2383c70243e38d66106435880750a2602940af86c10d7e48fc712809907c6477428884550342384c93a839b14694bbe1f4846281e3061c52740ef81e203bc88f52e390861f0a970c09907c54b66359841f0836385a963cdbf24b1383e0d980a5011a004c193816d05764bba052c0a50d661ac403a8e0f0a2d4b16359929d81320f9a92fc6b10d6a497a707ce0f014a1104219929d1c1234d496a525fa4be18145b6529d814a1104707925b8c46337271bc433087a38925b2ce371c96176c5b251cf8f02473a5b2c36b0cb6194c35a8b651b95383e35980a50d6201d49018e0ea36b0e5c2264e0f814a01d435986b11c1e106428b474f84c61d3a70ed28703ad383e70781b3014a023403a80630d661ac405e873310861e0470e925b239e46d292dce1d014a01d435986b124b6145a926c6b12499496e21e84411c65387605280750d661ac428b8e0f011a06cc03180bd0e66210c3c08e1d239e0294219929ca39f0aec04692d89c3b029435891cf1c3a38f492ac441249b098c30c51cfa49a499270ece0f011a06cc03180bd0e66210c3c0873110821f4415d80a5239e38741e58232a49b383c04681b300c602f439988430f021cc442087d1057602948e780750d661ac470e83cb046a145c0ef84411ba9473e03a86b30d62145c21984411c95387635986b1071a4a542264e0f814a38747074ddb81321acc21c83e7065a1ac403a851307c60f14172815f0d821afc35d92911bb610741c38de123ba115467181a11aee0c6c0c38a1e9c3b1acc35880752405383e05280750f4a383c70e80a5239e4ad4916843324a948b603a9248a39f3874052922d239d46d68da8e1ea48b01d435986b1236a370a916c0750d661ac410d8cd72403036428b4cd7812e1ad412181e319ad473e04681b300c602f439a88330f7601d435986b11bbe36c48e791b51bb9473e03a86b30d6215dc92c8de10866145a70ec0a50f4a34da707d269247d34de6f38097245a47b253ac423083a377c97c8e368f4b1acc358807505df110428b40a594ea029417787a516d302340d98e510d6645dc715842b0132018c05e873110821c943118e4123ba10bc6bf8cf296cb16942bb8b6485df029471d82ef0f4b382c10d8d371b990bbe53a80a51ca2109c0468063036602f439988430f020bbc95a92e11bc50bbe05292ea85d7176488f40a5814a29d41778b6905d6337404c92cd036a023403186b3017a1cc442087251a6a188c7048e0f239d0bae0da808d05764b3403180bd0e6e207c3d284ff05d5383e2178d7fa58a37c25b4ca7516d2086c6dd8ce1a48a36e25b4ca750ca61acc17791770cb6169405281b5011a1ac435a82bb19c21b7c5b44ce19baa077c9668063017a296639988430f0208ba389d20107cd029653a80a50e264ad469a8dd88e2702943898a5904ba31e610d8dba94b31c4c53a80a519ba0bbc35980990d6a090c01a83e507d20f9c21781e3047e194c8bb865b0b4a4b340da808d00c602f439888410e4a37c463c84010166296452ac6010c0a497c0b08a5499bb)))) (q (q (ReplayFast.packedGroup 6 0x296453f8c53809a01ac32f86530eea0aa4567c14f253d29fe36086bf0d7a1ad412a81a11bd21acc6718d771bc629d60c384c51445296603a86b30d6a329c68282bb16651d363a68db105761b0435986b10d761ad418d8b33098a0bbc6e647758cbe194c150474d8d821acc35886bb06360bbc03381b3011a1b6c15d81df14b21d1636e92c31c811b7620d80bc8db71aec35f852f0d6635dc6f18de10c1b131428f8b9481e303c464646038a6614322eac46f22491406026808289830ae426386db0ba90f9e36e82b709810f8e7058d7d0d7e1acc35d852f1c12147c62242eb8eea34220c0c14b00fd03be026929e814b36fc105407581de180c03a86b30d6a029404c82eb030200cc1f384390a01029607780750d661ad41758095030200c492082eb226203bc3a680a52365054e40f8744814b0f8c05281530c1a176c567474d80ea1acc35882ef0a031acc35a809500ea060407291f3030644c41f185011b5206e46c545019a4e06bc6a543e381de14041f187c31a690f8e280809900ea1acc35a82eb030200cc1f380d908320f8a280c0ef0a02180e03a92168a03140407780a502a61d3430191b28e9b140420c8a7f01dd1406052815301de0bac1f1825d04ca46cc97685db24c90f8e35986b5012a01d40c080e5006247cc0c1913100c6090c67d8a75011e02f43988735108220cc3b3874d03a204ac69340ef814a01d435986b501de357404a9131030200cc1f18e0522ee0f9c701843b085e10e466b8cdc87c7029407791d31aba1acc35a809500ea060407b8d11027203940a98091043636ec95a8dd90bb633741f185010372382c5b4c441249914060318c7901790f8e20c84230e9e380a077c0a500ea1acc35880ef0a0201bc95a87c307c61acc8bb8099078a029403a86b516d247346b0818100660f9c21786231c492da6359809900ea1ad46298b69030200cc07b83e7083210bc21c8c8719af188c6a384911c81321e0318de71aa2348c725808f007a04e493d4b69814a01d435986b11a4a2da424885171ad9314e052807500c644c49088d71085602f439888410e362da49628033065a357c0208387259d2da60528d71085e48a23e1c43b24990f8e90183e281df02940a980ef0a024ad45b491310f8603bc28092b516d21acc35a809500ea060407b80e52262018c3588c531a8234546ef8139011e31e405e8419259a145c71d4c7980c648ca629c0ef0a024ad45b486b30d6a025403a818101ee0394019913118a6018c358809118f202f420c8425084e475263cc0a502a64ad43d2806300e61cd4419874d18f2176c9454c798e62210438d806f00c6348c719803d027201e4113837f1caa16341bc4c5381de02940a98501256a2da489887c316d21acc35a809500ea060407b913106d648fc0318c5318f2377c6a08d15011e00f409c80bd0e62210438d839100f131e635980750d62145c0318091017a1cc442087670e3602940a991310f4a1acc35a809500ea060407b91f3030610cc63c85db1b2e07446c64c5396d244c4052815318a61e9497285db25d11e963d28d5098a735042488e3a8a031fd417540ef81de4934077850105d6025403a86b30d6a060401280330436370c1be8585044e3742260c4c1223d1406077924d01de140403a9131043649f4697450181de4934175c0a51a0103be052807500c61acc35a80cd0832110421f83e318a644c40c080e501ee03bc70f8d3f1a26024428040ef8d6a036406686b300ea314c0c0803101ee44c4052844107c610d406982eb042615bc2c380ef044e391263cc0631a1634c46f0803d25550bae21a92d524ca1064052844107c603641754c53814a11041f18435087e106406c8d671ad60bac6b04b69814a48d253acd311b5235da280c139247103be1c6841901b2033403180ef0a02350468a808f007a04e48e847f5a26247123e1c1b71aa235043d2c5db1a6117663db871a8a03029403a86b30d6a359c6ef924303010f8e0db81bb1a9644c46b642eb8d6236fc077c06301221c5492c40a585d6029407791b31a6a086c93f40ef814a0bac20c8a7e814b0bac20c80750d661ac40528d2b0a2e382a052c0ef014a1b0435986bb0d6a0aec18d8b3281df0bac07780750a024b3469b842b084e0f8c3598e168a030bac2808dd90bb24a4421287a51bc517662148a751bb6378a280c41925ed0bae17585011a6a321a280c6b105d60994077821b1b22372c14c924d1a8e4bfc24885d885d7029404680630d6637bc05e873310861d5c3c087c318a60bac28087f519ba380c8bb8e050bb6477c00a82308a030bac62980ef1bde023403180bd0e66210c3e1873110821c9405286b30a02382466e92d11c0a02648ee842f1afe3392280c2eb1bde37da175cc5301de140495a80a51bce37846eb82eb1a7637745ac86211bc92d6603783ab0b1a0dea175c2eb0a0201d495a86b30d620a3428b92e685d7140495a8c8301de37846ec8c531bce37bc0468063017a1ccc42187c3014a1acc35386b10d6a10cc2178b691bbe1b7c19383d1091e12345ac8c570bda0ae41754c5381de37bc04680630a0202f439988430f021d5c358826318a638dc70484350c3a161c1138e0c98a7098c95a86b11bc210d430e8587044e3792280cdef011a018c05e873310861d5c3c0850118f202943facdef011a339a280cc7919ae) (ReplayFast.packedGroup 6 0x207c39b80bd0832109428b8cc487cf01d46538c7f0d821acc35386b10d7a1ad46cd80f704aa46ec5488a8903822a5453b85d70bba0f9c662460381221b7429091fd0e610f368988d27035a02f439888410ece075c0e8851d0306352c0e091f280ff0f3c03586c10d7e01fc94f80c30799131e07b8151242a46ea095c0e7026e04aa260c07519550f8e3fa80a4879f013c04a86c10d7e1acc35a9278879b06948f942eb83ee446a11fc06500ce34ba052c0a5256a08fc6b382eb01de35842118327256a48446ae8d53035a03bc6b08069017a1cd441987bb0e6221043b3826300ea325c03783cd00a207846408213026a15bc0eb849d06dd0f361318d550e92088c2c38d6e857b00d41b3423f814a4ad403780750d821af411f8caf1c0a376415e8cdd0bb60f3407083cf0106013c028804d24ba09441038a04879f337403a8caf076e1e621e6c23f1c0a029438582bd8d62098c6c88d7d256a03bc7018dd9190a1aec35f86b30d4e1ad4704924d088214bc70584c50a3e0f8c5a985d70bba0af4675423f8d761b0418d80a5256a1ac435a823f1bbe0aec59e8b39190e2da43008e3c847f029435d86c1063618341e78603079a1304049860d0576131c07092b500de1b0432586b30cb61ac435e913501060edc2b2823f0a02094405c84550a1914060f0820289834ad436086bd04aa1ad46f4420183c208021e6c0e10d761b0418d92b500de379c1e683ad0a0235dc64186c10d7e1acc35386b10d6a06842608ce2879b4ad46bb874d1bc6109c0d992110d661ac46ee8069017a1cc44208767079a024c3ba850c879b01a43a68de30d821afc35986b103424a541e647338836109c7254603814a0f3c30146db8186031c28b4603a56a1aec360831b0db61afc35986b10c051b6e36d823f857608fa1e7c0a50d62098c6c883ce898f1afc35986bd0d6a013c026925d00a6081c20a8a1914360f2c50b43cf814a03bc13186bb0d820c6c30681b3256a4844358924d018e110453f86db098e01343a287330e6a210c41987570f021eec1e78615256a03bc263806f0ade161c3a7837f01051d3e3a7836f1c4a189c717460da56a29645b4860c8e9f108c20d8e248a2710942138e50898f1aec35f852f0d6a01a46ee8e2b1c4a360415d851f118d03be21f874e814b02946ab80ef0a26131c95340ef814a357435d86c10636355c6a98d67012206b40338d6d1b0e02f439888410ece03bc263c075192e038410a821d1aaa48ec6b740ef9ada354c03a8c9700d6359c68486bf0d661aec35e8d6b0a5e147c5ca81d7079604d45c080ef082509060299132814b0294702808d1afa06a42639199108a36ec03380bd0e66210c3c08cdd00ea32bc035870b01c20edc42980831bb2006c120485383be4892422ccdd0f331884706424181c201ac36086bd0d6a0edc91d8083003e013412c82408e1733743118e08898f36ec28984c68dbf097c30e460b80d60144041451388821ac49189248898f1aec360831b1c16131426392f900ea32bc07086c10d661af45448251043a48ec70644c79afa382c26285fd0d76321435f86b30d4e1ac435a8e090a5e0f8c28f8b5318921a04371885310ae215442488450f32131c15f826b1619131e2eb86b8845f131c88f40f180ea48aa052c0a50d82197c32986bb063608bc0788dc700ce1b7c9658e3a81e308bc32f8653259603c463c423f8d661ad45998b39098a176c728422f8d761b0418d80a503661acc358822f1b8e38f4033870b0dbe38ec11f8d83011a1b0435f86b30d6233b40d08b65030e03645178a2b0a26182c28c92728dbf360c71e81b3011a1acc35886b5259a1b7c05e8b9f167a1cc40b088410ece14740ea470b9c7a1aec360831b0d621ad46ef82bb1672180459e422f814a08bc0788c9f0d661ac438585171baa10cc942470b8d661ac4385823f8a2e025c35a80d9086608fc1228623042a3692385c6b30d621c2c28b47758a320374026806b03aa075c0c18135016e1154040470b812e1ad406c823f048a08546d740f18d761b0418d80a501e2314c03a86b30d623334682870b198903c635d86c106361afc0d08b6501a2031450a86c10d7e06840788d8d1b16293c3ba8207009e479a50ac6b30d4e1ac435a8a750e9a322467984c1830e288c50a8a2f098228aa53ac6b31ca229d467b40f180ea333464d80f11989327e35986b124022d9604b86c10d7a1ad4903823e8e9b1acc35892468e171b7c5cf422f8d761b0418d80a5036602341338c790c1a01ac385809301ba036c219843d249e487415d874d0dba1ccc4218781045e077c8e78dd48e171aec360831b0d7e1af435a8255034237a4385474d96ca3892385c6c10d7a09546bb8ce3030e27ea306c0750d6a333465385db05762ce2052c74d0d6a097c04b824303c602946e382151b4102963a6825f0d621c2c35e86c1012e097c35a823f0486078c12c81db004e029422080db01ba327a052c6bb0d820c6c35f86b3193e037406d8435087e14bc92780a51b9635d43068dcc814b02340d987450e6a20cc3b986b10149327e03a8c9f19451d36358874d19af035c918474d8e9a377c15d86c10d661ac435d831b05de321e35986b516661ac459e84ff1c751d363a684350d661ac428b8c78879b06cc04686b319c635dc0c381d51456288c3b683cd24c131e635d86c10636)) (q (ReplayFast.packedGroup 6 0xb746794167857606cc0b34cf384e245c217ac2f501b533b60e38cda99d714842264ce780664592672c7270ed1338e1988364996f110465b4cdd887a0df266dc2652299333621e837a99931d0c3944cc58386286a65fc32b197710f48b24cb78dde321a659c03102452b3e38f8743159e01e2657c3f3014132ae0709140994f00d41014ca38862459264fc52103a5326e2c2837c96d315845b44c978862117a64ad2371411101e126824b0dad066606f8199080e02da648c32b22c9323601a836282271dfc0894c898f8247ea643c2650c35321623f8114990745f40fe4c7f82a2482a63cc02703f9314e2af8204973f10fc195837697030144905425386460dba127c2530da6093a5b4c32b074e0d925acd1590aa92d4e3f484c8967b00c40924b398ac207fa586c0df080a02e2573c32b06c92b3e24b811486630cc419786668817015c126840b017129fe0da87c094eb1bec89e4a5d8e321b8252cc04f2415295690a8132949f0ebc3054a2b8f9e211a50dc0f502650a9e09e8a08853f0a7c32c82a6943300848a244c38116130a50bc6a924e12856038916090ab023c57348518122477a427c6a924dd213604592ae90971aa488648498ce6453a421c67322a121062d3917290771ad48bd412b835604aa419c08b1be11dfe357877e9063016c0fe482d8742459a413c6b522f101e603180788bc71aac2f145e58d5617922f0c6ab0bc1177e35585de899b1ab426644c98d5a13222a9c66d0aa51556336855482cf02340b340a38116028a118c08f046105a6046816882db02340b6436f80d20dba04fc08b013d0f4e04883d282d702340b5420b80ce082a1e8c09107a10f5604883d48143022c050481f8892441213fc67104fd09f6338827c850319c414044818cde120213dc67104f508d6047823487af02441eb46938cd61a4a370c6a90dc10afe35782be899f1ab426744cb8d5a132a162c6af05890b0e35782c285831abc16046e38d521b8a373c6a90dcd08ce04782328aaf19b42ab454f8cda153a2a8c66d0aa102f603680bc903320ec41640f3907603ca407c83b101d1f8e41d87e2900720ec40147fd909220c200bc833002d1d0e41987428f8321048f7470990821c223d5c8410f811e7e3d5879e8f2b1eac3ca477d8f561df23b2c7ab0ec91fee3fe87fa8fe31ff43f847df8ffa1f7a3e7c7fd0f9d1d8e3fe87629027209c40c4811904e20423e6c8270f99201641388048e232154388480b90aa204a3ebc85510151ea63d487d68f6b1ea43da47e7903e1f9a3b6c81f0ed91ebe42187ae8d73214435c4847909e1ae2418c8470d7120be42686b89053212c35c46479062191a39ec82f0c8d1c46414864681e71cf407940178e22005a384c709002d28260758065241d23b606e804d2415231e2188b5890a719c48d548458d5a2822372c6a90dc91fde04b91888feb025c8c147c98ce64602352c6730d491eee33991468f4f017c89d47a580e244ba3d1c0e122590f7e04c83de8173024c05c45678cea159a1f0c09907c10f9604c83e4842701bc1094243812e090a11ec09704791be635886f88def1ac437b46f38d621bca168c6b505a11bc635886f08deb1ac437a469d8ce61a72270c6b309c1138e35984e289cb1acc27244df8d66137a1bbc07106ed02060358080810f01ac04340b7812602da05ac093016904ce03681328acb19d42b2456d8cea15b22b4c6750ad115ae33a856a810701ac041469f8ce61a7a351c6730d451a8633986a085af1ad416b42d38d6a0b4a167c6b5059d1e6604a910882f702540bd4179812a05e20bfc09502fd139e35984e686f301c41bc437b80e20dea3c0c07524ed1dd619991548ee7038491d475780ea33323aac07519891d3e03a8cbe8e9b01d465d474980ea32da3a2c07519651cde03a8ca68e6b01d4651473380ea326a398c07519291c2e03a8c8c8dbb01d464b464b80ea32ba306c0751991180e37e86d68baf17d436b419d8292074a0cdc19d0daa066a263c5f904a10f9e026806d159d0f8e2fc840c879f015408e437d80e20df21e6c7f70f4d0c763b988330f450c5618e86c90629060668486b30d62060492f86b102c2295452e418198ae181462840ef8f521f2205ec04f03010296420875480ff029403f865f0ca644c4151407f814a057c03a83e300fe474c65784c7017a07042438e0a817b02940af91d31afa344409b8e0500ea32bc1e781ab00ca01bc36086bf23e6060c0d2860301ba382404183ad0916380a03fc3e300de0294898807500fe32ec6a084c7017a07042438e3a817b44c46a0807519760f3c36086bf23e6069406e8083090e4a9471d407f87c64ad435d86c10636029405e84c700fe04d407783cd0382175c1f384871b150f9e0db83e68baf109496d43e780ca024404a86b30d6a0f9c0bf818323f10f9e032809125bd0f3605286bb0d820c6c95a80bd00fe04d407783cf00de025435f91f3034a037404183e7079a121c9528d8a87cf01bc20c80db04c61ccc1d6923e879b02948f981830d761b0418d92b5017a01fc09a80ef036e019404891f881df024435d86c10636029489883e7079a108c96980ef1a7d0f9e95a806911da34fc07787a4817b02448988075192a326c03281b707ce32440738137017a07046628425247102f603a9131192a019404886b30d6247cc0c181d10eda) (q (ReplayFast.packedGroup 6 0x25409181a28c8f1f7c32351cf89e6104a8c0c4e923014736049809704aa093c2fb913ca38b20143c851af85c244328d5cf59030e3b9a3b2c7650d7146663c78852a31320dc8d38852a2f719ac8bd51838a7215428c0c099012a1414271517ba51245e62e08692a2e70f2c2ef51678b7615428b0c3cb09913ce679c8ee1030e3cea8aac3cb0bc9454600d802d03f9453e2379116a29b1bfc37a51478afa199a8a2c82f0e2e18a28a1c82f100a153a8a0c8130bc144f600d802d040544ee6b185e0a26b1abc3fe513388ca104a897c26b22ad44b627d84caa23f00ec03c929710654436049809509e20682787c18b030a3c3a884c25b03d2084a882d1e5250507be0f781f10ccd394636486c30d7609dc33381f122e1392e04787389c8307841094e3d9b8e0b8c05b4e3b8a2a38de06184629a170cac6854e2f812210943e04e2b8cfe1b8a70fc43f06f5385e79480431ee9384e2f787d69ae735cc41a4e0f88da132a705c5390aa938261f683eb1de136866d085e09c0b05047704e03a3d6132a6fbc03b07da0282396c4c507a108d604f872d0f1900562ed83d2801b109c2ed83ed01421c9438787ab07a60f5400680151b0e058c11a4df188da4492642c049190937a604b825d01b51d061cd847f0e8201e26f3c0e701d63b8a3a0c7410229379608191b89bc7077c3c64de180be377e2b082029bbb017c01b4dcb8dfa1bc24a6c54512931a3c333431d83be082c18e82ec83bb07741184947885615c41b7493b81b2031c109801f0105248e2f0891985ca08ac16748e98fe221743f788130c02177c31a86e091970bc413882ce916f13cc05981a4911317042dd8b208faf14dc2a846698fae1ffa093c7030dad0486093801d0241178e30086e285870b0c40d87630116178c444808d116d0b0e161894d0122023c6e545e39196248c161894d011a024404789470bc6206c3f886689197232c27686b31276252433989190dae1c0c47449198bce0b0c4a686a90122023c4a385e3102624646edc66f105d3766220861a9baf037c2314dd585621a823b2c765031d37462a78dcd9006205a6e5c5e3128d0da6338882e86bf0d7c01083689b8f037c05c4dc380b210046dfc32d06c136ee3ef88469b631f341fc4d8d8bd636322f1c5e90bc536be2f888289b2f17c46cb4d9b905e204c2f24d658cc2159c2b2805f065e0d8249dc49912311e6e3cd918f2391178e30085e2925b13b40ba84e09217150c01b489f89f613323f9c7af0fa518c622483f78be20fda269c5430a8200da161c2c30dfa24b424a891885871ac4161892d09a61fcc3f8879f113e248c274890b128e1aac318490b928e134c3f788130bce0b0c496889f124613a42828091011e178c2fe8d9b0de2195c26f489f9216134c3f9879f0fde204c3f886b1128e17a46c6893b1aca17dc44f4d658d5a18c2485c6ad09a61fc4161892d09de242c48c85f10cde211a318c6310bde227c49d8d650cea1b5a318c6310dae227c6b2c08d011e0b6c6d7479d85b61b5a269c2c3125a134c3ce89230a0a366c6b284de9b372464161892d0a0a36c421d861704ca366c37a4db18de2366e34284991291359632b86f50de2099430b84350a51358e409882e8f3b0234048866889a7023404884e91b350b0e046809109a6358c161879d0fe236c2161cd6309a60b0c44484f31ac90b0e16188e89b6317c448584eb1b3719a449142c39ac6134c346808d01220b0c37a84f51b361d7c3f484cd124613ac6b24d9b811a022c45bc18f116e044448c4d658be2242a6b1c4d31ac6366c33a889f22d623a26b1c5ef1275232e171889e89a723a4046808f09a6232c35788b70ce246dc13587970589134e6cd84d30d620b6436b8673123212ac4a442c3811a023c17282c305ee232a334cd8b123118c6334884689a723a4346808d012218c446582f70dea13d46d8892309d61354269890b1aca358c5158d969b63023404886ad099a1fc46d888468c631abc346808d0122023c6dd82c3058a0b9431886f5105e46dc27a87cd0fd213344918d9709d6242a6ddc79f0d7236c633789189b5f232c45b8da584d60b126cdc5e71b3636946cb890b0bea251c6c6893a9b2f02440458d969b4b179c048808f0f9a251c35585e50c5a20ba6c6c091011e36326cdc5e70122022c40d88130f9e366c2f385f5128e24ec355866d105d368641c88169b37242c6cbc44907ed363629c85e49b1711b42674d878122109c3e04d83803a07f26c0c4f3235e0b8406d8093034135fe36986d5081935f627584e48e7b15ec408873c99cb0744672809e9aef016405b4d75a5c24a7419691429adf016c1014d6d8e4e1ee26b5c04300ca35740958d5fa4421c926aec18b013d355633a82029aa70fbc02380a29aa313c40d245d980820e1c1b785d900f1352e27484ef02f6007405b4d47809a02da6a0c0950a12141406d802502f534fe0de80fd02f134ee2fc84148a6313643cc452b8a621b1c2954d37813e33940e94d3180a644ea697c04707e6028a695c17923e2041426f4d2780aa048a692c4bf0a1d348e21985148b2b00cc07c80fb06fa163e2c785950ccd0cde19b83350ccd345619883609a2710c41bb4d1188da1322685c3a706ed342620f87c09a0b01b40e180da9a0315842e94b3d80b62cf44184cfb80f24a5c0504c7f809e31fa67bc31119e7) (ReplayFast.packedGroup 6 0xdfc06980c108ca39fc1028ed30ed63bfc1258143007a01c4037806d04363edc0738ace9dff39fc102803d0ed21c9c1bf80d301823cb477f8ce1014131e600c8c789dff01c40378efe9e5b01c4037818b1dff086c7904ed38a3239fc102814303ad33a603882051cfe092c0c5837f19d23b4c1cd8f2c99d301b40388eff19d201ac3a48527090e3cc2125c18300e201ac3a480c100da006405b84050812092c1cd8e111fae149c24390dc849703040c18019016a0614067807100de009412582db02f2400c10b9006a5cb062c0504e958e861d6273fc20500d601c40368e7f1d2a04dc084815525c933260218cc8a5db034c060840908c14ba6036806b2493124439851a98a7e1592844c0cf004a46e4824c2dd02f53e863ca82809d773aec75e839b21553aee1c883831d7535ce10d8fa0840b35cc1c8820500e201bc0369049090e3eda824c21b1ae53d0e34991a904f935ce102807100da01ac24284871cfd081610283911ae53b468e285569ae708141d18d731da13b4e06980c125d93b46038806f043642226b9c205073635cc038806f043641fa6b9cf43040a009c7ff821b209108167a1807100d6009c10288411ae63e847678ed3072a3b247ff82151d4535ce038806b108201bc013838907063abc76e8ecb1ffe20c610a8ea4880735cc90f420586fe034c060846125d23d0c7688403040a01c403588311d4601bc44ac2151d5920c61c1806b1d4201ac03782151d55081692480250032009c10288311aaa149c171812488073d0c9748ed108060dfc97892490a4e009400c889505ba049244acf4306fe4bc420192e91da249242938025003204941718894a5ef1a1434e524981a6033c92448a3827e06ac0eb4895912a224c44888a30cde1abc8e485e90f1d4bc601480190cea0d92976c40308c14a2e346928aa5d7085c82852e9893a21a449984af12254b9e31c827c9f4301c40378fa121094b7e1d083a321e13d0e035807125be39b40368f4302aa0504972c49710e549f61bf927ca5bf0e44035806d0916398296dc68f0b494b6629c85eb0aa14b5629f85669d630854758527f8ba6174429f856a9fff15846b745a3a34e0a022cfc5a30caa167a78cc56124fd33260c58cc89e1b3c347ff81891e313c360c581851e194b4e33c86e0a5a317e40598416a59f0c9c1e84e89a34e09ea731ce5b1cca395c72ec1871cc5396e72d8e5d03123a2272dc18b030a396a664c0a1199204523e4c6850f914a7e16e929ea57717dc8b551eb8d120ab48f54917840621be2fb86d690d321a4222807100de01ac00c802725a621bc96783c1122e07dc2e582032576409c968852110e94b4e036806b055e056a967c865094222ca48bc44500e201ac1e085cb1252125448b52bb83ee01c4036806b04364abe73b848b1d453eb62458fac8bb30c8c2ec5087915a07dc471504980e201bc0358ead1f7708848244fa180e201bc035838907423ab2434d2af055e21a27aece131d2f471413d4869a59e21a47dd806d00d6009400c92d31f423a5c09f81450246398274bcfa11eba034c067806b1d2e421c95d869c9f4301bc036814102923e847d3821f210e3ea2969d2d10032009c101806d00d6009410a81230436399c09d8e76a5a30064013820325a2128445981f71251421e06980c1210d4b46037806d00d63a640a08fac90df21bc25084a511f921be43a849d10dd3d7606980cf1eb9421e2e584649f77421c768806d00de086c7dd52cf855a4aba965c875092a21ca843c48b1da201bc038821b210d3b46038806d00d63a142458ed0a58f172c10152afa55e01c485b806d2587122c7e352af81a6033c95792bb8df61452957c0d3019e1a847aec6850a2939ee09b8e7a9e7f3d7409e81431e7d3d767ae81391f454aae012801902454a9e30c85a2a54b181437042058032009c2fa85f9040922de17188b6a53f13b40ba819ea52b0bdc919c2d9063522164429232a52307dc44d528b80de01b4183827105514a262fb856ca50b14fc2d0527f8032009c101527d81a60304232527b80de01b417e829ea4f306b41745277848608f493ac27124e70b6c1685271809a0374040526f88360fac1e8834b0f621f12934c43f06ed499e2c68e40a4cb1004931c32d07bd498634686f2a4bf13648dc512785ba449a92ec4c502d9496e19d8666a497136c89c524780ba0d9a922c0dd0105490e02d856aa4830b8c0d08d5101ee46e291fc43b06760f8291dc82f1026177a522c8130fdd232e16c88ca941b283491d8969021e291291dc10b02222732506c98d141a0434581523580da01ac0aa523390be21cc0888864910b48c4442810f110d48c6086810b116148b60378213005a036a915c6b505b21b5a914c68b0de145a63829168a44b013c8e552238d12173c34e521d8c8609fa90bc5390a9d4846278852ea29b1a3417e914ca41f1b4c362831aa40317a427d92010c8218dc903c5df23b61b82901c6b12366099430a520189f617a44748a2aa3fb1b4c36881a1033e015405c51e78a7e479a6e8c5ef0c0214e46e885de945713ec264481f9456207a8fdc5ff0a76177a8fcc2e30bf202cc12a51f386a60d6c01b51998ce246628f7d06920ea176c83e51ed8b66252a8f5c7030d3d479e2e38564a3cb22f4088888ea3bf0c9c38651d5889645128e9c4550a654746049802b0036))))) (q (q (q (ReplayFast.packedGroup 6 0x4d5e2a19356a24f1ad489353e580be0d929f1c6090cfe1b829f0c6490c9a166a98fc2f7263d35c608888071ae14f7e11588caa7bb09c446582f10d120ab43fa82a0a7b713f4370490b8ada159c1ae890aa7b3127c61353d7a38a0a029eac4fd142d4f4e16e84eb02ea13843308665107615ac20081a0a7a3198c41d53cf84e24f3634782a4a797125463253c992321b8a9e3c6850de116ae33d85aaa65b13b416e932ca4b70ce492d4fa19f421ae29dec5eb27794f1629d86090bbd4f0e2f68a66a6534ca416e817503414f0616c827105e20b4262dc51f18b54efe56385f315494ef62f68aa2a777015c05b4807900e20243ca87df277309fc3228480a76f07dc3eb53b58cb2209a2d5c5ab0d2518f63c987950fbe1ae431e8480a7670c1c34686f4a7634cbc24053af8d6a09c44a653ad866610dc1f0531fa63e1bd29d5c6ab0a7217ac9d4d1590aa148ee35585390bd648ea9d3c339020a457494e479d8d6a1e729bbc0c5018e4dda9d2c4ff09914e8e34084ff142d4cee94e842f082d289e99d8a26a74316dc2dc8bf2824f0b7c093539f902e200c90b539d8cd619b4590539b8df64cd2482c2051209235610288d492ab13f44aa5399a4fe15b29cbc0d501ae4dda9cac25d272706fc188539181c2020a9c7c15f1b494e36019802102454e2e22b80daa71319cc38086d6a70f05bc0d0538586764a729c0c307270148a637e9228a7071bfc37853818d1a1be29bfc6af225f19c4897537d8fbe201a998d3310c5a18bc2f28a45099d4cc68db8d9b0fd24cc29bdc68b0b494de619d832d0ac907c60f881e30acd4dde121803525394da657f9369160d4d2e9a58858a6eb0d5c8f35373837a03f40bd46f785ee1bda9a1c6a926854da69b48b0aa5cf1ff44148837231e4b9c34953718a6e16a42f79142a35317148d44dbb9b76120240cc15f05ca20641349272a6df20549b6c8230c514dae2258628a54b19fc9525369a4022c029b3c53922cd4d966b082150af54d8e18282a2975b18145d653618c0a30e2420d18f050120b6420882ca6bf0444087895c85d716f4175535d8042080a9adc02701a2090a37bc6ff0ded049e3398126a6b317fc61e535783c615aa9aac5a50b3a17248b2535381a200da9a8c3570ad54d3e1ac8416a69b0d740fd856aa69720e490f53498cd619bc58453478c0a38aa9a2c1f505014d0e3fe8837243d4d06087811112cd366e3558d9aa67f12a42558beaa67b19e48bd533b839e26b299cc66d26494cde0f4825b04851bde37b86f50d164c4299ac6850de94c9635585eb26494cbe322827ca64b14e46cd47658cde04443b253078bde31c297dc6a90d562caa7aec5a91eb949062789240822f012408b526f864a49ba972c08b24ad0c760db831c9c7710cc71d4d41838235022cac43f0b29459e2f79166a5a317ac9834cdb8126336a900c601240149760da925c91d317a44744d4b89e2352a6aec0431ab921462138850909b00ec426484b8cd6212a421c6a5108549a6276932ea3f7106c9344e3d83823cb2709c04325c9382e27992d09ae317ac7054d678bd247ea6b0c5a91c25356606f8e3c82570194095482785b2209a6abc08d0d6602446b391771ac2023c6ac92b51aae4bec6b8865b0ca64c920bfc6b30d6a05fc01991f101ae4a740df807ea5d3033c03580710e921acc06986b125d2145c3aa53178dfe4c5a92fc1c124bd4bde37d92f6a48b01349225333838214c20ccc0550331465e37d9196a6534ca405c801f004208f406c83e0a6631904267532f82ea138a996c17509c219948b8532b811a023c6d25329818a031c11e803507c14c9e220825f01b54c962bb85a505854c8e165831aa64319c4357882ea63f1964167531d85ee0c6a6b1c6711ac54c6e13882a0a2cf07dc8b3531985ee1bca98bc2fd24c1045e23f8116a62b00c400e8202a6271994152497380a225ca988c43b261f097c30b530d83be082a985c6fd0de94c2602d8124a13742fc86685db21354c1e1a38e0a981717a42f885ef18154c16341867d0d0231ea5fac5b90b6216fc6364bf1a60a2fc42ff8bf4a60b18143008beca5bf1a3c29f859a90834b7c420482da5be20b476e52df87224b7a981c5c30b822faa980c5a90b7216dc5f752ff97d616bc5f3525f820a497a66dc06b01ba336a6a3c0dd1a8d4be602780f50296047a978c9fd14020d1c4ff52ed8cce0cc493ec547006d49a619283eb07a147fe2c292688feb07a43fa4fbb84363eea86ec9f903ee2802844c615171212645d34615892a127c5c846138c26036430a502b85c2400e37f83189faf47fc0b647f3883a0c8c1ca83f3008e126c250834b0fe611327dbc49b0942129c6164f19810e472c063802122c93a1e2f9854e9cff126424f8912840b081473f839100da01ac0378e7907060e3c73e8e871e323e6610a8e769e6313cc0d24f2d89b605ea77fc1fd0ad5392e3c687871c953b4e0c58ce49cff122c1024d738cae19941544ce987fa11821cec3fd06c10c4e1ce8e10840b39fc102807100de086c81542c78bde1ae2102c2051ae639fa125c727013d08161bf80d301a2033c060807100da092c0d581a9035a06bc7e18f991f9e3f84102908906260b1c188850508c9081612581ab00da01c40d78fe11a7a39fc102814300d61d24084837f24fa149c2928ce902aa4bb40d2885e8497) (ReplayFast.packedGroup 6 0x464c17284ab154a213c558519385ba05d4a3082d3012e46948c953cb97522a840ba84ed05ba1aa442782e505a209a48ab8109033d2c460ba84ed2822138a57ac2d304561782374c6e915ea2c4c24c8afe95eb1ba457a8b0903e22bec58c934908da2ca427b912495eb07c4374934918022c449e584ab16564fac57a51218c0246dc88592d295fb057c8908afca79712ac5834c0189322c0257bcb1715ee2cac5888847236e1fc4885880b27f11ba60f88c010dd2441e623849518451ba6a2094270ce20b7442387f1220e51dc88394410ce2509c42387f105ba50643745107a20e4f2c2368671092a301c63484ff2249441ea208671284e211c3f88c2d187e2ffc1e591069803300424f8499183530060f8849918011c2638487ad069951ee0fa8568a8f314fc2b4546f85ba51baa34c4f50de94ed627f84ca98033004a3c93b4a85b211c3f88844980330049da8a9f0d5a19c416e942d27d70f2c9f5542d84e21ab43388c410cf213ec4238a170fe20b94a3482d098034ed4338942d180251e654f86ad0ce2211c3f882dd28ef505ca34c15f108950b63568a9f236e442c5fe867909f650b29daca9f0d5a19c416e8bf9108e46dc3f8910b10164ed46179417282a057c1159468a76b30ac16e93f8955b13249da84ce8fbb1f343ee4a9f953e17b4556546fa82e05bc0b8946ea8eb44847074b2ba78629c257ed12d1b162bf41e58b2aa6d32bd457f8b0707964da2374cc070dd2311c88b8c64a8e711b488b5357a6ae08f4a38c01f006a0d82a37c8cb0fea1a349f7546d8d5a1aac6225469a8a62fe460d8c2b28d20f2c998546b8dda20ec2b349498cea14fc4a44c578d56315a896c46d22592a8656085ed154151a65fc85ed1855519e31f827aa897150c2a0944aa8cb0b7437685f50aca159c1aa917d28954daea318b0126d62bb26d0cda10d25518e2f48aaca8a71ab43558c20a8a315942b6854303f94f1e27985f5004202bc1ae933aa4874f1c62046ed8cc6150c9ff427785ba0b44169802304ee514a375c12328a11ba6623846d185907c631b84f30bea0b74375817527a607c437682d105a619943318279012e139437480af06ba490c0d141f185ba1bac0ba93d328c213cc2fa8515019a034c1ed843d0882517c6be835506ae0d7432b86610cca11ec01b91710fea07c42d285d0a8c30324515545f88660f6c20653d38bea4f4c93451338126026405f80cd22651bae375835728b5008e04a8023289d516ea2d8495093e5182976d4332896009423e92eca86700c423e9432a8bb5124167423b804e07cc11d80daa5db19d4a1992ed22ba01bc03880d10c321692a2dd45d0932516aa29d4532895517661684a3178d3bfe04a802d27fd1bae2fa945f1dfe4a2c375545b892e2f8a375c63709e617d416e933b28b6024c05786590dd65174167545b89e617d499d945b012602bca19944aa8c312745e7545f8bea3bfc31b870709e617d499d8093015e232ca2ed35701a208eca25545b85ba1984332847d0ad605c441d4eff806a00842a08efe916b22d4459944aa87f1a1417b9439232e110428780c9287d516621c843b263d4ed60af93b496231ab43558b10a8af10e428a545589fa13dc58a542187965082a29c0d10479514616e819ea89f0b44169809728914ed627a93b4a89b025404b82d2a8970b74a24803702e24ffaa24c27704f200daa23c0950126068aa22c54303e550f616982d1012e1964a1e51578ce2455a9dad3b52871510e17b8318a8831ab43558c54a6774cec20a543f838228aaa1ec6ff05ee464c1698e5184be1bca374c17505ba18dc1ee86e90dda39449a991928fef0b3c3fb8666a87704548f181d2a8731bfc17b86f4a86f46dc3f49116a86b0cb41f054338cea1ad413b85430ccd48061e59200a47b019491e543189fa50be340942d8c021b82997d32f099550ae30092d2924714ec30489231c5550a62f48ad0a84f2b442f68aa6a84b17143514aa58bd22a92a11c15f05a14fbe178827127dd4fe630083cb223a50742ef822b05ca1904169815f222d4f462b293d10ad94d160849344a7c7442c9f15375887e4592515c0d5038e464a44fc5f526e918de33a85f5224d179635591b70fd220bc40984fb113e28ac0af86410c6e179450b822b27f1508623784ff11d21322a0fc1e703f94e9623793a4a8071a2413882dd2805507630085df0c6a1b8a62bc6a90d5a315aa0dc175282d50660af941784e20c1c168541584e20c1c167532d8d0e13cc0ba932d07ba0f6c27087f525ea19849aa541395822ab42558a9127ba2b42a08c4ed265a4ca42fa93d2a8070b44167816f02e21fd4a0153c798424f1c61c52ed8d6a00dc13b92eca81f0cb41f24aa58be22a929e3c4fb25494c7e37d93c68b7f16dc2df8be88def0b6437b86ff263d2b1e2f78ac6a81b446c41b86431d11502e31c8e96a813015405a54078fe217cc423540588de1322a01c2a926360abc09945ab902e20e42d554018fea0b3a9fdc6610cae4fea9ffd17105a2097411e53fda0ee086c76053fb841e16929fcc2e505a54fde1cf8399071e436a9fac27106060b3a9e2c609278a476c71553f38ce61ad413886890ccd4fc6555849d152d4d5e9ab823ca7df4c6c15482ab02654fb613882d6a7d7211c3f89106a7d34f148ed93e2815313cc05453e78cde1ff28acd159242d)) (q (ReplayFast.packedGroup 6 0x11e49ff801f06ca1bac56594610a2a4f4ca2f4acb85ba05d457a8d7d0cca13b416882e522e208ac0f884e3078a4cb4a0985e9159a12545654acd89da05d427183c526712b2e61b93c518611bae16e817515ea35f433293ff003e11ec27686ea92ab2bd456584ed02ea07c416e892d0cae199423c93ff22e22b3400f87f5033e0d9c622946112aa1454157843d054a052c1dd4c4589da05d499484e2925b13b40ba82dd125a1394a309456959b13b40ba93aa959707c45658ac78bd22b1a565cacd05ba05d457a8d7d0cca0b4417293d10ce207c46228acaa7a7195c3629325855e1a82622c68127a92b360f88acd0bd62b1a566c2dd02ea2bd46be866505a245c4622865709da461c17293ff004e4f449928de9055e0f6c35186a124d2169c2e486c509ea517c19f867122b22b4c566867f142d45663559158a64b05d416e8af51afa19948b8822b1dfe4f4433884ed1456138c1e2932528254f4624a8a68988b31146bec17505ba35f449683db28c214528c1c6ad0d562ada74bce9723054f0e35686ab18954efe12f9196a28320bc29c9140a77b1bec8cb844126694eae16e93f927fd32ce00f8cb2a71710e4287536b8876496c94e5369889e4e2a6c5cd8b26af29142ef52ed87960fd26d8d3bd277d226635a93ff22e200c444c4b11866e0df244cc03508fa07ba3fbc66d27551bb622383f48dd336c43f7435d833e349c0d042778d6a1fda0f8c8990dd205d413b81f111622c1c57e8b110dda2c2c27a835d0c02169c2e285cb26d62c149f188209637127425089b492ab371c0d048998dd205d413b82dd12aa07c458b85e925da2c443768b1b09ea17d444c52ed95ee125c57849b9892e126c4dc49558dd205d413b81f112aa4f4c27a886906ba172c97649558dd22bf4376c6ed12a92bf616e941a8dd31ba413b82dd03e22bf4a1f8ae495fb50fc57e8a689813169c97b4afd89522b7c57bc5cb25ed29c62fe84f5263d22d6220850e8dd31ba413b8a708dd31ba413b8a6a8dd34d5c13b8afd15ee4f1c37485f506ae172c2b285430a8222d257bcafd04ee0b745808b1b0cde2bda57ed35704ee2bf41ab93c70bea1ba416e85cb27a2159404a944b28aa21a257ec6e904ee4da433793c318ae2bf4604541988724b829abd3570dd1504621792e0a7e31fa40af9472a77320548858922a6af4f7413b8ae514d24bb62548a64a3fb1fa4265512189fa4a9213bc1f127ba09da622c17509da0b74622427783e22bd413b4ba380b2068a13bd35704ee25560ba82dd03e22c4427a886906ba09c48fe946a84ef09dc33881f112aa2e8a60dd1f30ac92e8e62b8aa5108e1fc416e8ba302be21145444955a78e17d44aa935704ee07c42f48c1b06ae514260dcc1b15621a2425484ad0d460abc4df4c1b85ba17d4138946b02be3bfc9e38c570ce2448455492ed1836512a976c67110521f6c35c87950d12159c2b281f5067e4ee408784a9136e44b615786a2a2430b741388eff09f6211c43487f12896132c23493f292ab4d5c13b81f112aa07c4343853f05ba19d435a827127e644b45d1817125da4484362869f280611f414483370b414bb629f93f30d0e3594362869ca4870a24167512d85ba09c477f853f0bea4f1c2b2835525d9255662b867105ba25545528ba30ffa211c0af912c92ab0b741388eff0bea4f1c92183570aca512c4aa8868a4870b7413885f528d6057c344924328c612a425686a3055e26ea921cc570ffa211c896c8570fe2490c5cd912d15a54d5e0f882770b9612549f84c1b89fa21a2376c2dd02ea1bb427681f104e24fcc9ab93ff08f60abc60d535785ba05d40f885cb04e21a249ab86c50d414fe600f80310dd54ed6018803508f909de0f88af504ed320e1ad8568988b199423d93ff1837007c3754af5860e500a13bc1f127ba09da427c65709c909de5d482771542213c33881f105ba1aa456087fd236e215c4058c09162213d430086e10dce18d41728af498130b745d1c2710d124ffc01a943284ef09dc5d44ab38bfe318a13bc1f1109e2b0416e85f50bd22aac13b93d309ea226213bc2dd0bea213c13b827128d509de9e381f1109e19c456086ab05ba17d42f487fd10ae1bb42e28c830c0215ac1aa827705ca38ac5d1435d89e617d416e93d106ae0d748999464913309c48b882d128d608ac17285cb0b8a18043738857102a178429d849717bd213e0f893dd02ea51b40af8671109e2a8442387f1188a306c6048899156544868d4835308f9302660494731891306e60d914f17f13116338946d1542211c3f88c2b188a319c44cc46d2769213e0f88aab175217d40ba93c7158251b433885e9108e1fc441487db0ffa208c31b815f012a1804427846d1b160f14890846d0d122264a258565067e120408786a3055e25f2890c4f30bea169c2e5869b0c5211142068413067e0644922848102ba043c4d5484f82ea2aca0f8c84f03e230065848495163107c616e86e902ea505c60086e903e2213c9a48b1109ea2a942559120a3fb0b74a3091fd25f7031c28a5121a5f62c1c8908b0a98033004427c6e902ea4f04427519385ee50f2427c6710dd20b740ba884f282e07c4a1386e9162213d49f587fd10ae2ed45d886010dce0b948c953eb8d521aac63e53cb88720f829abd17105a209749ab484f8dd205d416e94170dd207c458884f52796) (q (ReplayFast.packedGroup 6 0x356a207c4110da2103aa58c47f069d52be1cb94ad808201e2a55c0512341527e37e84e9293d4cd634286f104ca4cd2a54c04f0101529e34586110de5529608891c8a94701741b051ad846e0b4a8c8d1ad23224722a50c6f304be1144169810302f50bfe18082ff01b5483e17f920ea93f1414297544385b2510aa4ec5e90be23052a4dc0a704b1526602991caa92f024c04c841499ef04b4152402385ba025404b80c9019633dc011549581ba02e29a9c0cb26a5524e331865505455246904871ca91f165c333548d85c23542a45c46d0901522627a852c8623071c18854878d1e16829e9c54303f2159a79fc1a5034203dc9504e93806e05c4a2742918522199a73dc49927a539ae79f8e931cf639aa5b6c6af0d562db2a42c095012e45c2a3fc09928fd35d60e382d082e705cc6ba529b8dae4a6c0d05483837a04ca657c047195d52060df91b89b0700c46c1547f865a00daa3ec3e50a820cb42b5547784ba090aa37c5db046147a601a80310d6646e48f480d728db4b1403f52c1a5820a92a35c4ff09fa311a9cfc6650cc64e7a9a4c6712691519613082128ebb0aec3ae5463887a0ddaa30c3dd0819515e276847b02e6515c9e584e4a8af13b49d584e107c205cc8ae5455825e0722a28c68f285e199aa25c03d00f12ee65dc8e9d0436411aa1fc2a5287b04043335437818a030c188542f84e650ba586c059161950ce0e2815aa85f09d401b542d84c6084aa15c6e10cfe2eba0e1c1c306212ee611082151d51248624a892095a72b4c5dc54279d8a086c83d51cf8166473aa11c66505412c6e24a8b1aa83701740915413838a0a7aa05c68927b9500e2789388a80303e407d8666a7f7171434385a0a7bb09d415053d189e634ea9d5c4ed09bd476e15782a0a313462490f4eff81b6029c9204d7588f6138217ac21d044e3aa2179c2f305e9315e62b84971551315e5b984a5134d2ee677f8b9095a712649e84ab789324eaa554c49b134525de24d89be8cef11e41f0422fa6962b1c5dc8d7504e219b416e867718ae2b4c1178ab68cef35d40f8867727ba115429584f50932476c5584677958e35d45dc8c5704e219b416e8677173a08bc56a46779aea2ee413881f109e21c0434486a1055e19dc72889768cef19dc55453e389324f8a5dcc27117714f4625389a6a757129c4e45355a7a2126c9d543d987b2452277fc49b136135d616e82711dfe07c437e9415060e4984185825f26a90f666ba83d922a54fe624c84a712f14f8e25389d0a7bb12642518a96a7ab12642518bcca7a7128c5b949778936125c4bb53d193a612945e753ab892e26f29d1caaf09362602768ced104f54d569aa86fd09e208ec299539f867a512211ac04704694db629c85de8e2710ec3895355804e08f29a5c1f126731c1416e932d85e20c6a994c68f0b3949a635486ab18812bd61a38af4a3fb20049b6518ba3fa46da8c3d2e30fa5312e3438c4a97730b740ba82d106060c145dc4c4b8e0222662e4869c8cef0b7444c86771562180427f8e030dc2057c42b8c4b22e1226625f867305ba22640af8ab10c02380e34084ff08de380c3704e518e02474a6eac7011ba92ee616e8eff03e205d49ff918b004e036c1ed850324d10c2e16e830b02de0b4257ac3451785132e1a38345177111461848e51059d08ee22c845101b508be27f84ca83e308bc0f88af50476461c62e4a45948a445a3aec0e90eb949f62ef8a4509992d4e3559436958b502c2a84ac18a8a49f2265c46f108e4e8c3f882e52846132a117caf515822bd49948b53045e2b142f585390cf20baa994caf514d9476e2db934b2855312e1158815186d20ee183868d107508be1178c4a925b05bc9f7422f847608bc56146e585e217961558314845f08ec8e2866d16a64fac16e86e515aa2b4455c8539045e1792372c23b16a6471433693eb05ba05d449682d105ca2b543fe88570dc924b65a98665125947162f58ad0a30f12646134c4b83e208ec5644c45a5461132618d39f186d2eee0ef8e4a96a751bc11d908895eb125411d8abf893e2aba515d1fd0f1525561a3834517751bae5a987fe84771bac0f88abd0dd608ec56046478c8e120241dc27128024c6a11dd3dd0dd62bd411d940305ca17ac3368ba927462e52389c0990e2508ee27681750bd61bac16e8af5125a255433086651dfe0b448b893ff10760b9411587f5230e28ac11d83db24d213d4220843d27f62acc55d8ac4956718045594a2b82ea0b74496866522e21fd416882e51dfe13b423c86610cae1bac2f580d7145630c427183c5158a4f1455f4b238b924bda375d3dd0dd52c7e0af819e961f47148b34abb986e476c373422fa36e1fa43fe88570d021b94422822f05ca057c13482d08dd707c45638abb03e21bac57a8c57188a057c5918b0f03e213f457a8c570d0221143f8885d108e1b843388601163d2c3e0f884fd15ea315c6258b0f0c021a043388a5c9647313c42287f1108e19c45914abb988a057c57a86eb18ae2aec33684fd285a1c649944abb8cda31140af8af50dd6315ca168abaa65350bc5cd4d7da4324b8c8fd4c458dd60b7433982710d12226261bc5390bc130c697a9354959b18042f04acb8bfe2c9a375caf50dd62556276817505ba24b433293ff22e2007c62294610a2a031c05c81a08dd72554276817515ea07c416e8d7d0cca) (ReplayFast.packedGroup 6 0x549e04c809509c6033405f802f003613a4275846306ce0ef2a92c0cd0192145aa91c0990126460449383cb121e11548a45521819a032c30c551f803600b410182231d45242e2fa890aa09b17d42b245bd8b7a4132a27c2e30635180e35886029ba3105c209833f078a37420bbc2db02ee08e4a2e4177806e05dca27532385b64c8c12a4b1d998e2c747214e899d122c2258ec38d1c5916be2db85af16393a261a38afa8aa73a243218552aa3b07dc61a4ca780be329c1b2551b83ee2af2a8cc1f72a19545e321827aaa2b19d433985d2aa2719d4028820303c607fc36786cb248a0952a88c28b0635543e33a8c2703ee2c02a86c5ef0aae20243ca946722b5542e2f78ac4aa131c9c709550788020d9aa82c4051aed540e1d283ab1c3145662f59158aa0329440888c2c95cf014c5734c29985212e44e749e1895612cc4f054479496043c50951e582121b343678673288e479448f492b809224aa714c48b090e38a2a7fc68f055149f62f683cb24f949b62f1926d25b1368629d85ff0b5e3682a7ec2cd266609daa7dc33909ae4a72a7cd401006d422e84589caa9ef199c14985a4a11726e424c8b2313c9419e11c82d4991b007c646504d83ee2b12790c6ad1051159e2fb85669d6317f498b4d75838235d2753cf211d623a9a790c21b04424132003d0852116001c7904ff1836206d47f85063a0ce418c210905ea0cf10742159066a9eb018c96e54f38da21b4c0d054f1806a00b4013801f05ba5172a77c1e11add50ee07381ab287553b627484f102f553ae36886d504a952560269494a9d3015c6e34a6194fa07dc53054e7a8da0cb403f46eb88da14e41a38e8707961baaa0ec46f22c13fe622092f29e1350747fc8f08a84717d42b6541d83163c224f7c9ef093630ea42dc65728451c660d6873a8dc7184c30b84410de918b612f82428c571aac2f4862b1026177ca0e862d0e3118ae42d882f0c561b8aa72c43106f542368469055042a41ea846c223043a411a841c6ff05fe1bd27fec5b722b13c5e78b90830ae2423278bc5750ae643b2785cf0b0312061478b4f0b9e16062c7fe4f4d9e9a3bcaa71cca30042020a7a8cf4f030e3d7a7a6cf61030e3d4278acf4d030e3d6a784cf15030a3c227fcc1891ff131b62e08c6ca83f0144a0f4c6d8b7616cc63654e1807e01e273bc149027e39daa6fc213051e07aaa6ec03b013d536e0f38d6ea9b303ac0b454d785c20682a6ac43909b6498aa69c43924c5534625f817a9f2f06b47cb54cf82fe1b72a66c3a506e9532e193842306dd532601d8078a98f030c06b8460a98b10bca1a54c385320a3418a52a983564aa494154c1a37e14caa5fc7b50e5d52f6028820303fa52ee2fb8564a9731c0429954b78a7e17142b3548381fa520aa5ac04f024552ce21b833306f952461d68082945f2ea44d981cf145d33ae1c48ceaa8d30cb49e5540d89d214142704ac5a81a18d4562540da81a1a4a19dc66109c2139419d93ca955710e41ef497d955625f42558978a7f32abc56184ad13012aae25c84b315554e8e9fc93a2a7f7178c9b7c2e5062d4d0e17d8314a5b719ac9a142058a72201440982050aa14b2e9b785de9baf0ffc6eb51418e021a723e3c66d22810f56036944f01fa00da006c23703e1001e2ed842707da0034004800707a608c43c387c6801b0fb42ed8427001a028c392870f0f5608cc0b083d4a0c316346854fb3807a03a40c28169292201e273fc285051e2c426afc3a5197d24e607481a902d124ce1cd83ef19f5067628e81af033924be07e8e3c8e8300f43a0492b86460e0c494c47f069524867098d5f0255246e155927a92270b94a34406180c24b2a47ec1f71eb901862508060903f17c440f48df90d22484030486980c213f4434891a919301b4035815a908b058442246f78dee137a160c26b058122ce97480cf004a48ac36b82e102f121d6357826b0e2120f675485771d79167e3028fe4840b30dc0fa822b04a1018673f820511fa22cc030807100da006401388690b3e172449482030b7607dc7d9849120c1167e29f807100de4fea030c06101a6034430d859f126624ac10288fd11662bdc494853703ee459c404879510a64a2c464459f91be018406980d1125619ec30d9179106e469c93d928b055621d4464406191be081447e80611266167c49585b310d213d498f8939040a23f42cf892b0c0a01c4036883d1252172c7fa849121ed20f643484f5263e24e410288fd0b3e24ac33f8605101e4d1c172806f00da0ab414f480f8a6e215c42c8801101e4d922cfc07100de17242cf406191be4b6c4958061262e24e2030c67b22f220d4885883d102220dc40a91a70b8201bc03692a5268e06ec1728061053e0aac43ac8b310ea4724087891280c3018449786050cf617a46b3853b0bc210945dd857aa5b701c403794b312724b6c33c820511fa01bc038859f0b8e24a42f785c100d614d488d892f0c02088410a8eb2a9674c5c46f4e7f9cfe24ca48dce7f1236125449951c78366471aa21c6ff28854f4605993d09ca313bc728536d8bd64db261bc5eb186d4f4e3829210a69b17e49a652178bd6485a66dc1c719b54cd637d933482e713b40b9539d8bee4f4a5b6c6a916d94c96338939ca3d31ad48f452398d121c049924e338d6638cc8d9917700fd2b3e09d8ace9ab7019491c4411835a)))) (q (q (ReplayFast.packedGroup 6 0x84a2c5c13f1dc90dde759920a81933d341bb8e572a3e03221bbc3771dca162c2c3858d1dfa3bcc09f95068b17083c77d82231dce0144101853f297a46fc76c437781aa39041098ee7006a0ddc1118efa86ef0ddc2458ef28193035472b80c902633904a6240c9a9f63bec72b856f0b0e16342c58efd1de610aca878ee10bb23bc406780c919aa33441079129052e04c46ee8ee684333b9409f8ee11dda41aca8f8e571dca04d4061920b00a23b9ca9082191df554860a48e57026a021c1d784851de5547e0a48ee4aa1f53ec77d80d719aa3344776950f1dfa541c779858d1cfd543e06b80d50b0e185aa83c1a70856124477c81c11dc6379c0468d5aa9f7089c72b54c584423b9a6efc1e11bbd52a614b86670662040423e543d864a0f4aa13c32706dd4fe63108efca6af48ec77052a781fe50f291dc2991ddd47b630f8efaa3bf0a2c7764377875e163449d8376a3570ad40c18178a30306b43e05149811e495a8a3ceb31cae0574146913384363ba210fc21f1df544b619987a4a253085c836ceed20d70a347744ddd866237727a6cf4d1dd9405e3138efaa01734948fd5009876e021a803c6231df93fde3118ef69e9b0a347704f4b851a3bb279dc43929f53cc61448eec9e2f0ea44694f138c423bea786c21d042a086c77d8ee71cae188c3b98ef69dbf0ff4a624ed98c4e3bda76ac4d708f93ae616e8f309d67053c776479b8f360b022c1c583228d309e1d391fe96ab1aac5aa44b9896612e46134a698282051c0a48f3a93ff2e44516811115d125f64be93f892f325e453489ff021e27e2534c10b021a29a24bcc97912b604444b84b558d5a1abc5aa4ea79d4e3e0c1f78ef69d4f0fcc1f58ef49d3f34a42458d9c9d3b32c464a8cb89d3719d42804e9981ce356a745c08f1ab53a0e7298e2d0aee373a740c05f06cd39ce02a8124992b016433a8c949cb71f4c97183d29a9301740924c95865a541a15ec675003e0af24b5c673192a25ac69ec495093e2c224b5cc950ce625aca874c958cea19cc64a950f093207dc62e4c958cea19cc24a849f2a392d4e24584851a912d2e7148d3c948f10fc1be4a0f941e15cc2ba8e30941f374c2b88dc092d7126458c495f92be415483d82171d89257e4af821f04323a724afd047044a3aa24acc96b148e043c507492785ea509a475c1c109aa47c2457cea711d6089c457491581c252a2487c90f094a126c519490f92be241e24b896291d7088c75348e58d521abc5a548dd992a1ca2469c053010523362f68b52911f1abc35588cc90db126424f8914800f170400347e38222455a3e2c4f10c050c761e585ed26ae1322003c007063a24da003c007019a00bc1be85a723d61a1c2d3912d10da126c46e431d800e0334017831d22ca312c1be431d91d615bc003836b0132025c04a88f3119646bc469888f1156254c3e286d9262e46048a682fd1ce6241c2fe8599124e13d44878e5b02c25074237900b202e402493e87ed063a18d43f184928f8b22ac4a988f305be46bc44780971196234c38288e5000e0dac06680cb0126006c01689590c32180471987c504ae355436b84ef09d2247c48789270cde11ac0b08b529cfb19b491d4e73800e026404984ef0bf234ec8a483a5120d39b62fc91289cb7548c1e585f9121d241e2e1890691d7001c066802f06f923962f48952914346ac7a548839e263fdc0c48f5890c7108c8ef47c58bee54a2003c22710c61f142d391ed0d1245042d388e523d603340658617005a084c049802b0036025c00388eb29d613cc0928883114123ae2fa8e6c800f00b40658213019a02fc23188eb000e396c7594e6da2660d5ca4b4e5d84e25212003c0971cba026478b8093012a15cc2b88007200d397672e85730ae241aa72ed0a10aea41b272dc5751da9225e04b809504e20b52431c7c50b4e4b7c06680cb0b4e186472d88ab019a032c30c85a70f920abc431849b112d396e461868f0126025c2fb824f04aa07d4364869d12a6234c45e86ab0bd24662441c093012a396c2ba88831cd9396e04980951cd2220e72d888298133974732494b9e1a3d324a1cee70a9a3bc249ec4e909c91f163e285a72a52239634480bf003644b490548c3812e025418393ec8f8b1f142d388c3129647ac47548c38b4e16b44a191eb11c922be10e8e988f8b22bc73987c52a3e0264461893d1812124476c4c099812176c2488ede9813025c75c493d8b7624f2461cc092a4122be4578c09013202542d38e7d1186138c27386c70cae19842d082890d3e24de49b8495123d230e60488c31cfb026404a85a709d2139432b86612a42166a3e2c8af181203340648099012a169c3e28e730a2a13a427286570cc23fe42cd4e739812549272cc18703a51f163e288af1812033406585a70d1e0a6495347c58ade547c04c802f003602542d38e731d0a3a042628429064e39641e887c524a20dbc1bf838506ca39f272cce8501323a0404a8e73098a024c72c802f00360fa41f683ef1d0639f474583632a4e249a745c0991d02024c72c80cd017e00bc00d83e907de39f41b18c4b08c522be4579528918703340648514915f025404b93ed0b4e47ac74d88c3003600b41018097012a239445781f71d153a6e00d802d0406088c74f4e8b9d160aec74d552b812e025416d82d298133024a944eb989223ae2a94c5bb1285) (q (ReplayFast.packedGroup 6 0x8a2743c3471d0d3b8e31d911a990714fc2e38c829dc30b8c0cf4ed980b601440ac4eb38bde16f272dc4450a55395e2f891449c971fd4a7f4e2fa0920b3a704c03300420472614c42f07fe4b824f0c9e11851381636286d3062d379e16c83189a17342c4f2c9e5092a274a6d4c1c12715344e1388de49a17127c24c89ca99d3195c33282a299ab520c1514cd38bf21182668c3cb11d21332667cff9236524ee0378c5a918f17dc2b5473d867e0f149e84411838e1452153c6ad0cde51d2148c5f9239d086633186550541082ea4193ec83d31004a07413185c20c6a00ac3250029040e98092fe81930324463820b1cae53140f480c502063bcc9338efb03c20a441094103841610ac0988efc81931cf47748f311dde0a9c0468ee3001e24ec77081b70416395c08180c91dca04f49418da90ea2060c1e68218854f24ec77081b70416395c03187c124ae1d9c91b893b1dc206dc1058e5700c6040c0648ee5054e104477191ab2501316e0f08ddc984f0abc53a493b8206032449d494386fe1dd249dd14702650ade21782b683d307a4463cee90e7b082c70441ed89aa05ea0f4c1e904c63bf47fb81e904c63bf478981ed118e3bca0f6c1e904c63bf46138eec83d301bc1058e5700c603240f48ef724263bd404881ed1de6108c19382211dce3bb47208289051a15bc7778ee1036e495c928839106dd07b60f48ef700de032421880db005e001c77d858d0756344a0f4d01703d2161c80341e983da3bcc0648623042607a491641ed8b1a07b22eec4610b1611942fc9168856f0ec467441eb83d6084a105c20b1df6548415b8efd04163bec003806b0192098c2ee80db086a3b622eec20b1df6038476c42b784163c4a10ccc5b02f1082e10c82b71dc2177477e873d1de60ebc8ff820b1a151cf615b950e8bbb08647fb448f875e163449d837a843308641db80e129c508661db8218856f040c0648eb30265094e20e838104a507a677e843b1dea110477c8389064e02440ed80690832333c669820903c207a47738eeb12861ce492b8e4b0c4e1e1c92881dd06de1774247848d09221cf477082b7247507b60f68f4c98b70ad493c4c279bce0a34a874785835a075a2c7c32b184d162e23084ef08c90dde0d78e2e8263395c10d81311dd1040e0818ef306ee543a148c59927f1040e1bb8ee1020610f46854103806645941bb810322c61c841488e570b163ba42c78ef71c0a52bc1138ef120c23bea2c7c3ab074a381477d92d71de1162e704829182061d4c3d4837f075a0ea47728ef71de21484148906a82070ddc770803319aa33442c581b11dc6040c082837d0f0a163c77b8efd07563c4a3c2c03319aa33441be858f200d162e1bb8ee101ca162c94143778f0a316c77e82631dd20074062821b06ee395a62dcf0d20d91e163c291df1ddd1e1607e8ee301fe039401882e50f0a396c3ad8f4b088210ec62d8ef89e971e147a58ee9020203fc66a8cd123da160c10e8efaa3db1e1407e8ee301fe396c96482e5006208f430e8eeb0db2471a62dcef524ba0aec62d4e5b8f0a03f477181b31e963ba4033808d020203fc66a8cd125ba396c20e841b1de63bd42c794b29cb703f477181b3011a3d2c774806725ba00ac01280c90832036c77b80e11c13086c72b4c5b847a3baa3c2cefd01fa3b8c0d982e51e963ba403380ff006208f477581df0576215404680e50f0a49ac3ad921902da10ac21384bf1de645dc77a423d848649cc11e45698b22523a112d2730fea0b5a0f6c03506fa52cc5238379083210f477a8efd1df247b477481e91dd6176c0f683af074e395c7788e090a360c9472d91b483db078477381ed1df615a41128e56928706e40dd93568ad33bec77c844507523b9429585691286316a8f6c43d1df210648f683af074e395c7788e090a360c948da87d3042e4b8c77383d303c6176c775523f8756328a098c263044e3bec2c3813085231efc778837f0a42032466a8cd1251a3bcc034841d0646122c675862306de3b8424283e91dfa15bc77c923f262232dc7758eef011e06b48c0876703ae04d40998eed04ea0404148528d8c4e188c77d8efd22671614a59506b888a3bd4753841b0899379e7868ee891ef052403c421fa4be53da10ccef301c23bb4a7d950e84173b941998ef501220cac77883350066334477b840f1d4e106c2908395089a23dc3e987d125c61f048c091fb03523bbc25f8ee3199a4ebca4040c9a266395c064837f2a0e3bdc06188d3072a3bc2064d5071dee032420f8ef9038a3b8477281c11bce148409f92a88193541c77b821f20d63b940648ee900ce069c96e876d04163b840e28ef90a3e08640eb52218042020210cc1c504323be2105c0c91dd2019c83581a724ae4a341058011027e356a835c08d1dc606f40e08ee11a17121c77c421f8ade548c77995071dee087c72b8ee51a160ea4778852120d6548c77994b32a0e3bdc0648ee900ce069c753844d0f821f42685d5231de6035c1bd421f8ade548c77980c91dd2035c9108ef11a16087a910d51f2a0e3bdc0648ee900ce069ca57871b24421f04046800f1dc64a0c0de8ee0a0d70244835552389163b840e284851df1541ea838efb0192548610e8ee8aa1f122c770550781923ba48998e570ee6085477354fb829e021a899c0c9226544a60f78242a0d752cc77a4f4d8b1a) (ReplayFast.packedGroup 6 0xea402892df2a76166c10085f90a8a0d9a7dfc3a91f52098c0d580650a42122c84f90f7011e1084451d1f711453ea68df83a92a8139160f0947f04ea3a6c10181570aba0d5c147866708f6503a12dd1bf1f52096c7df813f203a39140a890c49c8b391407d827503c2014490580c51c1a390280ecfbf01ee03947d4825b03560ea40f08051250648dc3b5848b203a148464f8e5903063ccc06e8e912a5b0d5c1014fbf9f7e54b2aa0c48b21e154b663f825b0752122c85c4fbf80a2078403580bf2a7d38364a4820284b7096c7068fd305123f22706c0511d3601ac14c80bd01ea0a5c14e8e0d017e316a12dc0511d3601ac172825b017a03d414b829d017e031ca738c5a84b73ea40d683a9237e014474d81e100d6353c7f68fe3083a01a47e4825b1ade31fc720828f050a14fc05f940118b529560a580f514a9096e02880c504b6482c05e8fbf026a54b404791f49f533ea40a890369f530ea481e805103c201ac90580bf2a7e03d42458fa8aa7f47cc101553baa761402a9ec05104053dfe2458f7e8a030144280553ba5be0ea48f3553981f64c22667cccf00fd3fee29d85ff06393e9637e852c9a934c246a4856a9b4319ec6d04f9780ae080a5b7c6a90d5e2dba7cacf95036206ac0db8ffa9f2b3e540d481b31f493e567cb8f94aa6f19c40888fa09c5f38bc16b553580de00dc109847b1291498e21d942d24c611ec2b455338b8e4b7aa98c43b07c135b66b68d2ea64f025c9934a7f811a29fa1f8c3f107d6177aa97c2a905564af2a96c5211fd9410628e851b208153e6035804f29f12c2e24c8b0aa43725241094c7ba43631eaa94c6590cc61672a93c0b30bf24cea8e2d1c515913b460fb85bb1da154962f891b6aa471a34282930aaa430c34a53551f931e1692a8bc5bb20912b6635686af15b1543e3369158a5cf19ac97355078b8e4b52a82c53f118d398609f8e60a9f7024c127532f8bd2264260dc6010bd245125b4c5ef209128ae9ce8c1a8ec3058451591c884c333a413093108ebf017c5b4418d831a1d843af918f0fd24cba804c0e12011511ea7d9447021a042c58454fb93a625bc08889928b6f16dc56250438c4e188482154f78cde19c457054f58cc6451aa71c26b1d2f07dc74b512f822244ba5fec5e917f953163318275183552fe36a86d3067615aaa55c5ef0bd227aaa50c243049d27162f789c4a91f1964328865f0cca44a2a35d46b18b139660d48e588c1319fc3044ee784ea3b9a7a5c1a91e953be60208ef8a7b71a049ed4acd8bd22b32a3ac08f29e9515e0189456a59f0b84a4d422f8a9608ba943c423259d481638292869dcb0abc7724ccf8d62333a8cfc245233d05f6902817c9baf10bc6eb534388764bd249cc185127100be1559342804700bc01153058d224c12798c6fd1e61475e0de91d6a8c3037ca82545f86125282a15c06b29554b4e969942aa6631ab49984acf81ce2b3a749c2dd1d2550fe13a943e9d2f17ac74b4abb8bd62aea31ec66f0c79515e00e9456a65b0b7c99640238036008a9aac4eb28c1272e4e59354a3a713bc8e949b9892a26e2618c5eb1861464e16c9192a7f313aca2f53a789ba4e9a9f6cbdb09fa2f4a1bac77506ea104a9ebc66b0ce22c4a6d4c4db1b51468602d91a0a71710941f5851f23f6461c8da491582a224529b1c4ef0a661b14206535780ca06dc39c41ed837e37a20cac1c101ee06540f6531389b6454a988c65726253b26764839107120e0c7654ec99d920e6c1ca8ece9d93436c1d08ec8a60313bc2fa845506ae103297fc3b7076a382a893d1df05892c5e0f88b078bf2449a4c8cb071322125458b52d78ed648dc09552c98a96173277ec2e11df93bae2f88eeaa4ab14fc94292550b3507360e684c2a527083c0f952678c0a203c9524b29a47204ca4c8d26716522c1c91c849b13214a36170831e8c0713bc301518b82c2462a58fc109163d4a1e278852ca50317e43ce486f8cea21ba933c499160d49761869260a47717243dd521d8b8a47aa90dc6010c0a31da63dcc7b0bfe31f21eec4eb0bea0f741aa8414a3fb10d423246098a7618242bd51ed8cda19bc5e451e38a8e090a58dc5ef0c0247f490b49cb8946129c24c89b4894b2c6c4dc8bc7094a272a8efc08f2435473e02e83648faf4f5c3eb51ab89e214ca6b0d3d71ac1456e0fb93d722cd451e15182a504c207aa836d0291f6a04f47544a45879629142ef506b8cd64a4a830c1f70bde19bc417882922b620148c7847f243a459a55fc495157d41260fb9016957f2a1c8d18abea04f011c1a594bf0141405e338882f0d7220143ca95170aa13fe63778ff8a00f06ac0e94ff7828a327a7d9c14519093d2e0a18fb29443042c0878a209da309ac7684f318d16142430786f0802b109c00a4b0580ba4e341b2498f866e45924acc959160a0434088898e960b273c0858b049e271c149154f0d8c0230da77ec2ab06313bee34586f49df30e6c0ce928711ed3bde0a28c9f23c6321277ac0e90e811cb6212872c9c6f035c71b4ef3834201540cf48638122218a778c5f30bda31ca777c0f702f53a4602a80b697eb51ac634410397ea040a747ce8f044208547484e8f9d1e086c8134eed80a2472a775c4490c513ba62f892da8f8f17ac3e34ee7a782232c17880fd22120aa2772c6890d4504be097827126c51dee2e091790ef6))) (q (ReplayFast.packedGroup 6 0x80c2fb855b058606cc1428753040106ce28c80d901aa032c03582610546143c28a942f097e4d5436c86f3067a164c3648da904aa351c0c1854503663e6c3118f9e836706cc8e382bb0f4248240b545459f7a188c7e042c383c201440448a3d053a4b1c11481e1285a519437c85e5093e31ec5da84fd1fe50a7611481e100a2530c10185cb0c2908a60f08a3d0426036406a80cb285a51941db85a700a23a6c03582030b96156c114829d052e530c3a982010a561be45d38ba5175217a496d42018402143a114c089147a01440f082c30406172c2a5942d28ca123c1db85a7026a00ac1bf81f5041201cc51f8157055608a47e88c5b0a8908a60d681d704521dbc3bc877d079a469c41f927905da214c90f8ae898b71ecc3b681d70c4606b47ea4a3f947a0784a1683b71f4e188c7d547158e2a3f121a7c47f00920d3a2a2cf411f9e3f34024832329610b0e0f08a3d285a51948848089091e0edc09a814b02a23f0c7d1806905863fbc7de8fd10856023c0d691f4858710740348545035a075c3b78767079a1f04176808f058618147e04a3d80a204aa3a9c6b30ea525ce37e94a68ea7199c280c47b0a011c563118fca8b273f442a2c6231fa9140623c803684b700ac0f0824b80a2080c29f94bc82cf19f48bd412b83c24832044c05124160314720802b03c202242c3859129790226095848f011104ae028920b018a39040f0953304050226028920b018a390401581e10b2652f2015c3b500560224028920b018a01ac0f0800702ce390434783a904b6092c313812a84b7482c062865b1902166a125c05124160314720868f000e3a6c0f0806b18b6500429f820282cf09d4a9f408983c20ed401580891dca46fca168c6d28ca084c06c91091efe1c541d4837f0c4e059a100c5170dfa1bca0b3d04302ce0804193848b0495080631090f882cf18848794089876a00ac31381e100d60ed401580070a0247cc1ab825b1a8e046438a80890512055a044c1e100d60ed401580070a0247cc028835306ae096c6a381190e2a08040448183237e0ea44a381fd048a039410885631ad615bc09a837f1f2a4a0c3a5875324121efc0b394cb207615147be4167a04243540b390a284b728f412d805103c201ac8df83b50056001c03e868f0752251c2808353285e07f42b185911d36095495a897329f20224108800703c208f41448ced216a12448614a3d876a189c0154597947a126451f425b876a00ac313805103c23a6c28083b5075200ac00389470b221b0438a91bf0d1e0d4ca7c8157051202242cb825a81131c548df80891e89251e0f092df040524f620e8421083643b238ac3b50056001c0f0805100d61c523aec52b127a145a38ac203025a47ca044c1e1076a04241008715026a46fc028952d1f363f447ca8fa7011203a40c29495048a07447de87692412059a38ad1bf05321c522cbc545075246fc6724545840204ac09a91bf1f2a165c7878545237e0804044459780a246fc10081e12a5a52546a382450306165c7cd8fd10eba3ef22cbc201025604d47ca8545a5ae0742095c2010056001c1d491bf11da15142cb8089128e3e54672812b026e3c3c91b876b03a1251e1d4802b040215148df88ed000e165c044819b05121eec4a38ce5891640ea4a3c1ab025604dc91b876b1e1e25bc24f81d281133e6c7808fa703520514044471585123f122cbc0512416031c3478e9b03c201ac14c829729ce316c0808e0c8a8b46fc12d8f45051a3dc212dc48b1ef90806100802b000e0ea40288e9b03c201ac12d82e50a8a482c06280c71c82539c2cb859112e6080a2cbd2df0a01151674d81e10406055c2ae856306ae53148f9828f020a199c359940f00fd096e100802b000e0ea48df854504b60784a1685910b2e098c0288e9b00d60a2414981571902199c0828c5a8a8b46fc1d481e10a024b7ca32825b9fa2122c867424b9fbe3ef47e88fef00d2251c04781ad08561c52100c02b000e0784028806b049500ae8df8545005608047f6424b81fa54fa100d1bf051a4312044c18500863392015c05103c2080c1a981e1040250b42b78f3306fe0ea412d85451d1610746a7809501260334926802b1e8e3fa47ce8f03284e010c0c4824b0f7100ae028802b03c250b42b78e9b05320a3414b856908fa12fc85f80930112025420e8069284e1ee492892e324ae4a1c1f68f2b03663c426a7c56306a608040f0942d0b223ccc1d485451d16014474d806b298a47cc6a78299020201fca284d4f86a650b42c8856f04c61074034837f1a9e3fa4a9a89730122509c7ce925124ae069c7f881b30882145c3778fd28403151402881e100d6080410980cb018a482c10191f3025a188c7fa4f339e663ea27bfc32d1efd3ea619681e100a2080410980d904063dfe1ab83e09e670cb4028806b03c251fc04c8e9b08764934a17926306ae14026b5cd6b08764b12745cfe3051a42e2722c1b71d1515162458545075240f26b5c09908760f7ca62953492e70d4c04a91f3020a51422a2c25b075206ac7d485451efe04ac91b876b09163fdc0c1818b1e660914541454592e60ea47d48fbf1c82080434781ab0252096c028806b0a020d4c2b183570a8a482c09a8f7f01ce35ac722843b0d660f7a6b5c48b213e43ac20d8e8a8a8b037403e82550d920b7c34e82b31e5235ac7ba42018d1e) (q (ReplayFast.packedGroup 6 0x220c0c581851e0d0826274847c8373064c6fc41b39e52062c81b41938b764c0a0b6d0450a4243fa095c36506c217d496a402b80a207840158083018a031c720812b091e3244125412b8056014404180e10256031472085910b0e078405f8e9b00d6080c0c9806b00a2078474d802b010602fc77680c51c821a3c095859101c2031c9268587049605b4101856303fa030c92281b30662199ca7c8d6502ae0abca2d83d90a5506ce142827104ea1eec0ab93091dfe516a0c9c68f0ea60a143dd945b0a56527c92a416d852e1d4ca54412b83c201440158083018a39042b78eed01c2491474d806b128e16046ef8193025605b424586231e0a06e47ee416d82da122c7d3416d817e1a3c06380c302da082491c91370366122c2b78fef1e023f6404583830c2a06b40d48fd1043e3e6a0b6c48509163faa095c06b00a2078474d802b010602fc0628e41128e1a3c2c080e1018e030c095903b02da146428e90ef0413143c28a875328b60a1453a416d80a200ac04180e1025643cc81d8e25018a3904776894703263f7c2c0868f026a031c0618209085a109c87790e902da080426d92a901d64062104c0510056020c0628e41128e064c070812b1fbe40ec0d592451e5e022c03288a2825700ac922812b0c463cd2095c0510056020c0628e41128e064c09586231fc904ae0958623207d04ae028802b248a3bb404180c51c82251c6ef81350256188c7c08151217504ae0d5808b01ce24846ad8421025506e66b6825282db0784028802b01060314720868f1dda3a6c14c8289052605b40ab41b3818e030c05f82710ea6516c29586db060e08020c9c0510056020c0628e410b02078434780e1018e030c05f8e9b00d60a6414b82030ea61714100852b28b5022679790e907de436a015c25b03c20144015920d221100ae12d805103c24834044825b091e06cc01583b70412054409a81e100a201ac109942d0196064c1478491083e06e41308623203d0a3e24890b483270a3c0c9819103fa080c1a7c5f704a90a3e07b8a19006d0986046923c82db0264333833929f104ae87083f31e6900ae12d83b7041202240a881e100a205b4015812b285a431a015c16d04b6123c1db8209011205440d981290056014474d81e1025644241099465285a032c06a80d904c2054409a8593051e0d3c07b862b09b6122c87a462b9a26151671791b8869f04a47ca829d069e107485d434f9ab603ac245901e853b023c046900e851f05440949493026a01ac19e893d29f200dc34680e501ee3e543ae8d5b0a2a0a3a0b6c25b00a20784906816c851f023c046900c82db01440f081b30252022412d946504120544a49848f0426098406c80d5019644242fe83b7026a00ac74d828f0d621a3437c94f904020cf425f84db0c4604a47ca816d20210a3e104808902a206cc094825b091e0784109826101b20354065946522120edc09a802b00a20a3c14e852b0a2e12fc26d8f950c4605b4245901882db02340758a090e9648dc904816d069e427415d90ce869f01942159256853b145431190c2851f054409494930bfa01ac19e803701ee1d7428a828e84b708240448151036604a401581e104b6519414e42ed98ba125461a42c38c0218aa104c2090d620d3c0d981e100a21514a32942d0426031410482c30ede482c36c813505da122c7c042ed836e039c9418751079a0bb23b7c76f0916434a3b7ca4f075a436431390d685871de4161802b0a8a0784a3281b302521dec14e83b7091e1dba3bdc779058607842a29465285a082402882130d1a1be4358820301b203540658e9b00d60a14100834f0ea618842ad90d08ef30b0c0f0854522125194a16820900a2084c062920b036604a434686f90d62080c09a80d901aa032c74d806b0f420a143bd834f04021d4c310855b09a6427c87580e50ef11e860f0854500a2084c062920b036604a40ab477b9e76199c2a084d32626041a1a7c54500a2078410980c501b251940d9812900563a6c5278e7f05390b0e24581b28413151402881e1040608242e5834f00e61dea104c34f03c215140288213018a482c0fa820900e60b0a3bdcc7b260a07d4104877a8efb0b6c16742c39dca0b0a3b7c623219d0d3e0f08545285a44240288213018a482c101854b026a0364a3281b300560dfc3b783b7091e122c8798f8121a6428487080e708fe01240db8e45250624f43a587af069e0d4419083e907c11dbe3b781e10a8a50b40288213018a482c101813501b2032ca3281b3025200ac74d806b1dca0a74a5e865b09a639fc072848b1f02438481f847f1722127c9544779884e39123b7c1e10a8a014410980c5241651942f2471588360fb422692a30145185619182288b6b3edc6854593891638ca2a2c1e100a2483412d428f8916121c877862321e906ce01581e1011206cc147824b03c201440358213025a080c06584d329790a3e0d980890056078414794650a8a054414e4545836602241478ee503c250b4a32802b03ea0824039829d055615143108fdb1e8e164c23f8b8c8b27164c2ff8bb08b2719ec3bd45459fba3fd47a4847f171a16d45c842c398f64c143bd429da92652f2147c1b304b508a6034842b24a506ce0f08a3d03660a3c14e942d076e1c520d9c29d0452078451e821301b20354065942d28ca442424783b70056014474d806b03fa) (ReplayFast.packedGroup 6 0xa5e2fc80b304ad08162f7820482cb09ac57941638bfa39f2081c3cb052d034e0698bc1177a16ec3fb81f715d5034e8f680d302062f142658bd70b764562081c0d3020647b40b183cb057e549473e87e90bfa0fd498f416381a60afc5e685bb20c22642069cc0b020616ac8f68bc917d22f541e5846d1206240437d82bf2a4a23348928797101605840b1816509ea359c51c931f17ce17f406985930bbe08b45ee853d103e13e41a4870c8b572d1c5a28b3f1682092e2dd834707961bac5388296820721ec60591ed057e040c5e28bcd17922f3c1e5824b17961a2c5b991b71cfa1fa42fe938307eb13d4a02424b8b56359a081d1ed02060bac43983471816092c5ec8ffd17ad092e8f6810305d621cc1a38c0b057e54944178829101620143e688391102092c1e5936d0c3e0fd2440c347242e3a1c5f9863522f121ce5f48beb17aa11b4466912502c213d451c88730b271bf47989211298e118406f924115350bae1758b488207302c08183470b262fb47fe8bee8207040c5ea8be917ce11b41e585ff0a763fec965933f09ea11142958bdc90ff0b7c18f4593857e164a43dcbc309322eda43bc67b20d521ce2558bdc90e3037c230486789322faa15fc6a9057e219c35482bf17a221c45fb923912ed21c635482bf10c9219e5f2849517a1219624c8bd08edf110428a42bf8d562f34432876f057e4e6c282849517c1219635593d517e521865e78af517d5217e2828dca8edf1ab43558bd68def2f1424d89b6857f0c1c15f46dba872195c27486f68c7b14148a6459f85fa40aa15fc6af057e2cfc5a1859f095a26622cfc6af11ca167c6138b488c5703bc1eb459f8d5e0bae24c8b3e857f1ab43578b4109d2239408ec5051f49034e3458efb0de20b942fe82bf0c861782068c6ad2245033e16591f081831a3c1be4071841e4ca2037d2a70265006600c91a30b3d01b632882a880d71c1418c40618e0a4a3200cc019120a006436d40298bda45ca013c215194100964188eae803300642cf80251236237a012c0610033167c08e862b055601b401488610b3e18ac08e82ab00da00a4012806f00d6009c00c81fd028a3a3a012c027003207f4012888102462244037806b0b3e3a3c170870501820064a4688a1033e033c05c92910bea22ca036c4f110be222c25988868053167c31582ab0e0a4ba4038806f00da01ac31e802922d21944324864d0cea4aac15482e505fa3a3c45785cd019e21ec887887e819f01bc036806b019e34b410d8c92819f04f409b8c8e805300a42fc80d307c217dc2f3859f0e0a18ac31e82df05560344067807100de01ac01288af0b4e1734347876f02620b9417e82f10c321694330853506ba46e49d584f505d622e449f8957129e07dc340926c85d7100c45f89450cfa0baa3b7c5f700de01ac45785cd0d1e17e42cf80cf0182009400c80b7049e4fbc9ad463d8b3e0b7c9748019004e355448b462b8b3e1c14974806f00d60064013862b0ede0b7c43286d70bee18f2432c8c9023a13c4442885e8edf01bc0358019004e07f45dc462b80de01b432886490549047631588830b3e0aac4338873023a21dc43d8eb310c90476441862b0b3e0aac4338873003200940c1811d2462228400c859f055600940c1811d25d20304037806b10e21dbc05b85f922d2323c10b8d068edf167c0128183019e01bc036806b112605e413882f129fe1dba449c59f01a2009c9e094a090e3167c16f818301820064368887090e700640c1859f05be4ba406086750bee45a4438c4ef016e0962433c0190c56167c155802511064ba4067802703ea355410185f722d253b427793c110ce21c446784b3118921c643888b9096622c2438c6af233217c448684b31211219e433886510e621c435785f12a6d18ae2cf806f00da232431581f524f60a7c178889310f6219c43f85c123122192449c8c90306221600c806d00d6009408e8e6a910701bc0358c791772220c45388911d66226a441c06f00d631e445785a71106060c2cf87050cea541c442922b114e167c448889d11260aac33d826b10c2042c7a1488580de01ac45785a7004a006427484ef024a48d44428891114e2a948c192e6914301bc0358f650436399a441c0c1004e00640fe818311061b4c05a859f0e0a0c6c45082ab0306167c067806f00d6009400c811d05e203240bc8c091e2a085c10f48a18306042491a8884910701bc0358019004e2ee4629892690d33e6473c483f9d1e052409f8e77042a39e23d0c4bf07bd1dee25f81688ef31a248a0476f8b9a22ba3aec2e301661d462fc82588e970b8c2fb94028df306bc0e946db8946126447d463d84062ee2315c06f00d62ee22cfc8d50c7a23bc2cf88f50c562bdc471462b8c56239c29b854b0b3e23d4456908722ce20243ca885325162302315c8d50c7a23bc2cf8b2311e9167e43486d911aa034c068807100da18f44778c4b0c56239c30d8485090e167a31ec49911b118ae36c88d501a6034462588e70c3616cc302868100e201b431590f709163fd2315c5cb24ce238a2a7c5370b52153a2dfc05d1745164e33693708b230974a474581a2124c6a248c35720990fc631e827d0c7e19146dd43d987e218a214bd2171b9a4db2149c04f01050a3ea8d8a6c843f087c450425b84b606240c38f6284b703240c28f1a849716fc9d08c70843f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13cc2d54ee38cfe3b8a35bc6330d6d36862f48da0912716444494f1b8e0a46aa038c54700e1033e0df80ce8a9f17bc2a7432f865e452a6efc03328ad302637e8c088b2315046ef42c98592164278ac2cb29f93c46357918a9e0f1aac89d486380d2218a782c5e925953c0e06a945e901f16ec4074933808e24ca567c03d159d29162f68a449dc716ec93347c78d561f1a35bc6b71dc53bd60a38ef49a1306bc6844bed97da27ba675c41d19d51d060a3874087ab51341ea4a438d5e46620bbd52b02ed22cea2688b293ab42c485c83812189266e24f8a42894f1264253899a91bf195c46f40b1804202c402e933a89770cc492344af895e12ec4ea48658946219277fc5330b693bee24c92689dbf215c9fd4e9389e2523407b94d69d1f18646c84e8b8da21af4333940122253a1e11582d49cff0b740d24e77894e270272dc6c50d92094217fc2ff222a527c23e4e4b88de13fc8c541f3847207ca4b9c7050a65164e38291d285ff114c22d82ff0b26142c4b984ca98df18046374e4582ba03d40ad4c2f893230ba633c1df0bb6477a631c49927b130f6236916093e34eb476f83be93bf30f425989f091c71aac93484ab18cd1f7661e84ab18c512e625c89de8db71f741fc468b85b21c1434582f723261b6ca1c86f30382238a712c0df2775383633a85f50c0537a627a8e5a9bcf0b8c4374a47948e33743784ddf86aa41326eed10904a1373634682a12a5e45326e5c2df06352ff62f88bfc9b77015c02d81a49b031a3448586f304c60aa26b6c4f10e0a46126b5d3ab1a7d248e13889229a9f17dc8b44c118bd217c46084d2b81f6506a685d2d50da21b14a3c85330a5a0e9492a4ced806a33b2467c5f7119d33de32a82a899db00cc01091c10bee320230cc0c501b2118a108c2110c3133a634885b499cb4acc18f4cd582fa01fa640c0070b4e22442698564969f127c5a74c79875200ac9424c2f893e30ba62dc49f09322e22550caa109562a7a521c4991485314e27b8c6285af1a34a0a87f505ad30de8c6940098131a34187850b0de92fb624c84a7139d277e4ef84ab13992fa627486d694731abc51c41eb99d207aa5f3c15702b6013c9c84be181864bea5eed3c111964dcc7254bd789be1b343334bd58542053c154435986b202c42074bc9861a036a5dec303060a036a5d3c2a1054a0c0c6824ba586564dd25d1c51503821392112c271263633541124b6984a23e5c12a48ef91de45342858b4496c323bc48b4b47a29a110498b459f8556167a16bc6fd04e20c1c9d982a90a16520c09982d7006249da48bc6fd122e2d16265853296830bc46f34af589d214cc296850709952bc613a8cf695af0c9c1144ac185560182554c50b09952a6e13882dd282e0c1c538d4830551184610794868c1f184430780da921b0bf44864a3f8d5246f251ec6a90d5631ca51cc6ab16c128de17d80da946b03dc08f4a2b8c023baa505c1372875282624c8bc8936f13bc299499989fe4fb24bbc2e312af02cc27981a092ab1c14098494f8e0a0c7a4a3c5ef25b5251612a81e71f2d24fe13881c503820894154493da6e60aa2490c66d2285246e17b82d90d1a453498b94fd1195245e285852c921f0bf42f2490d8556400a485c6e30de524263ff880b186d241634588c50ccd240e2249144920352048dc850b261523ee8dc94d691eb371c29948ef861a25ca14bc2e3052d237e33086652a3d0bae0df819e81a7237c17580d3055a510a473c2bf22ad239636d868d27824534773850b02f522d617b86ff287222d437948df81a60bac46f89ca91c74ccc0bd827904ed237e15594428db7141436d48d98cfa41aa00cc019264d1d4e00c87528a03006428048d580324682467c0191455232600c94c483db00640f648c580322b02460c019242522fe00c8ddc82ef00640bb48b980325142269c01909a522ce00c945c85ff006417f48b180323a4a456c019273d229e00c947e85e70064179423b803208ea451c019285d228600c8efe913b00649b4489b80325122449c0191215224600c91f2911700646f448878032360241cc01919d9036e00c80da899700648884037803200da175c4cb05d620e491c8aa8910b0b6ca0b410d921e0444086898490cf0f2c73e483990ce17bc15f84992a2e2bca33bc6fd0a6516ae940822e89f31414a06867709c5034e265883909f2034a175c49516e9034e17591ed057e16ac44285ef0d721e54069849515e2529451b48858b562212069c8390df61ac406986731cda2a1243dc5bb16d1034e069887b107229d415884a4910b12545ee40d390f618f406948839a56138a440d4c7242121ee5b9883901a621ec2828c27137121ee5b98b770bde47b40698839023a0afc98f85fd25ee169c8a2887b08922dc243dc95522b22f82439c5f922d520e6a2d85ab81a60476274811c8b2700643458f31210514f62fc812682cb090c316825d0de5034e06991a302c913e61568a7481a7034c265cbc915da0d262f782bf2a2d034e0b280d305d62a1435886730df60afc736834917aa2bbc51a85ef225d0d2635886fb16ee47b41a481610bde11b415f91b723161e5c27a939b05ca0b0456f43498bde19cc73682bf2a2e282a175c2bf168a17bca8b8ad682cb05945e48bcf0bde16f45764165832647b41758867093217bc5f982bf22b20594579847f22ad) (ReplayFast.packedGroup 6 0x7ca083c2dd04e205c408c812d222a041a2c0c5c10b022192425c2dd1dc206940b880ad09a51b8e7c085328d271a34138830724c23604485812d04be38ba2c0c5f10bd2128c5e044af8a2a1044a0944038d1a0b6c183858128290c562e0831509322ff446c86ab28a613e424f8c2a862b17049828693106e12645fe83148677170455293050d2620dc18ac66b1df61ff217fc0d9236108667dd88951d4502e618a821905c20cec29f90870b8e320ca83868f0ace1b4417f81f1017247648518403012a024ca6b440386a619d44518e8b112102e636886c50d7a0d4c347853f05c219d477e91d11172228c6958e8b033e02e4448903f041e0aa217fd5070da21af484383530d1e320c2e3853f05c219d48d78d0b05fe22e219dc21908061b8c17e82f105ca17dc96784af05c2170433a8251067608ac84e89e111c6212c4fa44038dc60bf4178930508051b8e257821912aa33a2257c2190b3e17941788b6d260a256a201cb6d154a45ea10cc403062a12bc10c82fd0a7e171c2b385c10dc512be2578218867717dc16f833b04a119ee330865b29e9086620183150d2208642da95070556381210cc403062a1a4433d82190b69238e7e686050bfe2f4233dc4030cf6238c4adc5c120d621de24c8bfc8dc730bc55092da84334c5c34686ff05561b8c06582631c0a08641508af10ad609cc4484835824a0572201c31508060bf441a868f214120d620184af85e20bf417285c1260a2db43498835221641ac60885e90be24d1c60b440388060c54a8386d30e0a0c6a201c6910bca100c98b914d09f223942fe84f527c62adc5f68a79094e14ec18e927d02c22902201c7051b96179455285c108062db455285c112b621dc4ef4403919608ac96d89f48677231c2a19476862b0c5417e86910bca272a18ac5c10d220c54a2d82e112aa481454f82e509ea100c25743158d22516c34890d113961c141558a9f0da61b54299852d17ce10cc69f812d062a0cec6a494bf237e0572868c2d928b62a7c4e550cfa8023522851c273252539dea3e807e96574f7495e829e91f713c474988fa953f0aac4a74a79893239da4add21f25b620dc54f8b2b14f2469c25994a512b5400e17e9002a143171c685509f86b60d4c458509d89e21c146b692051e365304219846107621832432d2db10c9421e2e39478862b1c1429692990629420e37f931ca0c34914127504d8daa0962822c1c101b536861288e9118830314121493d927a49ca4fac9f5096631024fac9df1b4227d2620c9df1b4231025e8c4b313e926fe8849242895f12bc5e884b3137d410e3828be894f317c453c503f80de520c95e80d707c2138a81ecc4d18e25074606503b812e53ea81cc68d01aa0c3c4854bc9861e2f22133c30d04cd40ae4768254a03f276c1e589c6912b3eec44a49058d62241280ecc0d189a0f2c638490992124b62807cb5f092a2d42194c329045140362dd8c34980b17c460241ef8d6207bc0b24a4188d611bc5204ffd955e12545614ff58a7605845224ff3892a301a7f8c49918553fbe6328fed892a30fa7f4ca51092a292a7f2c4f32a4d2af62f78abc9fc717a49834fdda4b610527edc46d01a13eae1328faa9f7f4cd430b48619f7e21825acc66d16b13f661e5933098c330ec24a8c609ea31a3415192bd0de93c2e7858f5101913f5630f85de9fa747c40df81c10de93eae9c9831109c118d631a8faa8af714dc2bd4d7f888a35fa7a0cf4108192d3e24c8b4e9fa317cc35c4bd997e62f0c1e58bd88cd317bc4bf40b9834a02e406191b88af314dc2bc86690aa13f367e6860126c13f3e06280c70c353f369ac8c4094bb1aa452e4fc3a7ee3f0c872838921bd3f0e1ca838321e13f063008c429f7f3efc61a8341068a30327dfc343068a2ffa7d1d1031f453ef62f885ef18193ede38086a0938b17c44e24be98d662fa27d5c66d27513ea61be83ba926f1ab43578b5691c71aa4471486d90da24da7d3cc7b240531be2ff8c6e97eb2fd427b946a973f2e7c4164f998d7e1acc35e807f29ce3e62766c5d31d993ad675a91ee9e9f06a40d586dd22621cc2766c1930c190e7e76683a307320e7c7654e638736398a734c94b1cc60e1c78580c91cd2061c7a74e699ebe0e1c7b04e679cce08547344ecd9d9a0e6c1ca8edc9d9b3b341d090e4827b40e4766813d1fb53e8e5e1844917c518ae315873a871b0e34754436380be0d8a756c1411f693aae75683831d553e7e7cf85730aea42ea7cfd0730ae241f27ced0c521620fcc794438da0e60e3483b4eb584363ad27ccc41725c1266619b915d131d0c5e4cc93ed09ee2f920bec17d062d3e561cd83910442416a7c0c4330a5930ce62684ff18e9220e6668e1f263d1dbe66b876e90bf125461945058d6613b443744f998121a342748f7f0a0a217c441843b07c213e401981789eff0c1ca9148c5929a1f7646288b88cf719ec33c87dc9e93025c04982549e8f19042404257812e024c12b4ebfa48a3aa2743c2691d0d2ac624c8ab097f3127c5fc4eb59d7e3b1c2ed8eb49e87491412c4b018932127c58043f987960fe27a0d4b307753cd62f487fc9e6717a48354f2f8bea49fca114103868e040a545c1cf15153cae9389225034928869af8a21134d229e70588a70521298e0fb8a629743034c5e84a27944e2e8249fc305127d21d633888748b57)) (q (ReplayFast.packedGroup 6 0xf740fd81f916ce15849e88e0b085e19d42fb85dd01520b8c4ab91f903da17922eed3d105c6255c9d388b701ee382c21785d123f22ebc2ee88c526ed2ebe35a939723752d9e5b38465813202fc06691af08c92d9e2c882e318b622dc07b895688cb0a449e8835708c92c961e582c294af19c435c8795116e4d143ae49ef93de2eba453c6c505c6526a403c1f504a10fc633783f0815f17e444e80af114d09fe13f88070f2615543ef8f4693df27bc3828c6093df27bc52b82ab2519295e5928c770bd242745b38a570d5e09ac3f18c3aa13b427415589eea14319c43558f070c86455a84ec2d905e201ac6304fbb85e23eea5fcc6750ad61af43334a49a62a36ec5248bf90405292652481fe973f2e7c1cf50958b0e098c7204e17a18a385c85f87151e5106e62e981b89557136c555498b893612544c54b038cda2c0a578caf11641420e3b4920901d605a4835c4bf0a1940fe0c38f289827304c9528c18a04b2c6c539418d839e13ec0c65001959207dc5394ff18e0a16d22ebc2e10cea1ac437f85d69fd31a1ca124fbf846e08e49e3823b114d34ae3438d2a97df18145f74fbb85560b6413889bf023116f617e85bc9a2b1a3c33a86b504e234527d6c1fb03f200da7d5c6890565266e4cd8fe89f533fcc5ff4fa184c6537c14285689f030e0439487b124a20c8c129834d0ade4b227bfcf7f0349298e5318a8c9eff068407b94b49ea30ed4a4c4f3d9236479a269c05f09a5231635a8e5d11893c562fa93509d671c147594f0f83ea290a759c6751d653c163388fa09ab339e48c391fa849b015c6ac94e9049a149a646cc8d1bc1387e2c28e1e9cf3106c1f591b49ceb023c3e04e65a76a079a44ace65255e085444a848b1cf139967dd822104363eb2730c1470436050479e4a6994d2398409d81451ce939865348e611cc93bf619b8a469df73334a72852a9de34024a5c4ee991da0962768c0e10a653ace2fa91189d470dec1bc80c7244139ee3448fb69c5f018c0348ebc9b9b10b421590b69b43333470f86f09aff10d498f461b886a186a595c68d05fa2cac8a64d718fe603226a4d073085241e20efc06703bd254e04b909b12a534ae2e2869e9a1708e44ad41df83be477a674cfbf263d096e12d900104b63c3c7a94c79a8ca50b48cb4c739e160e0c4a54709a8e2150a14ec50d0c2631ec5fa829d21ce3e4481290a5212a0124074806703be1c2262dd39d006e07ec4494c2f8b9647aa2a1c5f70a8607e42b5453d8d6613ac29e46938dfa30247bf8692982f19cc35886fb1cd9304629d8f06910f057c4434825904a39041319196981f172c7724bfd867e35fa5fcd1e906b92fb627985f52535175e27985d697bb18146394b038cde19c45814b1b955e0444503473d96361cf47824bd785be400a535c1f714d5278e96088251c820a8c06a8132853f2acc4f141eb8d1219cc0f5829e92e307dc4b84bd1806209cc7a84bc182c20b025b0c06f231a04ca5aacb470a1e45324cfc6af0d56267a5a0d3cf279a0a7c9888fab2a512c7e3008a5c96171a0427f8a5c95f319b42f78ad295e316a45924ad984e20b6c228830712152b4e3418605156f13f452e4ab198320d1c6214a9b8d1a2a6a552c49917f1089634683070449115e06384571f51231613888c4954718044c84aa1847253c23fbc7f713212a6e183931a94fb215c8d392ad14c102be27980af269d29e60b8917094e3127c7f840a988ae02a2537c6ff05ee513a536c8d514cf00d49ae4a61a3922c7c1604a49880e3cfa440c1c1110128f60ff8130947300cc0bd49f59b4209624f0c3470901277e354882892b7151c851418182fe06024a3c4f1033d246e1da8c7892070bf46e648e392364f02464c68d1535230e3598bd684c306c413048a18bde3b4231ac273119112e65a391af18122282098c6350dfe0bf42e08131097119ae16f90828c6715a408c45bd8dfe0c6a25cc635097213e617e86ff1b9512e631a80b909724c5c2fe88c31b62238c2de8db10b020a3c6d8866b09f218cc4818a6691c718d425c88c3229a4c5c34682d911964f04486822b1e2a238c0fb81210bfa24245248d02918718d425c82fd2a46230c4a380b91b6216f24a3c0b91b622b640b348c385fa548c46148e58a720c72471c49f14d913e683585810d5e298225cc635017213e498b84b9017236c42fe866b14de238c3198a7d105e290c38b828f1dd62a8a471c0b91b6228e483544b985b2243425c44f9817218d427c93c31b62059a461c2fd04e22f7447246358b8218d233cc3471ae118d631a8eb30cf202e46078ef1147a059a33cc0b90cf1223e38288648cf319e43548c0b20d518d631a8b0a90cb0aac5a0484b9aea145231ac0b90d2222244a386348d6f13d490243d98c020f6231ac5c101723ba457c45818d6e18d483541f388b601f4071410784ca0c6a05cc107017217dca8381f28a0b0b8c28244d380b2096219dc2dd282902e605c81f30676316c08395070da22a942e08b611186223c46c433b954a170496d8ab0820f02e40838c5a862b45bc00c4107862a13c408386b10dfa379c2e08691274604745528c090dfa1a4c5aa88d883e702e473d411984e229c4168410781721a44569831506760b8c886858110ee17040838b6d11b1041e16e84f1020e046446384d30236212a08cc5f704e20d6c44884d31bba) (q (ReplayFast.packedGroup 6 0x23da000c14320ee0e2c0a19077040241cc20e84c71d5240a4000833d0c1a23dc001829d03d3052403181ad230207a2306c14320ee131c75490290292148400087210eda3fe43c2906e84030804838814320ee031c1958591a2ca11961d383dc8403131c75482011e3e40a40a4814320ee1484000833d067e1194a5687230f52188c73c907d20ea0ccc3ba8cdd0b0a0f0a100c4c71d52030c1008591098e3aa419e911e8bbb106c83a4201826a3ab40a382008b230fa4000814320ee0fb483a83f328d241c2263c14320ee131c83986230c4e41f483d83af1c3d131e06e8f1f011640a4000814320ee131c838859107d20fb483a832d29a62aac25f9005030e06a42ee893902d23da407280eb1f6a052c95e45dd883a01a43ad92dc8b23050c83b902901ba3c7c0618ceb0fa61c9c7098f6909163ed40a58a1a8a27061c25f8eef2009131e81480dd1e3e050c83b83f3008e33ac3ea87d30f621c9c245892b01423ed47b4818325f112ae80294d520e9119606e8ea9028641dc839841d018e03142ec856f0c46185c83e4001828641dc83c851b00010f76313907a800300041d1c36b20e50e2e311907c86d7121483c4355aa6241f21a7c187200900060a1907720f2000478f80dd1d520d543118627069e41f483d90750b1e39e483843559d52018c814814320ee107c19e87d106aa29fc09a906d290640121aac0630faa1f4438f8d09000601e21a7c14320ee188c313907d226641ea000d0290116050c83b9079083e0cf41a78d0900020d5438a907486ab018c75481430eea52cc1d7852b20f61eec2e08930869f0cf40a190770e361f4422683f307da41c483a877507523aa401d88f6867b050c83b80c706fe0e541c49071192241ca11dc561194d050e11d907d01c23aa40a182cd87360e8c1c8907120f6163c839429d9ff241ba11fc183030e401407b8f2c8287037c78f80e11d5208ec0a1911f1b6636dc49384450b4e395a0a1c0e11d5240a4061813520da050c100423b847e41c40708ea900c6037c78f803b011640a41cd88f70e3608ec83c842d035e1f0211dc0e101be3c7c814823f20e23aa401d839b11ee1c74393823b200a061c04f423b8e3a1c9c38d823f20e20384754806301be3c7c01d808b205208ec3e081ab1f6a028c1f79075125e060ca6e423b8186031405f842b084e41cc83a924b09b608ec8b7423f81c23aa403180df1e3e00ec04590291b6a36e4a66907308560e4447b871b23021f0483781af035206ac83c90051f6a2ee407e80bf052a0a6c45f81e709b24ed2100ca1b1ed107a63b3852103ad077e68f8d1d0dad072629c80b31ba2111439e416f8d1a4e6c154816f2579060630990cc82fb068c115938e82df1a248ed4127961e09ea086c59d0b4210fc97a40f18d0e1a72055c10d136a28cc0858aec812f222c00c820080ff196c9a685f700fe16442b28357012e1014922874f0c4e183204bc6c1012e020c0628b6504a9025e359865b0ca61ac43068cd5078a45dc1fe929d0f021d3c21d838b0b362fc43ab407f8d7e1acc35a80a907d217dc078933700fe07e42b0824528ee18b469d8417078a45dc3b98781249e1d14a67870b0eae10ac0238def098501fe07880a902fe355c360865f0cb6194c32e85f717f20d5c1aa8f43299e096435a93370e6a019c04b86b307d207a4055840500fe1d343a7841b0c461d5c8ff88390e921d54193872d036a4bf2078c6c1098e1b042fb8255015602a4093865b269a197c32985f702de060407881a7241600ac5ea40f1815217dc32d934d024e02ac0b781810d661afc2b0840d22ee0f14078817d249e072432f865317aa482a0e4d4cf0e6e192c3a787810e6a0aec20e8bba82fb1f0c015875681e305f401580f083031afc2b0840d030234d40be91b2834f3d3c39941818d660994389417d8d661afc2b0840d22ee196c32986b10bfa16940c080f1248a172c8e98fcd18f612ac559416fa3ba1dcc03f94cf0e6e1ccc3a68d9303521d5c69a85db084e077c39a41278bee1afc2b09497015205fc6ab86b307d2035406180d7034e049c019946d253a071c682840d0ee6364c3a287370e621d543a68757002a019496692fc824f17dc35f8561292e07e432d934d01521b047d6812702fa05bc17d831a82fb069c06b80c301aa196c32e91dd0ee60cf403f874d0e6e0dac7a681c71a0a364c2898e33047e319c39a416f8ac20c8406b80c301aa1afca4b817f0d6a10341e289b702de05f468281c9299e1cdc32587550e9e2cd439941c981865154905417d82fe15840b780c30b4e1acc35386b107d2152c0e4817d248a482c015837f181e227c739829d24064c14799818082fb1e04924875482df1acc358850c824f1b041a740a98cea0b8c059895701522c1c7368bed23d2035412191f8815347e405486bb116e0b8c4ab80f7012a02cc33a875d1f5a0d541ee93d124b60b349cb8de481531aec45b82e312ae03dc04a86750cae19549a680a91126231c34a835706aa22e42e840a9a3f222dc171895701ee02540598fad06aa0f749e880a9272e46e2054c8b705c6255c07b80951f5a164434a80b307ba07e48fc8655269a196432b80a90cea08dc0b78fbf015e1c1c48285d081531d7417188b712ae03dc95082e3016613cc2fb80a90562049c381817c815302cc3ae8465116e0b8c4ab80f71f5a) (ReplayFast.packedGroup 6 0x1dac3b6871f0526411c1c894e085272c342028db51b72091412690691a9251d208dc0051e3e40a40c89005035202340c180030a3204dc83b811b20e601a420e8c888237000408d8f171d51046e0028f1f2052064480281a90006146409b818303a61dac38f819709e200046dc807302365384823840b2712249c1d38d0084830fa420085dd0899046e1d09076800b000c27881830a32026c002907102363aa4814824120ee0a4c1bf91ab071a1b14195837529450a4e09b94c909021c8483c876d0df1090608d8ea9000a41c40c18137299a41cc1c8884c8237046c001800520e200042958143069d07b605e8fb482870ea465f411b800a41c41d982411f6a046c839832b0e05046e00290710482047a002c001000a3ed408d8143033340140018519026e0e6ca6487210eda3964814411b800a3ed40c180012052046c839838303320fa41f983ef20ee41d405e8ea91df241e426d94108333011c09b800119f6050e05e8ea8823740a404a80051f6a03d402381830006146409b80011b6a36e40a183e901421cac3b681d3035e06b483c906f087a331414a829b177a046c588833724be1f720a1d029012a011c0c180030a3204dc000814301421c9439587ab0eda074c05d81af035a41e4837843d249607b441c907523de50f20a1c3f307de41dc0a19074800b011c0c180030a3204dc245848720e641e40029029200e1da439380a107d20fbc9259074800b011c0c180030a3204dc0cc83e9014200143954199a00a000c0238183026e066446e80a0833304a403084f107e60fbc83b9075066644e4a59811d247e2d020a1c43103060004925907920523be434a8460800b1db48039028800704dc000829306fe000c0029071028606640c1858907d20ffc78f804719f612ac75445898006197c0a144c7960230020ccc143000600040cc83ff1d2106660cc8ea900020a4c00184ab875a0d3e839823f817a047a0cccf1f05260dfc09b8003028610bc000846307d2447a0a1c001028602f40cc892683d303d473941998002050c05e8ea9000a41c483a832500060a4c1bf8137075641cc21181991e3e53241f7871b090a1eac83c83d1086607146924199a0ea0a4c00183ab20e6108c00290710002050c05e8ea90082018c048837f03320644814900511ee06a4913419980aa4a3c0a1c00305263ed40a183ab091641ca0a1cfb500060a4c243848b20f241cc21983ad0286056c70485b50f760df20a1cea920ea00148388003026e060c4998f1f033206440ad85b51086213c351400580060a4c1d29073000a047e2458fb4800b000c000800507fa196a002c0010526000c1d2907307663aa41bf813720ea00140de811f0322121478f9079299210cc38d850f0f5612fc9779286823f06f469f848520f22a6c69140058526000c1d8902901ea0174802800528c2047c78f81871dca266a002c0010526000c1d8907b000e0e94839848520f210cc0e280db0a1e145418684ed10b61392001d0770d4e000c8389077052600141da83dc800b41dc814814320f2000c838805d05260dfc09b8ea9000a07a478f834f299212040ad8723038a1ea411f90750836131a0f4c1370002024ca048e9107d2100483a8091083611343ea87d30e3e4b8c47b94e10012411c1e9824523de20e40f4906e800b3aa483b9029028641e4001907105260dfc09b818309023c7c0c890050352327c3b6872129c2411c0028fb502b6122c841907321160cac66e4481826e00eca64871d0e421c9c3b680a11bee39641f484aa800b060c754814320f2000c838907705260dfc09b80011b6a36e40c88197081640140d48c9f0ed61da438f920911ee00140b484bf22be45b41e08561233e07fc7328b688287000c83882930002121c7da80bd090a050c839434f826e28d41a78966800741dc09b8001000641e428d841f2052121c7da80bd1d5252bc77c872303061ea418b91b4800740a419f9077052604dc0008db51b7214840018fb5038a02f475483bb078652bc8b6843d0e361c8425f85150f561db46ac8a75090241d44369005066652cc26b8e590b123c7c02a88a2800741dc14980031d52122c83983af07b9000e0d5907705260dfc0208002890310f46d481c1201641d218bc00107d20fcc7488f1e8527516c2409071000229d418b84a50e2a41dc149850d097e04dc75494af0e361eac8fd9075087250cc28a4317862e41e2385c2931d510c5e53a9029090241c409b8001090a41cc3ba9075064a10943858ea900820e6c03c83170e3612fc3d5938b07a241dc1f48c968e1712940a58489890e3ed2240c70b20e60daca2d8a75094a1c2c839833f021213d438a90770712122c24484831f6a071481485150a4210e42208bc711fe2f9483a907d09020c9c3ec910b0c0a466c0d682288e2b29d469181c517cd1c4e5f8861320f91c2e02e800101062ee4000875f11a6249a381c487197641e2207c48b0e06052c7da43e3881e0f8c5414703890a122c83c92bf1f691a9e29090288d2b0eb4754465f8002196e21784628483052c1204137826e40a232bd4cd20e5192e30f907c8c1b44f45364137826a00040a48ea90c1a3ed409b8a591ed118b61f990268c1b18340a28f688c1b052475480010179131e1f6844c867b121c83c429d87e631146574201809e04920a1c3a7124d000e29081491c3a)))) (q (q (ReplayFast.packedGroup 6 0x10dc0f6c48520e502867548001085e028423180031ed200f409b83e907fe0ff478f9071073633ec0c5902881433aa400080a1056e249a050c51900063da401e813720e20e6c23f80790e421f9c24284bd20e60ccc91f85c120f5004e050892701423aa40f68013026e21343af838c814307b4009907700021e9c1ee4013a0ee000c7b48043013e1ca4928820120f607b45dc8053014203a48028095002604dc000808306fe0ea481490730a4234dc20e836f035a06bc7cf906f107241e2100cbb903da000469840a1a0ee04dc100824d0142213475440a183da000478b9077040207b419680a107d2014c1b083b520f6187c1aa40a1a0ee41cc20e8201049a000c7b48043026e0284394872f0e861ea411f8114849b0e244a19072840307b483b80031ed2010c09b800120ea0fb405087290e8604541008ea9049a0dfc469424d80063da4021907720ea0fb4050872f0f52106c11fc495089908061d08cfa83db41dc838839520ee41c409b80031ed232bc394874308fe3214009862c83334dcc75c91d682b7000c7b4818501d204dc0ad8c851d52066483841e980063da407481a90eb205a425f813703a61464217851d0a1e41e20cec13703a10666196805307660e720adc0031ed206a47fb9077033a3bd483c90711abe144483984bf07223d2a08fc1a900063da40748fb5023e3aa45678ef50eb241c40b484bf0a21047e7da848b023744b48394005800a0cac08d9165087a14aa08dc46520ed0206a578bb31cf100160018f6920e2012483b800108fe0e540028fb501ce40a429581ab087a3bdc0c581851e3e40140e08d4b0a661bf40404005a0e241dc1ca80031ed211fc024852b087a071400284f10a661b2437e819f0103145c25f84db24de41d2002c52b205241c483b839500063da423f800502ba020451983af20f61a942e08a4a810307140018f690002062c0c28f1f200a013405b8d4b125e0f8a002c0031ed204dca418963030a4012001c005010241c408d8fb501ea000c83b831725f23aa40f681e88007000c08d8fb501ea0204838800525f23aa41cd823e8007047c8398431000645940028a1880071c743d7811f20e602048388005000600041bf83ad08aa0eac7548e9120f61a940208f1f02b60c84199837120ea0fbc8ba834c82b7047c83983ab20f6001c1d6811b1f6a03d46da8db902b6199432c88d512bd056e08f9073075a3aa40008005000611547488f1f075641ec00380630e421db438d843102363ed428c81372052396480293731a7e066483c815b06ee137483a419999ba1a3c5d3415b82363ed400180f5037a53b40029373023e41cc1d583ad08aa27c426f411b823e41cc6da8db902b600cc07c80fb0332046c83b892708620eac50a411b83323aa40ad811f20e602048388db51b72046c210859520f906660ad811f20e636d46dc819920ee08041d7907b0b2a192a100c11f20e6000c295843d19cd06660ad8033023e1e94839415b810241c4000815b06fe0e6c385415b825200140cc900502b60804754415ba052020483880050006146409b8073032e056c390876d1cb20f3c78f423f800a04dca6481e99ce63c7a0ccc1990252047c83980050006000429581e902b604820f4c04f292106660948065023e41cc0409071000a00040e08e3d1dde41d425f8091024240a40ad81ab009e020c1d69077083635f20cbc04111ed047e002811f1e3e122c0f48fb4823f047c11f8003032e41dc22a8081013613bc8388383000a04dc97c81991d5241d420a84230bea1764069856f0e2508fe04090710706001409b80011d223c7c11f907507de122c7da92f91d5224cca64871b090a1eac83c928720520714289423f800200147488f1f023e06660409071000a4be4754848520f224bc0cc4197810241c4000841d0236065a040c005010241cc02e812501ea047a0cbc23f1d51020602e80010656065c75483a90102052c3818fb4832f065ca669076832f065c78f832b03da0fb483a84370b2107b609b83a1223d065e002813700025024748946108020fa483b9075083607b475483a1032e1f543e9871f25c6538403c9047001209141e989270b1e3ad20f6c05d00020ea40414197800a518483b80011d22000c28c83a1048105ae1d483a705ea41ea08dc0050006146409b8317295e2ecc8da40058006001478f816b026e046c838819720ee40a40c89005035214640c181d30ed61c7ca578ea90ee21ea41ca81ed049a103c839424d849a44e422683eb20e907b609b811b20e2065c83b80051e3e40a40c890050352000c28c818303a61dac38f94af1d521da49048001097e53640f6424d88364eb483a416b826e046c838819720ee001478f9029032240140d480030a32060c0e9876b0e3e52bc75487710f521da490484f107d214cc2959363072a33ac37e844d20e6108483e8cdb268641bc83482bb02d612fc8bb4197823641c40028f1f2052064480281a90006060c28c8137032e3aa402081d30ed61c7c1cd8078832f001478f819700aa000c000824d08620eb4040814b1f6a11846da8db90812149c19e424d800a3c7c0cb80031b6a36e4839824d0812149c1b5424d800a3c7c00180011b6a36e42429079049a10cc23083b72119046e0028f1f2052064480281a90306000c08d94cd05260a568df8ea8852741cc28c813703a6) (q (ReplayFast.packedGroup 6 0x344a01ec0e9030a13147d98e9512710066242800a802b00548df8ea900c6001483a800b084a06bc04881370a3a322200ac0031ed2060c0c594611e3d002e002907520f2002c211841b20e641dc00a8d5f20e1005683c800520ea002c2119073084e41f400a80031ed20134754803d11ee1c843b6871d0f5e1c6c38780bb000211fc192834b07d20fbc1e483c71e3e3d2c80281c1003241a40ce818303ba4eec823404da0f2001483a800b084641cc20d9077084e41f400a80031ed20eb465f907108fe333470f87bb20f617045e7404380063da423f800520ea04dc7da815701ce49c40898f1e802b0dfc65f907107320052005d079001601340219076809b029483e800b059a3aa402691bf20e10136052907d00160dfc1c1839920e6005670f907a8017005483781ad000a41d404880031ed2047c0269079000a41d40018f6900ca002c0348fb520e602dc83b814320e211fc1f58114816f01a483980031ed2357c1d6907108fe23e2026c01520de06b400290750122000c7b481370002495c3e087b10ece045c78f804d0236060c05b83e903ae1464290808320ee1e8c1d99073125641c208dc1ad000a41d404887c10ece067208bc1ad00063da409b818b03a10306031811a814b030478f801300063da40529071002a41bc0d69079000a41d40488d5f20e601a490c87271ab90306052907120f200046da8db901820dfc021907708662c34a308405022d030600a906f035a001483a809100063da4060811f9d52018c01e811ba44e23da060c0a520e200548379079000236d46dc814320e601a4060907708662c34a3084050766045e1718cd30a4e117a060c1ad000a41d404881370002148438c8c890f52060c1208d76814b005483781ad000a41d404880031ed204dc23f80a11d520294032800b00d23ed483981131e3e030408a83eb20ee0eb447c4115800a41d419280031ed2012409b834b0f5a1ecc3d5815307a2045425f8183030a4dcc802411387de3322052c00520ea024400a906f035a028475480031ed202940608f1f07de542490c40c186fe4912052c01520de001483a8091035a0284754832500063da423f8049026e495c6c387b10ece0d2c1f483ef1e3e351c0c181d08143018c1cd9227032d005683c800520ea000c7b48001038e0284219888b20d20294838804908fe0c9400a8ea900c60e6c0cb871b0e3a1c7c3d587af06960fbc78f8093107241f48a48851035206ac25f90051f6a2ef48eb401580063da4052907108fe41e40029075026e000400a907d19b620e478f809507de33240749004802b029483c81c700020284219888b000a41d483485db20e2000406083b70ee6411c0ee878901de338400a40c18c4241ea052c0a1052a028405283910cad02960018f69007a41e405088f70e3a1c9c0528f1f03165372052c71d23c21c6c387871f00063da401e8063038e0004219888b20d20b940029075026e024ca308839030641f48f7946f229208cc0ee80110352044a050c0131e3e41dc83c8001012620e41c5404386fe0e541c49071197e41ca009c0031ed2062c009400f97461432002c0431e3e02840268117000a41c420083a91b7d00160028183022e0ccc21b800f200a030483c81b500063da407480431e3e04dc642873f014a05a425f83df07fe41dc77b9028800b045c0218f1f014201340609079001e40140018f69026e000405b83ff080241dc83883950a3611fc08d84bd0d22001408f899a8237000c7b480e9026e1f948f0811f1909045e06083a28143030405090788183000c7b4800f200a03a40218f1f0236100483880c11d52047c3a040c18236010c78f840120e20ffc83b83e900063da4060907312561ec43ea8ceb2051030608d80431e3e030405980031ed21004838847f00920ffc83b839507d2003c80280e9026e045c823815b190a28cc3a383af0f6a41ec2a6835082b7000c7b4811f830a40a208bc11b00863c7c1ff90770002293c1ee40c18006010c78f811b080241c40008f69001e401407483e907fe41dc08b80c10169045e0018f6908fe01241ca8137009a015c7549047295e1c743d791e106a207dc08b411b823600849e5411ba8d241c40218f1f000202dc060c1832052000c7b4800f200a03a409b8c850e8606a477b907703d2071408f400f80863c7c00790792052136c21c926520e2046c83b80c107d24c4c1ca80031ed211fc024832106660d2c83987b10faa33aa060c00f20f2136ca0c400f823641dc0218f1f078a0304814815b001e41c4200820107c1003e28d8137035e074c3b587430ece000c7b48fb30016003c68440c180863c7c1e2811b20ee08fc026851b083e02640018f690002060c6a383e9080241c4024847f072a11343ea87b1090a121c1a590731f6a0c8421b8d3f0182228c5d3411b80863c7c08d907907fe10bc1f0815b866607b208dc4db1851010e0018f690002026c02190290316046c009907902b6401426d81c10a222304838847f03323ed450585191b51066626d892f0332475c16e8d510c31056e814811b20f2000c7b4818b002603a40d4811f038a07a43a18fb302b641c43b4851124121dea0f4c76b03d1046e1e2823f00063da40c58013090a046a11fd0750143000c7b48ea9007a04dc05090770742146c20f80790e461ea422683e9090a4eb48394201a0ea) (ReplayFast.packedGroup 6 0x3c1f485f108920d5c30385190d0213f40da86d900c6143471d84bf0452073c0e583270a2a07040e28d6904c2350a193c439087a38d4710809100d20c9c31542298db21464031800f07d238ec2248d8480c7003c1f485f108920d5c303860509fa38fc6c4851908ba0dfc0e781cb00c610c42178e271c720c9c048822880c711741bf846301c2037c6608cf100c6532438f92e486af13f434086d90a324f6c52e846710ba1fec29183571c9e38fc21a846301c2089c6604357830638ec5f08e47088214540e08d69030a061c68b8e9119dd06d636c860114ba06d471d876f1c8d06d67278e8f1c7d003e354800f0cda17bc27e868114ba180443d8990801f003c42f84fd0d0217a43008b0314b9003e20786d90bea10841ab889f084e172c30984910cc206d421b84a1092a003c60789d0801f181427584fd0db214642f493e9001e2b4a21bc4eb0b96124429a86610db2227c30983570bea13f434086a90a3210dc9ed8857089a17a490387fd001f0f1472793f9001d113624a8c38886f1b6444f842d892a3f320dac421084e103c44f84fd0d0210b40da81611c0618046178bac836b314460f85e90c0206d2216c6d90a3214342078421113e184c27e86a90c0a44847278857221646dc3f585e9108a12546104427881e108444f86d9092a184c24f84a1113e27bc3028c3f1722274c2f482ab1bfa2b4a210c49d093e13f434086d90842215c370943116f62fcc90e8bf08843103c24f91a70fd6211421394a50841109e3f58845081e127c56f8af315de14f4532442196e62f145e7853d152d103e207842d23461084213842d1706172477284a113491086354849d15d621ec18b440f885a060c210840f093a2dc2207d21d081d108621684950a961082216c49f092a2ffa213c49f092a2ffc57c8495084312845fd8c0f1381103e207849d177e448442b91a715d652945db440f893a28c2205cab318bd1026343889888031aa443d43ff87c2468c4cb43e38e02172c34e8fab227d0f8625389a087bf1aac79a43dd83ee056a1ecc9bb07b2468c4d143d9937a170415f85e911b10f4e40081f70aa5077625b81dc879f0c346c043c989e2379a1e3c19714850d46327835087473cf4a8343a180ce39d21a7c655069d0e763828dca871b33b4533438b823a24021bbc0f926110dd62a3861086db17a41ec436b8da63a2a1b0c63d09710d563568e4a86a3197446f434f8c9a19ea1a6c3b520c10d2e2f886ec867b17b49764337850a26fa19ac11108da05843b089130f350cce2fc85f5014901fe35d807e864319c441483f1231e0cfca3d8280862f2ddc50491a317d500a629d8028856f0adc8d18ae485eb0ab45eb42cd8bda455215bcb0116310a6e37d868515b106063e48180852f0d4c8f342959cfa45141f589208527126c0894277860e09c413b8531282d09362f78c04845b0f2c2f6816123221e6c8e481ad0f221e2c3c988130fd21e5c3b19117099a36940c7864108ea11dc116809d0bbe10b438642418cea4aea119c2f1039107b61208b4f16be2b6c0f68113021e2674607823316b509065a78b5f03da044c1208b5b181e126c4ce424195b608fe8ad863b10f508ce5a78b5f15b607b477285c9016e2d720f6c113092e2d0a0eec4b1022505be6638e2d070e38620adc1dd02b505ae9f9830704e235cc080816e82d31bfc94a415b82b605a40f6898682b705ac12082330b96056c11f91408483468c0b489870be22654354933d132505a6119898902b639440b4423f9f561a92100c5c50d0e4502078c5c501e107760ee89930402260a119c1dd13250806156931704021bec17e8b2b17a250b2100c20116462612100c37f02d507f6277928083db26342dd8983234626342f983e9132604c40fa89910a7219f488d41e985b6248a0eec499131100b6016801b239a07f20ebc11107e102ae055836d12b1074e80f89f283a3405481f9036839309c449e41b58cde29720ced05704423b1a066c0cb019a18720ccd0011b29065e4b8897e831708dc057417d8c0213cc2fc81c882ef1aa4340846b0c8d05b633a8d4e82d726240b4c4971309056e4c5898882a713cc17180b302fa0a5a0a1c5af15e104de2779388823f29c47f7411b84363b1a08bc83d1d8d04567768ee8822702ec5c440fd860e046205dd1a318561aac61685c111b217a461540b78bde07dca8b863f1eb902d61d391c2814b298c5468081152617bc2c040818b822a4a026c5bb14a5010e80b87f6807b2ba443d8baa80330bf418d40158dfe4c62009d04102d9002e84891010aee43c2002d0930aea43ca001c04f02a2048a000d029002a004c78f803d0002018c75f40018016005483b851f000a41d421281af0122000c7b48137243232249358183030a401400c804320e2002c1958489000200540098f1f008641c402c80b5012603f49b98d3f006e05dc15a82cb03b61e348344019803241ca021c03d002a004c78f800b20ee147c0029075026e020475f403d8016005483b851f000a41d421280031ed20dfc01e907100920c941f5844d0faa1ec4494403d803205ac8394015800a41d400a9071001610940d7809100063da40508ea9007a4014052804d00850296002907501220054838800b084a06bc0508ea9075a07b2026c1bd09ea00146da8db9090a41cc2188ca306f60cd44a693af1ad6))) (q (ReplayFast.packedGroup 6 0x1226a1c88b505b235d2241c43320890b5e17e868d0e0a0b641388451121a0e7416b447798ea047462e42d3a3e205ec00e82d287c3296c3008a5e8697290c111914483a727940b0c9810116074c4ed8161138e05dc4b7847713e626c40ad887913a6511c1a589ed0bee08b41f08483231e1f6c13e948b04d20cfc17893c1119615aca82910926e633da1a5c9d302ee05844e3896f13e6056c0fb867883a704744fb84e90d6605844e3815b13e617b44d887050ce2277c401898105be21bc9b389ec82ef26c4382817703a614144c041d382ee05844e3847713e626c44ed89d303a60d2c4f7950513010d2e23686b71ff5074e4ed89d308da05840e989b109e20b844e3870513e621f41a5920509ea30f47fd88e913de23bc4fb434b867e0f648bf834b06ba4fc43e543fb89e21c14a6b888111f505de1fd810913da26c42788161138e27cc4e983470912026ca6b815f02ee276ca45919528e505de4d884f10912026ca6b89ed02c2271c4e9834707f604244f9853902b619c408e817513ee0ffc135817689130fec0b0938d248e27b44e389d3068e042423b815b0912377c69381f71e3912264e389f30bda276c0e986db29150fee4f989ed0a7226c427882e102c2271ca46819f0136057c24989d3068e0fec4ed81d309110fee1ff811d13ee05844e389d302b626c427889f30bda1c14235868110ea3bfc3e5844507f5124e4d882e109e2067c0af948d013605844e389f3253e276c0e989d3091317b41a386e928e5058623b81610eba26020b0c4ef08ee26c4382815b288e05841f086b505b23acc4f689812502048424941619302511c27784771362056c16f85f902420584359904302da127a0b0c9b112de11dc0ad89db02c212240b69169093f27b4249c1f71a0512260bf8cfc88ef26c42498489021211dca2384818166523223bc1f502b6127c404879508ee1224a23849f0ffe1fa44e384890212124c4f984f11dc24a7c0af8480891327cc24489ed0bd607d43558f0502b5127e24489ed13e607d44e392d113a5124e0ff84898912124c8c789f30bd219d44d8815b0ce2260416f85f713be27dc3e2944689272604244867503ea26c40ad85f710a60f8435a8d6d288d12260fa815b108226c44c082df0bee120c1ff848900fe3aca244c08b02b619d44d8870517d2276c4f985e90ce221e44e3822d13be25bc3e289f6890726c416f86750e0a17dc5f489db0fda27cc2f4815b0ce21ad475981d313a611b44ef8aad13ed12068a789da88ef214c1ff41538b5a4eda047c10902a5022e0b3808b11b6022c047849b10d5023e045808f2472238424a88da88eb1bec0bc4473a82e13549d944678cda3f42163c66d058d024606d823727e9023e04588f0811b0a0c8cb408ba346023c4468951123a22ec2f486ab011a022c3b2408f92a222ec239808f1282363440e879f26560bc4468408f9152119c382808d0122023c282832926622492239c95508cf119c8d18495123911c62c3942c88cf468c49a4465835206bc809445f9a32188c690444d85f228da21bc02b0001063e302818e884f2fbc5fb4421928a0942169c8b314720b4a207d2b904b10f5e01b889b20cd07be0f783070de509de13b86f2842f085c82e439fa2ae09ac5404357954207c21aac05f00a20eea194cfe3293a02a4a1443279a1a343c36b432583c23e5a18ac5b30b7627a2173cedb0436423a168c3af1e3109fe13f8cba858b0bcc16842b98ce61ac43428efc84ff10f466e85c9109109be09088ed1efd01661af836500b21d42136c1f70b5a1f5a130ce631e1508c60fb85f3068e09fa114c82d23860e7a0e5c8ed170209620dad3152541063e9b78a3e830f3aac1cd839120fd059e24c818f036a061c43b8166836b49a408e9452830f063c24c84a3030e2f342c98b8e831f29c40c3c5e90d56059a0bcc68d05b6505c18394152766070418a86f2827713bc22a867681e7402453440ef81da398409d886881db399c110821b1ec903062c28cbb263d02769758ec081130854750406392ea2a2c4fd4011868e5432007c4fd0d021b643548519001e0fa42f88449036a0d5c302860700c60d5450b9135236e211c8ce84950942127417387e10f2e1f3c6cb80890022057c15c818704c2072c318846908e20f1404e83d6802313f400785f10892146434083e9036a0d5c30386a900c6285c8ce84a105ce46dc3cb88470f9e365c36c8605093a1d8c04480ed226a1f8424a835503060ad4008863107f6063c1e280a10c2a0c9474c849304520f5c2348d3f013b03bc27389110e75004627e800f0be2112428c868107d206d41ab86070d52018c50b919d09420b9c8db8797108e1f3c6cb86d90c0a127404480ed226a1f844148183056a027476980c1002203cc0bc81cb090608a469f8e8d0f46406a114cfe10f463a120e5c49306521c420bcc6a909fa127430286810c8a09b4249861510c6207a079c47304de03ca076c183056a05e40c390231a7e3fac008d3571ab61e1c00880ed04620b120bcc3e907f63cdc0508d471db502261f48183056a38ec5f081cb0a2a10e421e8179030e0fec19f80a10c2a02246a38ece82f305e41148d3f20422b5c80c42299fce2b5c7ef41798916356c80c80e502f1072e1f481c1038a072c7cd80651ab6004407691268397060c0c2818704c23d147488f0080c7) (q (ReplayFast.packedGroup 6 0x19fc354856f171e184c2f4818100ee1de41d24077855e269c57094f70bee172c5b9832100ee04543ab874b024228847384181971e17a42b782e90c2616cc09c8b8b02ce2e445438ae129ee2e4c35481811c02172c5b9832124721d2c0908a211eed0dd616e938886e717a45c742e9837604e45c58c2715ee315a09cc1390377059c5c841538bfe2e3a09cc139172615bc1b9829b150d04e62a5856f0db2054c09c84a682a719fc302880f1c5504e630285a90bde04e43148153104504e620f81bb0cfe18142d485ef11ae04e41e682e907a21e441ba857b101a054e400815315c10dd610a837487a319fc30285a90a6e201440893648783124c59843a5956e044a1bac85315c10dce5708b3104d623f21b8c2e514c10776570851925ee309c4d38a2103ba2dcc2e5823f17150db629d8a4486d707e4685435ba7821c14991407f89de01fc0b6434ba86e3e62190d1d502250bd615f8bcf15e62f0c5fb81110be2376c1f891570642204c38b86430b4e0db45f942d78cea433a116c28d1d75022e045822c8143022c05042b181163222150c08b0c290a7604591808423022c6ad420f811648620d9c08b0f81056604592568273022c39c40178116005a080c4410dde1042040d0ad0ac24142038c53f0b8e01c42b286d30272040480194bb010104060d9853f0b8e01c4a5d85650d8a34ac09c85c1020200ac5498e0505324ac40ac41018b8e14fc03881390aca1b1469594bb0b821a3c942859d06e64bcc7028a9281031b14695808080e3171c3dd868f027217040d9891b0982001c2e380710a7e0d4c1ad88a31292158c1ba8c810cea0402038c3730272001c2e3868f0cea14fc2e087bb0366246c260835306b6228c4a48101112201c449d82a11f5a4bcc4818a92836704e42e080070b8e14fc33a868f0366421ca838c830ace0d4c35e86d3114622e410883a902022244107895b0542476441d810c8423022c09c8007210e541c35e83530cea14fc64188b911461b4c2e385670366170444f868f06ea22443a9810506d64ffc53988a5154e2b445039025157208b454041398b8e14fc33a868f1bf6059c1588375027206cc84395071906159c1a988ab1122228ca00836b204a3dd209cc5c70a7e0ac4a4390b9053a059c44f837f0ade00ac76282d7086a0844a1a87bb217e532c3df87230272024c48f8f290936532209cc5c7056242e41bf856f053a0b5c21a889f02ce0844a1a90bf29961ef48b1835b06a614fca43802b1d8a0dd46fd86750d1e224409c88b8842314fca5d856504221b4c3e4900315250b5e29f85c70562521c01583c085630ac42e383a9053a166449342b18b8e1eec0b3829d113e4eb485f82b1218a14fca5d90b107d62a9a158c5990b8e0eb4493429d82ce171c44f853f0d1e167496f8071275a0a741d287bb29761fd484d8ad0853b171c86283710a7e167444f93ad05620ea414e42b18b8e42fc44f853f2976159485887f50d8a0fac84d8d2b18290a7629f85c71bf619d43dd83c306b6254c45c889102030404a0081599cd605640e941399bf60394080810528023f2480a8f75036204e494142118d1e521c108859a84874d4c10942318a12025a0ecc34703ee17cc11886430c8a15549be89e083a317c43388449069507362fb807f1ced070607091bf08c2182c79741b39a561b14a5b40a38db2028a0bcc1bf03824e6a08acef10daa0452093d129276a090a051d1a31512011c051812705ea2b8a093c54b00ca127c8d184b11351028e05180470d0a019457f8ae30952375415b40a380ca152c023849f068a028c91c847511422cca051c04705622f5a043c14d034901960b38087008e0194093808316ae0b5c37f817881070194041944118aa17a49eb86b90f2a028c135944118aa17a48ab8c23021e167c0e9401183ee0042093c04700ca2e72051ca4d294a308a043ca89008e020c0328a99008e021c33a80a3157229ec5a3812716aa00bc4be41278cfa45e441b91a710a607d405c84ab270a4c02051c2d703e2238a043cab9156a17bc53585b6810701945718083121e056a041caff09662c4a032d1a300ca020c61389a88107126c2514065978a1bdc91c849517a5011e023808318b21a240328bdb181e172c4ee9141184a12b4624408389323092023c047189d019624b8c24808f2c5443d863b0c7e07dc0934009a48a020c06180c701c2431404381cd026a06cc0a5808b206e3f240d580650a423ca4023818303a23bbc3ba84bf217e106c1f6921925c61c9c1e880090145011e0d58d37008e324485841b38106021c81b80e1248a3dd40d98f291eea3574395876d218a14847fb81af219232fc3ba90b1072a385a0e6cf19010f020c81b80e1218a491479490b900d2107404391cb244a526401c8f7521623e744ea81b307b2073414e4087810603848629245026a021c0a5848b1f91021e81b85211e523dd40d98d5d0e561db40ec4083897a4324041804f0072021c92281351eea3ca481b81b3035e147469b44bd8106008425e8cbb217112f630588d30106013c7ba90b120aa11fc1c18aed03ee2a5c94483168973103ca9e44ab9e2a02e2253cb8b17263b8c5c6449395c2124c5c544a395fe129c089849f181e128a253c6892282172c24f8afe894712844e4449f983a07dc2dd85ef093e2b14611449fa3462e1a249c6af10f5) (ReplayFast.packedGroup 6 0x32dc7d2404b8ade012a0d2c041193a009c0228289195105be02086750ce6174c0d2404582de15bc0208313008a0dfc1ba8c9d1b5636741d8803f1b320c8c1c9871b0f6e0dbc2158dad0b0e0fa610d8d8e8727086c03c8d8f028236541468d2886eb01141bf831302de15bc1108cc7195a32d41d8806919620c8c10a8ca10b0e332c215836f24a20e4c0ac404586260104069837501a619d41108cad196a01a41c18cb106be0ff420283e91972322c211804509860e4e0d68c9886eb32741c88d9c862701040d286750ce60eac2e942fb9f8230fa0d2c129198d05be0258cc7008204a61108daa809719d433985cc807f00fc658804b19390106189804080db283c7414041834a05bc172806d05f604a402086730cea192432885c10552403420e847f19610696036810902521b3433a86cf0ce60c9444485c1201a04440d2804c82df01b417d804102de10741458cac82df01b4084815505f501b609486750ce631b417d804102de04a41ba839307e2053432686490b4e16740038427192601b40808487198501b6324806c82031b343618265038e2d140804427844e04a21f8c427191d0e4e33a859929de188469043758b4e0efa18bc675062d0bee09482fb06ea0e4c647814519310e4e33a81b486eb19d40da82fb0292051c67f42fb8ce60dd2094c16f0d9a19d436786c30d9604a41d58cc705f6077ca7783858436373a17dc2fb02de04a402083932a050bee0b781290756331c0a3950308fe07d433a8673139a074ca85815a825305bc1f88129077d0bbe5b481fe825305bc02086750c9a192432886cf0d8619cc89e93150b9a0e1409482b31c52339418d85a512060be417d810115ea0bba094c12902aa19d498a81ff227a1b3432686490ca21b3c36186cb29de35bc98485a5081e078c8fc843501be118c296841f90720aa21c2c6750082107ca778385043634b220fc041083e33e414684278436341a20fc67300821b3c361841f056654443398d3908fe051c0b389d2883f01040aa841d851a0e4c10d8dbc872711fc1c943f1808219d465a8cb1262a122c6498385191e11fc2428cc3257a0e4e1558114870b19d40a681b482df034ca8a816f0cea10c45339164808301046f5831380be19d436786cb03fe299c6aa8367080a103a020c6750ce632a41138df90ba617341d5856f1bda010410d800080831b3436786c30d9642541f88dff064e10ac0a385d8807f010401f8d9882df05bc1c2831319690e161c283931961106e1c180d287e3016c74d43eb98c60bb21efc49b18690f660b3944686eb17040e943698b4231b2026c6750ce601321a4c16703a5066633a867303fe066218bc67318d90afe2ff8bdc846731bc6354201a002340a069c2332346080406983d8840308cc91c82be81a7034c100849b057e0fc41198a3306922cfa069c23301a61a1c15f87010d3a034c20d82330b4e171418b94e316f5080620d80d3057e08cc1b482010502042c91c83d88403463c100841b0ce2109c4ef436987e208cc0fa81f7296e0c5a1a4c4f106e9034e0698bcb057e08cc91c849b07b1080611982bf1cf608cc15680d316f2080411982bf24720f6424d8ba0840308cc10082bf857e0da418b834910f60ada1a4c36906921254576434986920c5a1b4c3690466171477284a486d3034c5ef8495179507a61128fe481a708cc8d18b7b07d6034c2f48adf0ce20f7c42b82bf236e202c0f4880d0b66182410a8a43165d034e069823323462dfa069c369150a0da456f823301a61bec34286b10db215bc14d8b2f083a2dd408e874b00ca287c19a8b72883b0da4119856f05362cbc20e83d915be09ac20f8b71182e287c08588e7084f17a45bd441f86d22cbc56f82bf03a217fc5bd441d984e08ca065c0cb12150dd635a837487e30fc420dc36915bd0fc636986c50d7a1b441a4831710de0fae1b48a84852b14e414a43a58b76538a1b4d1a30467059c11942f58c020b0a119c23316f90b0e40b885927923c3213bc6fd060e4ecc604868d04ed08ce54e8bcf04660c5c1618af314760b1e088823e84670b0c1198be3058e2d240dd83eb0d6a28ec57982bf02da01fc27482f506d214d429f8813084e2fcc5ec85de858f08cc5f18af3058628ec33882bf179e52943ca918f058e36bc18b807f178508ce5f98af3058628ec33882bf0bd21ae43ca8233169252945e7423385860b7c35a83f117ee034c37f824105ee19d413893c1262e1a348a68473074a4ccc2b4823287e32bcc33883df07db215ca1842c3a8b62bcc99c8b490e0a2fcc1f68bf7153a0fc4282807f17b2255417282c287e309ac18b81931d2d0fb627880d304822a721f5c5e917e50f460b38c3500ee059c8d18c34878316ec2f7899107820f360fb946720910f064c8866d0f221e5440286b90c7607dc2a843a585b61144485437385ba1f12190caa51f51002e1388632800b001400542e99c8a20d202cd3e500b108961988fdc83770bdc1ce40bb893602ea0c0c541273a17dc7d6803709a615b2002c0050ae615c48424153896a12a4611413982ce27ba08ac1bb00ef01dc5c681150b923b944d38c4b0942044a08ac115055e315a08ac115184e089403b8b8d022a1bec69583c0822b0dcc5c986a915c22dcc2e1811500ee3fa45c64115a0922e2a03bc1530b6604e45c5816717222a1ca7b82e91726))))) (q (q (q (ReplayFast.packedGroup 6 0x1340078046809b0b7c041890d096e074a020c01f15720b7c35a827105e24f049b98041008e1bfc8a693170d1a24346c093330015010655c82f118aa2c4c52685e904e21df4115860100824282025ca4d16260b1c61140418222308a013c17d045d007e01381b90082007c36686750c9a19243618673009a14cc02583af0b9a16944b5802b1d3d012e36686c3009a14cc33a86730096014e2dd83ea809b009c0dc8041003e19d433983b7075a4f846368e2d09163532013c1b9003e1b343618027076e01340a785330251013600f864d008206e401383af0c9219cc33a86cb076e17342d2802b00a61b3436788ed082e09640528a3d051a0662013c1b90082007c36686750d9e1b0c33986cb004e09bc02680e1075a2e040e593e1014a31b46fc81df1b560a2c4bc895512d5013602086750ce6013436686cf003e009c13788ed00821b2c32686490b3a520c01581a308be09644bc4027808206e400f86750c9a1924339814f1bf2051c636922f004d014e0dc8041003e19d433983b507520ecc9f0804d98da0a82025c2a10083014c00f86cb0d9e012c33a81ff00a2355420783e701ba06e402083af16a62d2a020c04101ba007c02986cb0d9e012c33a81ff00a2355420783e71a9a121c7264041803e012c33a81b90c92037436186cd0a5a00ac0b3864d0ce6169c02683ad0b4201044f7404d8b4e007c02986cb0d9e012c33a81ff00a235540f1902b02a200ac0dc81670c9a19243398c6d201a22242d0843f0752067c10088b7009a044410e8d06833f037436586750096007c0ff86cf00a2355420786cd081a067c6a340dd803e014c36586cf009619d40ff80511aaa103c1f380dd227a00ac3248651083d067e025801f00a2014c6aa81e30d961b3c33a81ff20560544366819f081e037498a913d0ca2193c26f825301b609942a24253803e014c36586cf009619d40ff80511aaa078c81581510d9a192436182eb0dea335a100c01f009600ac324864d275a1682025c2010372059c00f86750ce6094c02583af075236ac70c847f2a3a2c22025c2010212059c02986730096511c2da801f0ce623b4a4682b2809708040b391e5021206e4029801f0d9a19d436786c30ce61b2c0a7807d1d3e40044b5825904a214cc22a852d04be012c6a3425384aa169c10081b902ce014c00f864d0c920af41d983170b420a3474f82531c22122c69c42bd84aa169c0dc80530772007c36686c30ce6530477f896b029e3a7a12ac2010372059c00f83ad0752095412986271b4509563138e1484a719d4339847f0a9a30d2100c1b902ce014c00f8253076e08040a8802712d6340a100c01f0d9a19d436786730d9623b413782590401094e00f86cd0d9e094c13786cb0d9e095412c81670cea19cc100425584a623b400f425380a6007c36686cf0d861b2c0a88d030446077a0dcc01f0d9e1b2c1298f430371094ea89801e8373059c0698673092e2aba0b7c11326820ada080c1510241014e0808053028f04a46fc801f12d6087421b8d94825319cc2da801f076a37ac1d78ded076e37cc36686cf0d861b2c6bc8521022611fc193814b091634ca029c101003e04a46fc814700a6387c6f640539be6034c02983811bd5014e00f86cd0cea1b2c029835f06ca0cb49228412828f03848fe412981a604a41c78dec8253034c09483991bd504a600f867515cd0406013801f0cea1934324867302020edc1d68df906d2007c08083b71bf200ac1118d94820319d433981b8807f10fc64d40278d9a1b0c299401f857a04a4080803f0cea1b3c33986cb004e07fc12a801f197a3284652821d198e174c1bf856f261a1ddc3df8623199616140b7401f8d961b3c33a81ff16d2007c12a8a67262a19cc113821b1b92373c2e98253026a06d40a38d0684a70dfc6e7856f05de36f4a57871b0f6e094c6e085850c46374a177c6750ebe32547408dc11b8a02cc92c81250f7e341c391944a857b0af40f18d5500b6017c95b8101007e0bbc10d8dc919be36f468383f3072e051c88f42ef807e0af495b81e31aaa017c01c8129020219cc65e8ca1191632c410e86231a5e0fcc6638ccb1f02161465a42bd8202009a0b7ccb52996094c74e4027804e0fa464e40278442009a094c1010cea19cc2e68c6d070a331a080c6750ce604042e68c6d2212331c09486750d9e1b2c0f082ee820305bc080803f0b1a1664150ce430c46394a0b7c101007e05bc6638cbd0b0e188c665416f820200fc0b78e231c5a161c3118e3082df040401f82a10b0e2c7406983bd02de04a2150c56f007e19d432686490ce6166c2e9837f057a0a843118e1b04a61ee43938d2f044233d41928dac8543392470a82a11be60a241468e07036e351215ec16f057a08846d142bd8c4608846d641a582ce4002080c227020105be02f8e9a820300fc3138cbc80db11fc9bf404b8866120c4a38462808316a41f5403f8082089c01f4041807e01041118c9c807f05bc020864d0c92194436186730c9e00fc21784350866114c46186f102ce2fd44b58da6808b059c561403f808205bc02281a500960c4c09483b1007e0dfc036871b04420e4a036c3b10f6e08841bf8d9d1b320c8ca65848506de367c6d3842b013204046d6404b834a05bc020804b075604a2025c16f00960efc0208dab0ade0114366896b08aa0af4a32806d190e) (ReplayFast.packedGroup 6 0x1bbc01f85250a1613d497b80c3024e169c08e80410d0a1ac4380913d14ce4c5459480e301a6173c3078459191a04640bd847d01ff4c541a1815501fd04661719241037236ec12388b281c7030c98a8a67023a1a1435880e322960d0a071c03f018644f40678aa908aa1c04204850b262a2ca42928127023a0104342815514d203f408c815b079e0a6c13483ff066a0e4a067c03f086a1a14380930b0a5a1b4436a8f49019e116c5e440cf8e0214b497b86852616030c0678a67262a53ac35885cf0592082410040cf8e0214b497b8a750d0a4c2ca7584f1023a033c36880c3024e1ac457b855b0ac2034c16b8261055e0a2c071403f8462030c97b823d14ce092c01f931e84971c0413f423d8e0203c457b88828463049c0f780c300be4bdc2b08203023a1a14358834683df3b241dd80d2824f030c08e86850d6201441a3820315ee48e477640fd85c63cfa071ca69120d030e34280fd049e0e140618fa5023a142c11840c381fa0e143808ed12472038c22d92f701fa093c1c280c50186031c53a8fa5024e0a6c342811d0701049e3428701024e0864377828906a207ba10cc6850d62465c2be858700de53fa093c11d04e60a0c689927681c703f4071411992da25a44b1824b12c103fe090826114d225b44b489630dd6258207ec2190da21b54128903b0752302407e83ad0a1214aa07ec21918121b4427786d504a213c46a38397023a03141df80fd02324dcc594803101fe08f208cc2190da21b5427784f104a2351c1cb80c5077e03f4884811d0d0a1ac40aa8119024d03f608e8685076603f21dfd23902410ece1458a7481fb4424358815501fa049a1d6c0db11164efa1d4c68501be1494985931f086a2f221cbc70118963cc4078835f10e2312c0698f3125ee1a143588ec90b0a15fc2c6919706a20b24058439387a223f44e74219a4720e4a0c3c2db1e0502260c382191f2a0e0c0444393a0760e4c1bf91a318ad0e4e7d2850b0a121c0429980df01b61a1497b88ed0d62034c2e58409075649741a2826311290e16368904c87031ac40934309838e04748f883091a81023e42991c903ea023a112c11d0081007e00f82248017007c0054277803e09da1b9c01f06e5049e00f812686eb007c61b4371803e10820f7c01f03dd0dbe00f8fa086d3007c5244365803e23121a3c01f1cc90d1600f8b608687007c3064341803e410a19bc01f09750cc600f925a865b007c4cc4327803e1f12192c01f0d150c5e00f8d6c8627007c471406f803e01ba177c01f0b550bae00f86028587007c43942bd803e2352159c01f22510ac600f8b168543007c8a34265803e263a12ac01f1e25094e00f85688403007c2c141fd803e536a0f4c01f283d079e00f8e6c83bf007c67141dd803e50aa0e5c01f287d06e600f929a8347007ca00419f803e4daa0ccc01f1621058600f879c82a7007c8b44147803e48aa09ac01f080d037600f8330817f007c0f340bb803e149a058c01f0ccd020e7618149206901de00f827103e21e7405987070d1a2bf40f4401b803602fc905406589d60102025c1af0561011e00f84f10e0a0b7c2fc84811cda02cc4bb9043016247a410182588083011c8d1804101a6011c0258b95247226a42588076809701040698047095201da020c047008230bc0238077009612545ca404b808e0374020c04b026a011c8d18ae318962e6429b837f00ca1a0402081f70b5a17bc3028ee322ce15e454487ff1006123417188750105012e09a837f00ca011c02591a3055e2e5491d84fd1dc62e62025c37f00ca1aa402580bb09422e5205dc0470946125405d4135808e468c5cb40a58b62034a051c4b701a5020e5cb8b9b1666180413882c2808f059c5898047189a07dc0418c03008e3134052834301462c4a052cb130106300c0238c4d0be6019435484670f2a09ec3218b59068e308a051c5b92a19011e00f8ab90082011c2fb86b5173a35b488340478106300c2f8801f16ae3154589893727ae2ae42fb804105c6020c60191b71052290c3cb918f03ea2e74023860103a2311c278916906e20732023c01f157217dc02082e3008e01943e280a28107020c626804101522ae2041c5bb010601040528ab882530b749c340a582fa3152041c0650106028e0a98c468107007c02386fd00821ac47368ab8809b111c069404180820134041816724722e72026c0a5009a17a44ec404d814a2724052804102b6020c05189d702ce05844bd83e301a61c044b2811103ae4dfc1a0804c814702940b3808302c2028c02386a90a96012e025815a809b0ffc02689c2820b0d1406940a582ce029206ec5cb0ef1029606e804115c601040418135014a034c1f18b970bde020c05280650d521a248a085a7209103760208b9c814b01042588114810702940208083008e059c5ce849503b9020e052804101062ccc0078a22814b01045ca40838106011c0208167014a19c45ce8a8901ba0b945cd86710bd218043408a3e81bb09c4020877d01ba2e6c1158b970bd2180429c8f0681bb007c138877d047249cc9b985f7112e0b6c35a868903920a8c19b94b7129246a408288be814b0104571408382ce01045ce84751511013600f81fc8083468c0b38040809721ec4eb4041809a2c4c0208b5704d624dc55c8a4d1846012c3f18c4d0be201fc601404d988e01045ab8ab9149a)) (q (ReplayFast.packedGroup 6 0x2dac1898167030e2ec412081b916d61a3416c81290dfe09c423984888373059c0dc418b89423192094c1671762062c09481bb16d5062e0b3811d17621bfc00c868d02522dac16c82f7064a3c0c0c5418782ce0f0406140b9860e02e460486fd023a09c434686b124e6061c0e4879904a6242a0dcc1b9025231920dcc1671fd904a60b3811d00821bf44c8801914b604a461f4019823e059c5d882e10dfa006206dd1ad01b5067e0b383288327059c5518b2c83171bfc485417b85964e520b9c173008105e615f823282ef1ad413880b082ab491425c414f9dd628ac565413d818e1ad41a541318c020f2c88b86410bbd0466a52899081ff2e04620902a81fb0bc416c806a81731bf4930406183ee284a023c4f10e0a2b0402385f702da0904054850504aa02e41fd895524e21ccc7a78061010a0be407f40b98e0a011c28280a909e209040b685f7234603f4a8380b91f4e073207ec04709e209040b68ac101fa23b408c4123987e2ffc17d88e4808f25540918047235e04c478d4133a35e1132098c43308b61132091c04712aa46bc9e9845b08a6113208cc06112aa2b0438282e10e663d3c042810701ff3fe46c893d2808f018415684f115820b8479580470e0a339476681350ba622ba023d1a3008e2b0417084f10e0a0da4098835f034222047498f2b02ee064c2e98861026604f2077c1f50262030c0fb8e8881870bb408c8a53164230d408880ef01fe030a077cb2114a603fc5b180ef186a0444091804108da30cc3b0412385da179c5d5834105be471207fc0ef18ea1a049928c710246317427e8fe3163d03be176815501de294c37e811d0082053c5b18c0d0d5a4c94a9287e9276613d481e40ef89e21bf40aa86d901fe0dcc2fd948901dd03fe36c80ff16c5055617686fd23a6034c24b8c34829f2c8461a81298d1a0cd2091c123111e2eaa093c0bf0405048e1ef89ec82332eac56482e126722d8c08c8c75064e483c1b0411998e20b8459084f10c02481427a868112aa1b841728a7c81ff31d461a851908ee1ac415a8bab062e483c1b086b1062e483c2f380410dfa453427a85090a160a9c44382e109e20a9c0af94d71de623d2079c49701a503be28c8477008231d437e86b103ce3f8c80e8c35264a3f6a071c671236d030e9bf8b62811b057c1159330811304443cd406f8bee0b6c13881f904723774a22403f89e602cc09486b500420b6c1678357031500862fc84ef02a5007601092f7003a02d419583a70181007653a92f70042302415786850d6200fc594806f050e0074019855903be04ec1b3403f8112465c53a92f700420abc7a880c3234600fc08e86b1011a25d204bc2631215023641f8a69065e0dba044ca7505124bdc01082af0516030c7a88894804329d497b86850d621c040448021011a3682010c089007e468c53a9239012e030c342870108120ae45238275050a0a1c010812301de25d2044d2391812025c06192f70d0a1ac438081ef0112034c2e5840908b6114c0718345112902367988585011a0992071cc79041a48b2044ca7525ee02241168289050a08646c04097812e48e416892f6812f29d497b811d012e0edc655891501c2034c922801d0042038c079819b023a1c0408c86e308c203fc369933a823314946bf858a81ff00fc08e80410d5a1c0437184611c1a280443d89f881e70474342817929da0e2c73f817a81c7060c639817902f5025e06180e3012e03cc06940e3807e468c0938a62812f1c044db94b90daa13c429580e301fe00fca4a8097024209dc4758118812f1c044db94b90daa13c429580e3023a03fc284803f292a29d4604868502a207cc08c809706120b4a093c0e3003a049a07fc01d007e03fc86e812795ee48e48e540ff807e29d497b8c0901861a14358870101e6034c2e5840901fe053c1a24119a97213c406192f7007e31cc12d8f0b043e252c06985cb0231038e53a94b900064bdc6048b2929da13c401f8701136e525406180e30b9603fc12d8f0b043e252c08cd23912f235c40cb40ffa1ba4bc482d848b1f5d038ea5c852b0e0226dc53a8c0929da13d4278803f292a030c06980cf18e6038c86e80f381e641741c1905e81e70e241ca905a81c70474520803f00821c040788a0513fa3fec50140cf82a24892061d2f7007e1a143588d83238207fc2b080c3047a07bc0f482092971030e01f92f714ea07fc8d1855f0d0a1ac43b980cf0176500c9858b3d0516030a067d2f70ee600fc8d191c11b06454408e86850d621b547d2850b1652030c8a582bc818705545348974807f1ac438080c3007e033c04983a90269033e0618a7525ee038c98a80cf263e465c0e3811d007e44f43588685024e0a2427a85090a4a299c594915301e6046407f8aa904ba099a07fd31514ce169c02080d3033e016c0aa847d01fa05ec07f419f840602fc1a885ce82330ec41b140f3819e4c7c0618a7525ee038c533824b007e14948cb82890bf2394420a85cf1bc2151c9bd40e3819e030c01f931f0a4a1ac43808685079204742fb81611fa62bdc06980f129ca4bdc2b09197024e29d48d182af051604840798118819f00fc09380c325ee047434286b10e02033c29280e301e22bdc2fb83c90ab615840b08fd301a6539421a8a7523461a143588617018a118420a819f05ae0abc1438a69023339a44ae40e3819e) (q (ReplayFast.packedGroup 6 0x6e4030807f09ea142415c846f057a0c74081c20d0206099a052c1390ba2029404240df85be018403f914d00121c1430980df012606fc18d40df80c2011c03f914d0c2600241a08093857a0dcc7ab8f91098a3e1a042c06100fe17dc02380090e0a0214112868d01be04a437a94390de20c041a0809308764de43d04129810a037c030824100121c1429282df06361bbc1cf41078d1a0dfc11280470e0a165c1338169066a07a206fc0610bee0b7c34682410d624e7403f80470e0a0b5c50c8663229a14940ca8a4706ae209c2ae89f481273e147c784c51ea90216030807f0bee0b7c023813900121c140dc82bd0c2639540a981c91f260a6c00c812114320dac87e83cb041a099c9f3867f05563b7a030c0850b9a31b403082df004208c415e86131ca9021606182c900c204e4004826d06fd018600480c3027206946b0811e8013037c8d183d900121c148e991a300c2037c0358109055621940ab815d1a7e351c784406181be468c19491a306fe01848d180df010a008408885970be20f6433789df121e04a2030c1110cde463c00491a301be021401085970be20f6416f8705012607d403080c30bee541c09c890f05561a0c0c7812881270f64429886503190026049838302120aac8d1870502ba00242e9894f0daa1b8c0e08532801300240ae408581be069c04280df02fe06ec32986b10212375400c82070bd201ac09483430205024e8d180df07b1021606f8705010a024c8e98d468127024c06f817f0dba468c36086bf0d621c14399818506861d5c66b810709963364297408581be05fc35f86530d621af438292450dba02140d38dd51d9a1ccc9cc818528c2370c1a18ccf0a5d021692292b7010a1cda0d3d1a307b1021606f817f0dba1b0432986b10e0a146439981a7063e0c6c0c281d505121d9c39a83a108324bcc8d980851baa0d0a06fc10901bd04ce21c837281bf0b84382831b291a3c6c06f870509e21b8c09943a98c0208321cfcf8b0c463e4a1cdc0c303ee04c40d2438789fe13dc104437f84960b7c2de813080f30dfc03c40d3870e034a1c8c39101a50e661cd80d2871f0e3c06943978962034a1cac44b01a50e4e1cc80d28717127406943898952034a1c1c5c301a50e0625f847c86e712fc970436b897e0f921a0c4bf23e101062708040864b138c02042d989ca0102162c3db00810aee26b80408573140c02042958a0e010213fc4d1008108ce26c804082eb05d4020420588f201020ecc47b008107362768040839313a402041bb8d660102060c5c90181064e16c82c480df0dac03741638df60ae20a7c1bb064904f6358813c82871acc0e6411d85ba0762081c66f161502e609882db017208c426340b9898e02e40618263003204c408e8041029e04e40a185ff020608ca0a7c263003204c408e8041079602e406181630262006405c8263023a0104992922909ea175205cc1310bee0b6c69e82b7064e02e2098c1c9032604c40618019264a1aa4997814f04c6222414a414f8392064c09880c300324cbc3549325105e22242fc8e7d078a1aa4a878c1b17fa0812098c1c904fe0dcc1318131029e00641c0836b04665084020850103f6320c079414f827204c416d837304c617dc0e4932f0c0a0064125814f056e0d040209349057608ca0a7c1390b660724997814f1046208413893b8857714ec33f86a900520f2c23688171b1620649e2413182621acc26384e902da092a098c23326920dcc1318041047a0724354932f1bb6211c40987f103924cbc00c8193164a04c415d911c86e70dcc03f824a870314fc347817686e708cc0e482b700321aa499793e707d90da6486834886c72b3448c85e286c30834a18801886bf16e4069435787723f0c0694351856e07b41478a42845308a406942eb973e034a118c5f905d5076613c8a7882cf08340e481d903e503be061890901de30c200cc019046101860b380608697059ca80412382ce048a17dc16705f5030e0b380c2868f059c7fe434382ce0f82197c167073d0ca60b39024807b059c01e431382ce304a184c16715610be60b38b1a85ef059c80642ed82ce403a169c1671fe50b3e0b38fa28597059c43042c982ce3ef215fc16716dd0af60b38c7a855b059c4ff429b82ce4faa143c1671fc509fe0b388bc84ef059c452427382ce23ca134c1671675099e0b38bfe84cb059c553426382ce2bea130c167170909760b38c0684b7059c528425582ce281a125c16715d108f60b38adc8467059c584423182ce2ec2117c167155d08b60b38a92843f059c56a421982ce2ed2106c167183108260b38c6883e7059c62141e982ce2d320efc1671501074e0b38b508393059c59641c782ce28b20c6c167143904a60b38a5e823f059c539411982ce284a035c167149500660b38c3f02ce04a40c68c65037201ac5b5811f14b6006463e866f13be463c08c418d82ce063408fc129008e047a0dcc167031601fc7f1418d94b601ac5b58019001e31f20c5c167293901ae0b389910372010400c8c7d27820bc40af806b03a6062c52d818d18ca1c14919418d821606320c5c16700d6074c0948047031501ae178812905be0aac035811e837326440b38019037204a416f85f70682047a047c829236e463c3cb808e8373030c9f5887a830f059c1178637018504a60b38ad08033059c00c8bb10372) (ReplayFast.packedGroup 6 0x4ccc0054021a346008c33582db0042010c347805305e23fc418d405385e24f0413882ab025e0a8c09694d080871b948d1807f0b6900be05788cb048a091c017835b0b6900be057868f119607d4006823905e24f04138829b05b62a7c01782ab054604b4a68805903f6030c1438053008501661ea820506c9008616d80af0d6a01640e4816d0032002401088cb153e08ac1a480c302ce1804077849b05ed016613880b90126006400686010bd2016405d80c30c0202bc9ef87c681771aa433885f725aa5414a8385a7228a0cfc1ca825b03ae044a02cc01905b602ec06185f7003217a433882510456016205dc1390a7619fc17a880322cd02ce24a8208815f04c400681c700320a6c08a80ad0ce21ff442b91b7101609c416d87e30c8618e41b18218815b17a400c40a784ce04442cb40a59e4a40440c48f7080b304e402c801881233ac41164085864e131a03bc18d0222074a037c68d114602c202cc2bd182100fe77984f129ae371c9e940298d8a00340c34027801a08b4011c00d2695007e00f86b5062e0034116401f83e2003601182dd003e0cec115941702ea057c00c800d0186009c2fe938109ea17ac014401f80460cec11c823705ba505c0b8827106161a345378e5d001a1ad42fc80b309e608c403b80af003e0162014c2a71fb2099a013c00d01861f1c00c4023803202e4011817508de057c00680c30cda2334013800d018617ac01181750d5a295a013c20d0752380a011d27512ee009c011800d0186011c00c8539050e13d4014806f08d2199416a822b007e206c09187f1187a0982037c027010a003406180190a720a1c014806f023a02e4115803f10161ab4071408589e20b74779406f801a008c14384f505ca00a406182dd003214e4138836505aa04e415e822b007e2aec40b83091006153a011c977004e13c416e81a11dc20424011809b001a0b2401480c304e20b5400c822b0a7200fc40b881b0fb61f3ca4583f904cd00fe2f082cd0751008e0138305008e008c00682cb0606132c2954029804e13c416e81a1004e011c01184f105ba02b40538029057200fc14a80da807f009c2788047004602b401482b9014e2ef2014c173008208141eb4027804e05d49e08027039a1c1c0b08027039a05d416e802904920682014c17519e5009e01389770126009c00680c300321804014886704b900a600c800d018614e433692010d5211bc340836110ae20544158e871599009e049800d018616ec013817d0031009e049815f004e09741c38cd10031009e00680c3004e00a404986a90cda501a014c027012600a400c402784e205c40af80950126003406182dd00de0ac4383801905e200fc1af802680df09c427d82671c1e1fbc3f8881310ba00641d48f0d12321b9a014c3cb27490036037800d003202a40cf82dd010a180400680290431021605c85f702060f2c33886ab1e4246dc8c7880b0bbe4474321822b100e09ea037c00d0052008c16e86b502ea0734042886f0e0e0a5415c81a1014e0242014c02902ea4f02014c00d008e41ac02380a9001a00a405280bb00de041a05dc0a9001a011c05285f723ce0af409c801908de4f040af836d0641029632a80a529761a3c2e840a5859e02ec00c40298152029438480a9008e029422e80d3027200a42fb82dd0d6a4f041788271129205c46b280cd03f6158419685e51e5607ba066c2dd015217dca828d15015a0962052c0d30272011c054800d003217dca8391e7052e171c0fc81fb067e0dac19083cb01be43ec06680a4820f0b741788e5d213d037e64081712781034e2b788cb27823b9c884892c819b13fc224820881770cfc19080a588de0f2c19e87cb0fd20e1c26440938412021e24a81f280531b1c996400d85ba02e40cf809300520294006827127660cec9c0830b0456021c09c88a70c1d021e2fe867118220062006c2dd0bee0c9c043800d27e9021e0fd81f905ba02942fb8327010e0c1c458829728b5021e0fc80930052084c16e868d04e24ecc19d830708060aa446486c7048a021a052c5f71e9100a616e85f700520cfc27a8327017219c400c80a906421aac1e58df1103e044a014c0a902660b742fb8327017200640cf80a501760f2c2fb80c7087a10cc01481392a0a479c30582cf1dae438c06990e8814b0b742fb8327014902ee16e85f7064e1a3449f8d24812705d44424085839a05d416e808502e6010404c86610672024a014c5ff0d56358c01440a581520c82049c5f707ae3eb42df856a810b05d40e6832480ff04e403f85b3010901fe09480610bee054c03f8373008e041c0a18e2503f6029422d82df00121c142b083ab19aa02ec06f81570cb20ddc456809528720334049415785be5214991819281bf041c03085f705be02ec05283b70286054c094804701be4c2409082ab1c89050e052810708b601842fb8153025201fc16f80470e0a095c0a1852502ae150c463865502ba27d406f415d85e63eec18c41579aee0e120a1c2df10de09040a182bd2405054e0dd8152820f01842fb810705be0e7412c807f008e351c382887f05560a2c1a4812114d1054e0e48152820f041c030837f03ea01fc00489730a56072427a8281057a006409c87910f16204c88580290625041e030822500fe04e48a684f508de041c7fd8018825304a405284530a5504a609c80190a76)))) (q (q (ReplayFast.packedGroup 6 0x11c0ad800f00520b6c00385cb006607dc828917d0406014401c805700b63b0479280a5013e4a5c03c4033807a011c4d640078066010400390c5001e0b54884821d0001001e8628007008e01643318043119e0c52020c00f04e2002434380590b921a7c3638c4b2022018400c80470086003c15a927305aa0104330810d05323f1407581b11fae4a0a019c009001e018402c804704f200cc3438c4b0b921a7c02180190d8e49cc0ec804180820b6421c8410806700240078279006600c403080591bea1a24022801903b202c42a485cb0d45003e004803d00c2011c6fa800f0d12011413a89b300e2006403b81d900160a84861817301ea13f40b78f7080ef002401e827500621a2410982a50386502a038c00900b2172403890c5262a01ae111905080c329d4004400f808a006401e8045008e010c1ff903300c228bc01e895d001e26aa030c2e3039a0d7202cc00900b21a1c7f486a10d8a1b24030924500d6096400480591fd2018434386a10d8a1b2403590511f6e0e2c147406b82aa07fa030c00900b201ac3dd405980c2016403b8ec080b3018402c807f0002020410a9050810301841bd80c70c1501fe004848f1dc9018685a8009071e0e44760841b14ea42b4469803d218a42b47e785cf218e02042b08215000244241a68a950c022a4202cc05900c242d202cc05900fe3a8c760407f80b201de1cc91c32159016600480590d0e1eec7f486a10d8e1b247958ec107320e4485690b50b1a0004653809c80b3002401e804702b640cc02c86870f763fa43508701144e07dc8288eed00d73b041c890b50b1a4ff202cc03d008e056c02c8121134e3dc41c4934080c30e4420d8ec1293242b202ccefb216a04840558f708053011c0214019808e00a400c404d872e028c0894047808e3b040a49032808f40cc09f81451f8a29547b840459cf60022021c03d12e900fe08a803da3460022017c1a3283500a627f84f713cd009e050902e80471284149401f82b6065c7824019a0d6430a006c2290ac207ba005c0d5234900260058009023d002e1bf80098032002c006807700120112005c02900160d1c004c029004601fc0048019001a02b4005818d03a6007c0eb823f057e0cfc0618f0503ea5412011c01f053600a401180fd05564e8a011c029001200fa00fc0290032003401780430b2603cc0e940198ce202b4357826b00321ae43ca827d001a00a4004834a803300640068087092a003c0354019801a19c4056801909ea00a4017801f004614642378f111335007e0068255015a1abc13587e3045d00668a68028801b00a4006802f0bae030c00c83a500520034017801f0d621bfc0f381de801b009c00682bf0052011c056808514860e6c054806105a600a402c8027008e003415f8085015a290c1cd80a900c2043c1a48671236e09ac059808b0556013400c8071027214ec01e408b804e003415f8085015a290c33880190446306a042c029004e011c00682ec80c3044c17d81d104cd01660148027008e0034022c0ad26fe0bb2013c02700b2006415f821f0ce202b401480090ffa215ca18804480b30afc01fc0ad065d00f6354866f08d61a043884029807a00a401f811504e600bc07990890dfa13bc3499521122d00a6056802904960ab402c403d803200f408a4059a6fe09a201ec0290d56071c125866f015a1ae43ca94a5045a02bc1344029805200bc10c80270d5200a40568273022a08b413082690cde376c3fe87cd1026215c1258a4303ea0064300803d0bee01648a28445009a4224295950709ea4b4a02cc5f70c020b8c2d385670ada4b5429a8181067e4b4c02c806080534d240458085015a08b401481308117007c0ef80a90186007c11e8085057e21ea042c01f04d20ccc045811f05c60212045c0ad269208b4014c6af011d007e014801e80c313d40b94043805e13bc37e8147029e17d4030403f8b6a272c09d802f805e146401f85b50316010c9bf802f0a32062c02186af011a0c8422493490ffa1fe404984f50a46024403591b70f2e022c0c282c105ca1792049d14d0115024624a802e811b00bc28c85b50b3e022e0178495022900fe69e802f807e00bc04582fd0739022e01f802f05be044c24d8368805f00fc84480190116030c9928043011a08941e586af2a4a39f43f485fd005d023602183a504c5022e37e804303161ac41e4808b04c6029c9bf408b8d621bf41e48225008600640c5808b02724d241bf853f0bee1abc4178f0f0f9a15aca83833f009a0cf2045c2250796010c357818b0bfe359c4099321105e04643178ff480b30f2c7ea833c807f00fc02280430032062c125826526424dfc3e68109044a0f2c338846f05f223340af819b0136016201fc0450032002411280430316047c1328277012247241e587910f16022c40987e904aa177c17084f10c82132426784f502be00fa02cc0d11bd20fda021c04300b205a4116405983be010e02184f904d1010e005800d0032010c15682db282a08ac442815f001a02e4338818b0d56089435c8795108e1f7c1309157022a190c9d88d9b07de1d944cd40538bee19840ec88cf1ac9010e00c804307960982021c18b05b622140469414805f1bf434683f50de1008e03282c280432da40f08e5a802b13fc629400b85b61ad48d1802327820bc4021868f004200bca1c8015121a) (q (ReplayFast.packedGroup 6 0x3e40d18289042622c412991e30146024c5b6824f158e007c1a8803d895a00fa002c033006e001200ec03d0279002600e800881bb00f454740db807a0bfa06ac03d02f50306060800881a703c400440d182c60022066c4090011018e01e8062818f05ac00440c3826e002205ec03d1f5502ee60b8008817333a400440b383d60022057c03d144102b68a08008815700f4a1b40a7807a4e4a052c03d18ad028e625800881434ef4004409fa8b2002204ecaf70011026e9c48008812b488c0044093a32e0022048c7bb0011023e34e8008811b1a6c004408b8df60022043c7010011021634b800881031a1c004407f807a289203ec03d145101ee01e8b8280ef00f44fd4075807a2692039c03d135901c601e895c80d700f44d54059807a26ba02bc03d136501562e2800880a7172400440498b960022023c6a3001100b63508008805700f45d44015807a29da007c03d166d00160048003000e53bc752874f04463b7434c85c9008e0dd400480070b92442412780550092002412182af2719000e00485cb000600140f092b1005617dc3a78edd071a00b2002c0051dba088c7524005807a001c0a88c7f11da04f463f80c502a252d465980fb01f2486a001c0090b96000c007904b043a4192001c0090b96001c0028d8300060142002c053000e07e42fb82e3000a1ad43a7815101fd001601e80090bee014c17180070b961d2c028815104de31fc90a902b1f564e340e680c707463494987837d19d2001400a90ff043a423a029c009000e172c08080519dba08747574039855e0022016c02d23ce01441de403784360024019800700920024019803900ba00dc03a8007044e0884832904b0d3217241d3847105120a14831905901ba0a341218fb101ca05040db821080a30df406c8212807300dc028800900ea01cc00382270442419482586990b92084c142803903dd01460048033000e01261578cb2806f00dc01940198032002201bc009000e01d41138037005a424400cc6990d363ffc2e581fd03ca0064a9c402d80120784a7792b10bee15741a980490d0e0b5c0d182e3005a2242024c00903c2016c1218689034500de0398037078500e606c8198806f002400380730b9617240f781b529de299c66e814d1f72121c1734033801200cc01b85cb0b92012401c8f8300a2080ca59835480a3002401c8f83009200cc01b80070d32346c0188035017e014473783af1daa3df42428f8880a3014c024403980920144737803900a7078410d8f6a8073002401980370b9601240288e6f078a001c1018de10072015c7bd80c91d4e20cc394871f00f2086c0a08f6b051a3d12028c009009200cc01b85cb00a2080c0048033006e0ebc7be842300d649ac02480590b92076c0f18f6d28de014a035c0071ec600cc01b83af1efa01a410781ab035a3d141458f7880b300240248033006e17242e580070d32346c89e8a67262a01647b5821b1cde0ebc0ee8f7d090a3e2476a8f8300e21c94387806a80e300240038049006600dc2e480591ed6086c73783af1efa0ed47bd8d5301920f9c2458f4480d7002401980370b92012402c8f6b0b96086c73780510406076c0f18f6d0f1a0ad40038f63075e3df45338d1b262a1a6489e81dd090a3e2492f8f3b1ea63e0c0d48423074101664128008809300247b38049006600dc2e48007044208547378f6b2212093c15788ec80a7184c7c64049801200cc01b85cb03fe3d9c023c03d14c5010697b8008806f3e2c10e822704463dac737802b1ecd00ce004800700663e2c01b8f7d072239bc02082af1ea100de02091c3001200cc7c5858d1ed61714020832b27ca00da020c009000e3dec1cc8e6f00820abc8e5404180663e2c7bd83991cde106c7be848f1ed6014401bc2151ecd00ce019838f1ef900ce01983931ef500ce5d286211f1900a600482af000d00662b08337225607fa007c21504464242003c00900b2003c2e585c9000e414453a8019218e00a40fb81788053002400c90c700b2003c53a80290b922c9c2ff89908053002402c8a75001e172401b800720a200a40fb8aa28053002402c8a75001e172c2e4801902f2431a00cc00900b229d400785c90c25003e862806b000f002402c923b001229d40048059001e43142e58a67262a001c6fa8019037a2ca434480292186337483583550466049a014c00900b2003c86285cb14ce121485a83af06fa036472093fc8033002402c800f218a172c0048fc51bea1a2400c8ed9024e080c0f09310803300243448a67262a07d4003815f012a01646fa804702b6278c3328271114607740fe83ff00723b047b8877f01ce06dc8828078801f0024003809500b237d402385a70d4a1a24772913f0052520c18a80190d8a0d3c24880530c6a02c2003c009000e3b94004803d00b2172c00790510066298a01bc613218d00ce00790510066085400040338012003c02c923b002e1a8436286c91bb9005e3448008801f002402c85cb227a299c98a800f006e07849fe803d001201642e5913d262a299c007803703c2000403381e3212e076c0ff83d7000e29d4808807d076a0ebc85690b5064600cc02080170f06215424290a721860c4491c800a8083001c0248f710296122c7e2403381d603a47e280bd1ee1003e02c8007202201ec02f805700b63b0485680a51dea3dc2003c00900b2) (ReplayFast.packedGroup 6 0xa0c068828b004e225200cc08b002e024c00c825f121500ae24a89668033000401c80410032012400fc00909490066000808b002e242c06290390082004c01c8005004e169c358801f00560d140168a6907fe267ca5580070032538c0fa8a0d1e0900b6000803911da2e04127402b800200e40048005004e07fc4bc80631eb608547ac40298002004c01c83ff0d5e27143c7401f800200e4004815b003b00f415b40138002009c02086b10072005c1388307018e028404982a90cc20804987820a800b000401c8013013a06d404580cd271a32cc01386b1002e15241ba80c71a4e059412780010072009c009809d01160334659938d0a92031c0848ac7000a267c00f4005800200e40138013013a022c0668cb3271a15240638009007a0012009c00100724e3409080090082022c3588017003a004c01481ef08ba079c02680428053010404580170182291a013c0010512005c02080930b0e022c04b40218002017c04586b1002e02fc0108203005215741a980b100de0a0c0654025800200e40ad877f07fd008600086b105120dbc049401b893600fa00cc12102b60ffc0768a0d29c62842005c0650826009404f80b8800f0f044f540018066016c0038001003201241db81ff0062067402d80010056181406e400780b600cc0038001002e00b402386c50d8e012400583af074e3d046d8801700c2184c00081ff008e169c022802b0d02006c28d828f009e415a005c017008e01240228007001600840008abf000207fc00b802d0d9201840228005051e09c44259052804300040ff851b051e1214827400b802e011c02485a7008a0004015868100c22b1c01083c500160b1427f801a8043000400b804700922b1c03086130b4e00ac340844309ea006e3548b0314ba20a40bc8aa3231e0f32000c061006600dc3098017005a00bc0238033006e1b1c362804b09ea0004227800700423d0405a80268003012c02280350096005c0178033006e0114023801b000200ac03083af0862001c28d811b009f1814205404b802e011c0198049005a00bc030804b01b6013c8658433087200dc00d8271054a1aec06b834500a2302c6fe802b0d022972028c033002e00b436386c5008e10341488359076a0ba2027c017005600cc01b868100960b948cd885700c2011c02485a702f22a8c7e681f707a611fc2d1404b802e00b401780d9008e00cc02486c90d761b1400d931b10b60acc1b8402f805e01440198017008e0edc00380218066005c02383af006e00b435d8045003600841a79311039605dc02592c3216d012e1da83af0092146c15b811303da012c23f806d00ba093402792ff0249012e24290aa804300cc00b8047076a0ebc00d800100ce011452a8021056e044c02e847f021e0444855902d215e10a4025405d9ee612147b74051808a006c03084ae805f00bc00b80470066012401b802d0d921aec362801b00c2321c36f885b06e100be0288027806600dc022801b0002018408d802f004d0146019803700360df44938bb90092299a010c5210a3640d200dc01b002e00b436486c5008e011402880208037005c02380452212014c00d405b81020244029802d010e006a028c049003500ae0308045005600ee24a803e8067011400d402f8002086c08b4027885a102a005c02700d2006c01b8061006a00bc71d86191c6e42f402888c11bae37340708f2701063b0c005803b00f21c6c38781b3053a06ac23290a91f8e0354053829921320ad46f18000805f018400d8037004e00d40198051005e430421c8515091607147e540518c26432a019c623000d002e0308d7b206a40c40058439082200cc28a4035890a009e00d803700c200d40038e3b0c3238dc85b861b2176373401390b31bae230479180e11c5e3af4817803b035e052403c871f02b1009e0308e3b216e009c01bc0530121009e30c80610c3642ec01386212171009e21283b707623af48558027035e40ba01ac01b00c2189c31190b92176014c3094033838a02ca018c0610c2500be0058dd88053020402a9284804b00d4018838104fe0aec209401b81e60e2c0894019802e011a009c0cf00c1001655e8350800700cc0038003019e00a405e80190036001404780d3160a07bc2c681b50025006600180290066009400380cf003207ba012c033000e000c01480bd0036001404780cf0e9e007200dc003005200cc00d8007019e1d3c05e80cf004a07bc0438121271a13c4a318528804b021c047801d960a1564017401b810e034c5828007010e034c0da8081011e033c0f7858d0027004c1cc802480334e341bc40139d96085c8404005800600cc0038039000e023404580cf0e9e01341c18edd07220e6487890e50656001417594632202004c14f4005a39e0174042808d025614fc0d192a08007007401980370006001c0028151020223b40da82dd1efe0e14278801a800b00740028033006e3abc35a82b50006001c02882151d4a016c6b78a67262a44f40ff801926120f5c0ed81e31d96060c0c88eb7046a397a00ec005006600dc003801d00723abc00181b5106100760028033006e000c0038151036a23b463f8017020252d407a80f701f253cc15480ab0012006c17182588037001c0a880230085001601980370006001ca77800502a231fc027801b11da031400e8101296a02f49c68cb301f6))) (q (ReplayFast.packedGroup 4 0x169c03994e3000d000e0008039000a056c00983ff0ce2000c00480bb00160274014885307ba01ca005c0010072007a004c00100720104004800b00921292005c001002600e400283ff02b619a41e340058012008a001c00900160074000802100320a2c01c8009000a002c5348041201223b47a8801300060032010c00100320a2c01c8005001629a416880408007042c00180c90c4a00840e78f5f0fe63d82010d37f03d90036004800b007a01fa005c03f0002002c01c88ed00320a0c068815b00260ffc14582e50012001401580890222057c79c848b1295002e00080190506034401c815b00260ffc135867105ca010401381f504f61e2c3cb80711782002c032802900420124006400b80020064172803902b6004c1ff826b004e07d413d878b0f2e01c45e0802502be0a0c068830d061e002401f802d05b2081400589b903de0274010913d113900b60008039007e056c00983ff04d6009c0fa827b0f161fa4004808b002e0f1401683351a2213dc4b3402d8002026400c809f17920a0c00b86b1066200e40ad801307fe09ac01381f504f60344020808b001607bc0108457012a02e42ad8f3b01610086000803902b619c402080090052012422e400b8082022c358823b0762017c2b08b390042080c1b381350bf2002a013c0010032) (q (ReplayFast.packedGroup 3 0x169c00381f70aae20243ca88a1002200fc1408111002a0bbc03b4011801a000c2d3803f00220414a8c80068023000c2d3803f0016001c029801100f5002e0058009001b000400d80728013000400480a4800b0014001400b816e001a004c0490005001e000801b02b5000e000800d0006001c004801305b61ad42fb805700b2002c01d806a8017026c061800b0391004e02b815b07fe005c056801300ea02a4057937f0bd20162009c06b0d5207443008058801b001c021400ba84201d2004c003000e056c02b840100e5001e00b80ad0045000601c8000800b02340004003800a0004009803907fe000c0ad804100aa) (ReplayFast.packedGroup 2 0x9000a000c00685ef002200fc005800700020414029801305de01b400740138006003401f8001020a014c0058007058e01f2000c007001a00442f780030b4e07dc2ab88090f2a004c0fb8281021222dc00080ae8027001400685ef0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36854 : (runProg 6 (evenMask 217) (s36854,get4 s36854 0) p36854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h43 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36854 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R Z7302 u80 80),(R u1 Z3 1)⟩,⟨(R Z913 u84 84),(R Z4931 u22 22),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,(R Z5716 u106 106),Z1957,Z1957⟩,⟨(R u56 Z2827 56),(R Z6568 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z189,(R Z4054 u22 22),Z7607,Z189⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5233 u22 22),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),Z5898,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6758,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4489,Z7848,(R u65 Z428 65)⟩,⟨Z1589,(R (R Z5375 u90 90) u106 106),Z1589,Z1589⟩,⟨Z2425,(R Z6112 u80 80),Z2425,Z2425⟩,⟨(R u126 Z3302 126),Z6912,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z651,(R Z4782 u22 22),Z651,Z651⟩,⟨Z1819,(R Z5601 u32 32),Z1819,Z1819⟩,⟨Z2643,(R Z6324 u80 80),Z2643,Z2643⟩,⟨Z3519,Z7157,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3826,Z7383,(R u65 Z23 65)⟩,⟨(R u24 (R u20 Z982 20) 24),(R (R Z4981 u32 32) u106 106),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u7 Z1987 7),(R (R Z5764 u106 106) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 (R u24 Z2885 24) 56),Z6633,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4236 u22 22),Z7672,(R Z269 u8 8)⟩,⟨(R u91 Z1389 91),(R Z5261 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 (R u43 Z2249 43) 44),Z5978,(R u44 (R u43 Z2249 43) 44),(R u44 (R u43 Z2249 43) 44)⟩,⟨(R Z3120 u108 108),Z6798,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4586 u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1659,(R Z5406 u90 90),Z1659,Z1659⟩,⟨(R u44 Z2472 44),Z6166,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3355,Z6964,Z3355,Z3355⟩⟩,⟨⟨(R Z702 u80 80),Z4824,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u44 Z1836 44),(R Z5632 u32 32),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2663,Z6380,Z2663,Z2663⟩,⟨Z3608,(R Z7189 u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R Z7481 u80 80),(R u1 Z39 1)⟩,⟨(R Z1074 u117 117),(R Z5013 u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5785 u106 106) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z6680,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4370 u32 32),(R Z7758 u28 28),(R u71 Z319 71)⟩,⟨(R Z1470 u30 30),(R (R Z5294 u22 22) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2306,Z6017,Z2306,Z2306⟩,⟨(R u126 Z3199 126),(R Z6843 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u44 Z555 44),Z4687,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1723,Z5524,Z1723,Z1723⟩,⟨(R u121 Z2541 121),Z6212,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3413,Z7044,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),(R Z4849 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1869 u108 108),(R Z5659 u117 117),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6422,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3661,Z7237,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,(R Z3982 u22 22),Z7550,Z88⟩,⟨(R u71 Z1172 71),(R (R Z5194 u22 22) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),Z5845,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2961 121),Z6731,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4443 u32 32),Z7802,(R u71 Z367 71)⟩,⟨(R u126 Z1542 126),(R (R (R Z5342 u32 32) u90 90) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2344,Z6052,Z2344,Z2344⟩,⟨(R Z3232 u64 64),Z6884,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z609,Z4740,Z609,Z609⟩,⟨(R Z1760 u106 106),(R Z5573 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2602,Z6268,Z2602,Z2602⟩,⟨Z3454,(R Z7075 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z840 65),Z4884,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u117 117),(R Z5689 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2741,Z6476,Z2741,Z2741⟩,⟨Z3718,Z7275,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3783,Z7326,(R u1 Z7 1)⟩,⟨Z917,(R Z4936 u22 22),Z917,Z917⟩,⟨Z1966,Z5737,Z1966,Z1966⟩,⟨Z2836,Z6584,Z2836,Z2836⟩⟩,⟨⟨Z194,Z4103,Z7616,Z194⟩,⟨(R u91 Z1372 91),(R (R Z5239 u22 22) u32 32),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u44 (R u43 Z2197 43) 44),Z5942,(R u44 (R u43 Z2197 43) 44),(R u44 (R u43 Z2197 43) 44)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6764 u80 80),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z440,(R Z4514 u106 106),Z440,Z440⟩,⟨Z1594,(R (R Z5380 u90 90) u106 106),Z1594,Z1594⟩,⟨Z2435,Z6120,Z2435,Z2435⟩,⟨Z3317,(R Z6922 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z657,(R (R Z4789 u90 90) u106 106),Z657,Z657⟩,⟨(R u44 Z1823 44),(R (R Z5610 u32 32) u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2647,(R Z6337 u80 80),Z2647,Z2647⟩,⟨Z3525,Z7164,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R (R Z7413 u28 28) u80 80),(R u65 Z27 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4986 u32 32),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1995 7),(R Z5769 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6642,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z288,(R Z4247 u22 22),(R Z7738 u28 28),Z288⟩,⟨(R u91 Z1393 91),(R (R Z5269 u22 22) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2253 44),(R Z5990 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z493,Z4650,Z493,Z493⟩,⟨(R u1 Z1675 1),(R (R Z5413 u90 90) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2501 u108 108),Z6178,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3375,(R Z6999 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z707 7),(R Z4830 u32 32),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1848,(R Z5637 u32 32),Z1848,Z1848⟩,⟨(R u56 Z2667 56),Z6392,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3613,(R Z7200 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,Z7494,(R u1 Z44 1)⟩,⟨Z1112,(R (R Z5017 u106 106) u117 117),Z1112,Z1112⟩,⟨(R u56 Z2044 56),Z5822,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2949 121),Z6686,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4394,(R Z7766 u28 28),(R u71 Z324 71)⟩,⟨Z1484,(R Z5301 u22 22),Z1484,Z1484⟩,⟨(R Z2316 u46 46),Z6024,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3203 126),Z6856,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u44 Z564 44),Z4703,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1730,Z5530,Z1730,Z1730⟩,⟨(R Z2556 u117 117),Z6222,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3422,Z7052,Z3422,Z3422⟩⟩,⟨⟨(R Z754 u80 80),(R Z4860 u106 106),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1874,(R Z5666 u106 106),Z1874,Z1874⟩,⟨Z2700,Z6430,Z2700,Z2700⟩,⟨Z3670,(R Z7255 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3998 u32 32),(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,(R (R (R Z5198 u22 22) u90 90) u106 106),Z1235,Z1235⟩,⟨Z2083,Z5852,Z2083,Z2083⟩,⟨Z2965,Z6735,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z392 1),(R Z4451 u32 32),Z7818,(R u1 Z392 1)⟩,⟨(R (R (R Z1574 u23 23) u27 27) u32 32),(R (R Z5350 u32 32) u90 90),(R (R (R Z1574 u23 23) u27 27) u32 32),(R (R (R Z1574 u23 23) u27 27) u32 32)⟩,⟨(R u126 Z2377 126),Z6074,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3243,Z6888,Z3243,Z3243⟩⟩,⟨⟨Z621,Z4745,Z621,Z621⟩,⟨(R Z1764 u106 106),Z5580,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2610,Z6273,Z2610,Z2610⟩,⟨Z3470,(R Z7097 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),Z4889,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z5694 u117 117),Z1924,Z1924⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6536 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3733,Z7281,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R Z7357 u28 28),(R u1 Z15 1)⟩,⟨(R u91 Z961 91),(R (R Z4948 u90 90) u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1973,(R Z5743 u117 117),Z1973,Z1973⟩,⟨Z2869,Z6602,Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4190 u22 22) u90 90),Z7625,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1377 91),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u43 Z2207 43),Z5960,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3071,(R Z6780 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z459,(R Z4557 u106 106),Z459,Z459⟩,⟨Z1603,(R (R Z5393 u90 90) u117 117),Z1603,Z1603⟩,⟨(R Z2450 u107 107),Z6136,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3321,Z6930,Z3321,Z3321⟩⟩,⟨⟨Z683,(R (R Z4795 u90 90) u117 117),Z683,Z683⟩,⟨(R u44 Z1827 44),(R (R Z5615 u32 32) u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2652,Z6352,Z2652,Z2652⟩,⟨Z3568,Z7171,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R (R Z7447 u28 28) u80 80),(R u65 Z31 65)⟩,⟨(R (R Z1046 u22 22) u23 23),Z4991,(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R u71 Z2010 71),(R Z5774 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2937 57),Z6650,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z292,(R (R Z4274 u90 90) u106 106),(R Z7746 u28 28),Z292⟩,⟨Z1439,(R (R Z5276 u22 22) u106 106),Z1439,Z1439⟩,⟨(R u44 Z2257 44),Z5998,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6816,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u91 Z531 91),Z4665,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u65 Z1695 65),(R (R Z5511 u32 32) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6188,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3382,Z7019,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R Z4836 u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1856,(R (R Z5648 u32 32) u117 117),Z1856,Z1856⟩,⟨(R u56 Z2672 56),Z6404,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3635,Z7210,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R Z7526 u28 28),(R u65 Z64 65)⟩,⟨(R Z1124 u88 88),Z5040,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2058,(R Z5828 u117 117),Z2058,Z2058⟩,⟨(R u121 Z2953 121),Z6708,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4415,Z7780,(R u71 Z328 71)⟩,⟨Z1496,(R (R Z5308 u22 22) u117 117),Z1496,Z1496⟩,⟨Z2322,Z6030,Z2322,Z2322⟩,⟨(R u126 Z3207 126),Z6866,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z586,(R Z4715 u117 117),Z586,Z586⟩,⟨Z1738,(R Z5549 u106 106),Z1738,Z1738⟩,⟨Z2582,Z6232,Z2582,Z2582⟩,⟨Z3428,Z7061,Z3428,Z3428⟩⟩,⟨⟨(R (R Z779 u8 8) u32 32),(R (R Z4864 u106 106) u117 117),(R (R Z779 u8 8) u32 32),(R (R Z779 u8 8) u32 32)⟩,⟨Z1893,(R Z5671 u106 106),Z1893,Z1893⟩,⟨(R (R Z2717 u84 84) u120 120),Z6444,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3689,Z7260,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4006,(R Z7589 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5204 u22 22) u90 90) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5858 u117 117),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6747,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4463 u32 32),Z7825,(R u1 Z405 1)⟩,⟨(R u91 Z1580 91),(R Z5356 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 Z2390 126),Z6089,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3258,Z6893,Z3258,Z3258⟩⟩,⟨⟨Z631,(R (R Z4768 u22 22) u90 90),Z631,Z631⟩,⟨Z1794,(R Z5587 u32 32),Z1794,Z1794⟩,⟨Z2619,Z6292,Z2619,Z2619⟩,⟨Z3475,(R Z7132 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z856 65),Z4897,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1936,Z5701,Z1936,Z1936⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6548 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3739,Z7290,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,Z7378,(R u65 Z19 65)⟩,⟨(R u20 Z974 20),Z4971,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1977,Z5752,Z1977,Z1977⟩,⟨(R (R Z2875 u117 117) u120 120),Z6622,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4226 u22 22),(R Z7649 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z1384 91),(R Z5250 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 (R u43 Z2245 43) 44),(R Z5970 u80 80),(R u44 (R u43 Z2245 43) 44),(R u44 (R u43 Z2245 43) 44)⟩,⟨Z3106,Z6793,Z3106,Z3106⟩⟩,⟨⟨Z467,(R Z4571 u106 106),Z467,Z467⟩,⟨(R Z1655 u80 80),(R Z5401 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2454,Z6150,Z2454,Z2454⟩,⟨Z3341,(R Z6939 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z696,Z4814,Z696,Z696⟩,⟨(R u44 Z1832 44),(R Z5627 u32 32),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2658,Z6370,Z2658,Z2658⟩,⟨Z3591,Z7181,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R Z7466 u80 80),Z35⟩,⟨Z1054,Z4996,Z1054,Z1054⟩,⟨(R u71 Z2018 71),(R (R Z5779 u106 106) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z6661,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z296,(R Z4306 u90 90),(R Z7752 u28 28),Z296⟩,⟨Z1459,(R Z5290 u22 22),Z1459,Z1459⟩,⟨(R u44 Z2261 44),Z6006,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6826,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z548,Z4670,Z548,Z548⟩,⟨(R u65 Z1703 65),(R (R Z5517 u32 32) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z6202,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3388,Z7037,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),Z4842,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1865 u108 108),Z5655,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2678 56),(R Z6412 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3644,Z7222,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,Z7534,(R u65 Z68 65)⟩,⟨(R Z1128 u88 88),Z5050,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2071,Z5837,Z2071,Z2071⟩,⟨(R u121 Z2957 121),Z6714,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4430 u32 32) u106 106),Z7796,(R u71 Z332 71)⟩,⟨(R u126 Z1530 126),(R Z5332 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,Z6040,Z2334,Z2334⟩,⟨Z3211,Z6871,Z3211,Z3211⟩⟩,⟨⟨(R Z596 u108 108),Z4732,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1751,Z5565,Z1751,Z1751⟩,⟨Z2589,Z6248,Z2589,Z2589⟩,⟨Z3445,(R Z7068 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R (R Z784 u8 8) u32 32),(R Z4879 u117 117),(R (R Z784 u8 8) u32 32),(R (R Z784 u8 8) u32 32)⟩,⟨Z1898,Z5685,Z1898,Z1898⟩,⟨Z2731,Z6460,Z2731,Z2731⟩,⟨Z3707,Z7267,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4041,(R Z7594 u28 28),(R Z163 u8 8)⟩,⟨(R u121 Z1280 121),(R Z5224 u22 22),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R Z5865 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),Z6751,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4473 u106 106),Z7836,(R u65 Z421 65)⟩,⟨(R u91 Z1584 91),(R Z5367 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2403,Z6102,Z2403,Z2403⟩,⟨Z3263,Z6898,Z3263,Z3263⟩⟩,⟨⟨Z646,(R (R Z4774 u22 22) u106 106),Z646,Z646⟩,⟨(R Z1815 u107 107),(R Z5593 u32 32),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2634,(R (R Z6310 u28 28) u80 80),Z2634,Z2634⟩,⟨Z3509,Z7140,Z3509,Z3509⟩⟩,⟨⟨Z897,(R (R Z4921 u22 22) u90 90),Z897,Z897⟩,⟨(R Z1949 u46 46),(R Z5710 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u126 Z2818 126),(R Z6562 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3759,(R (R Z7297 u28 28) u80 80),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,Z7313,(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4932 u22 22),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1962,Z5730,Z1962,Z1962⟩,⟨(R u56 Z2828 56),Z6576,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4056 u22 22),Z7612,(R Z190 u84 84)⟩,⟨(R u91 Z1368 91),(R Z5234 u22 22),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u44 (R u43 Z2191 43) 44),Z5906,(R u44 (R u43 Z2191 43) 44),(R u44 (R u43 Z2191 43) 44)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6759,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4491,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1590 91),(R (R Z5376 u90 90) u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2429,Z6114,Z2429,Z2429⟩,⟨(R u126 Z3303 126),Z6915,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,(R (R Z4786 u32 32) u90 90),Z652,Z652⟩,⟨(R u44 Z1820 44),(R Z5603 u32 32),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2644,(R Z6328 u80 80),Z2644,Z2644⟩,⟨Z3521,Z7158,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3827,Z7389,(R u65 Z24 65)⟩,⟨(R u24 (R u20 Z983 20) 24),(R Z4983 u32 32),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u7 Z1990 7),(R Z5766 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6634,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4238 u22 22) u117 117),Z7673,(R (R Z270 u8 8) u22 22)⟩,⟨(R u91 Z1390 91),(R Z5262 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 (R u43 Z2250 43) 44),Z5980,(R u44 (R u43 Z2250 43) 44),(R u44 (R u43 Z2250 43) 44)⟩,⟨(R Z3121 u108 108),Z6799,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4631,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u1 Z1663 1),(R Z5407 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6168,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3359,(R Z6994 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z703,(R Z4826 u32 32),Z703,Z703⟩,⟨(R u44 Z1838 44),(R Z5633 u32 32),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2664,Z6382,Z2664,Z2664⟩,⟨Z3609,(R (R Z7192 u28 28) u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R Z7482 u80 80),(R u1 Z40 1)⟩,⟨(R Z1075 u117 117),(R Z5014 u106 106),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2024,(R Z5788 u106 106),Z2024,Z2024⟩,⟨(R u57 Z2946 57),Z6682,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4372 u32 32),(R Z7760 u28 28),(R u71 Z320 71)⟩,⟨(R Z1471 u30 30),(R Z5296 u22 22),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2308,Z6018,Z2308,Z2308⟩,⟨(R u126 Z3200 126),(R Z6845 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z557,Z4688,Z557,Z557⟩,⟨Z1724,Z5525,Z1724,Z1724⟩,⟨(R u121 Z2542 121),Z6213,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3415,Z7046,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),Z4851,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1870 u108 108),Z5661,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6424,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3663,(R Z7250 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3984 u22 22),Z7551,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5195 u22 22) u32 32) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),Z5846,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2962 121),Z6732,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R Z4446 u32 32),Z7803,(R (R Z386 u80 80) u88 88)⟩,⟨(R u126 Z1546 126),(R (R Z5344 u32 32) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2345,Z6056,Z2345,Z2345⟩,⟨(R Z3233 u64 64),Z6885,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z615,(R Z4741 u106 106),Z615,Z615⟩,⟨Z1761,Z5575,Z1761,Z1761⟩,⟨Z2605,Z6269,Z2605,Z2605⟩,⟨Z3456,(R Z7077 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z843 65),(R Z4885 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1921 u117 117),Z5691,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2743,Z6484,Z2743,Z2743⟩,⟨Z3719,Z7276,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3784,Z7337,(R u1 Z9 1)⟩,⟨(R (R Z943 u23 23) u27 27),(R Z4940 u90 90),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨Z1969,(R Z5739 u117 117),Z1969,Z1969⟩,⟨Z2839,Z6592,Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4114,Z7617,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1373 91),(R (R Z5240 u22 22) u32 32),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u44 (R u43 Z2198 43) 44),Z5954,(R u44 (R u43 Z2198 43) 44),(R u44 (R u43 Z2198 43) 44)⟩,⟨(R u121 Z3055 121),Z6765,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z452,Z4535,Z452,Z452⟩,⟨Z1595,(R (R Z5381 u90 90) u106 106),Z1595,Z1595⟩,⟨Z2437,Z6124,Z2437,Z2437⟩,⟨Z3318,Z6924,Z3318,Z3318⟩⟩,⟨⟨Z663,(R Z4792 u90 90),Z663,Z663⟩,⟨Z1824,(R (R Z5611 u32 32) u106 106),Z1824,Z1824⟩,⟨Z2648,(R Z6340 u80 80),Z2648,Z2648⟩,⟨Z3563,Z7165,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R Z7416 u80 80),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z4987 u32 32) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R (R Z5770 u106 106) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2933 57),Z6644,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z289,(R Z4248 u22 22),(R Z7741 u28 28),Z289⟩,⟨(R u91 Z1426 91),(R (R Z5270 u22 22) u106 106),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2254 44),(R Z5992 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6810,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z514 u27 27),Z4654,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u65 Z1689 65),(R (R Z5414 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6180,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3376,Z7007,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z710 7),(R Z4831 u32 32),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1850,(R Z5641 u32 32),Z1850,Z1850⟩,⟨Z2668,Z6394,Z2668,Z2668⟩,⟨Z3620,(R Z7201 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,Z7496,(R u1 Z45 1)⟩,⟨Z1119,(R Z5019 u106 106),Z1119,Z1119⟩,⟨(R u56 Z2047 56),(R Z5824 u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2950 121),Z6688,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4403,(R Z7767 u28 28),(R u71 Z325 71)⟩,⟨Z1487,(R Z5302 u22 22),Z1487,Z1487⟩,⟨(R Z2318 u46 46),Z6026,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3204 126),Z6858,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z574,Z4704,Z574,Z574⟩,⟨Z1734,Z5531,Z1734,Z1734⟩,⟨Z2560,Z6224,Z2560,Z2560⟩,⟨Z3424,Z7054,Z3424,Z3424⟩⟩,⟨⟨Z762,(R Z4861 u106 106),Z762,Z762⟩,⟨Z1879,(R Z5667 u106 106),Z1879,Z1879⟩,⟨Z2706,Z6432,Z2706,Z2706⟩,⟨Z3671,(R Z7256 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3999 u32 32),Z7571,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5200 u22 22) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5853 u117 117),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4452 u32 32),Z7821,(R u1 Z398 1)⟩,⟨(R (R Z1577 u23 23) u32 32),(R Z5352 u90 90),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨(R u126 Z2382 126),Z6076,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3244,Z6889,Z3244,Z3244⟩⟩,⟨⟨Z623,Z4746,Z623,Z623⟩,⟨Z1765,(R Z5582 u117 117),Z1765,Z1765⟩,⟨Z2611,Z6276,Z2611,Z2611⟩,⟨Z3471,Z7102,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),(R Z4890 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z5696,Z1925,Z1925⟩,⟨(R u62 Z2777 62),(R Z6538 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3735,Z7284,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R Z7359 u28 28),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R Z4950 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1974,Z5745,Z1974,Z1974⟩,⟨(R (R Z2872 u117 117) u120 120),Z6604,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4198 u22 22),Z7626,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z1378 91),(R (R Z5245 u22 22) u32 32),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u43 Z2215 43),Z5962,(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6783 u28 28) u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z461,(R Z4562 u106 106),Z461,Z461⟩,⟨Z1633,(R Z5395 u90 90),Z1633,Z1633⟩,⟨Z2451,Z6144,Z2451,Z2451⟩,⟨Z3322,(R Z6932 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z684,(R Z4797 u90 90),Z684,Z684⟩,⟨Z1828,(R (R Z5616 u32 32) u106 106),Z1828,Z1828⟩,⟨Z2655,Z6356,Z2655,Z2655⟩,⟨Z3569,Z7172,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R (R Z7448 u28 28) u80 80),(R u65 Z32 65)⟩,⟨(R (R Z1047 u22 22) u23 23),(R Z4992 u106 106),(R (R Z1047 u22 22) u23 23),(R (R Z1047 u22 22) u23 23)⟩,⟨(R u71 Z2012 71),(R (R Z5775 u106 106) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2938 57),Z6652,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z293,(R Z4286 u90 90),(R Z7748 u28 28),Z293⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5285 u22 22),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2258 44),Z6000,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6817,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z541 u107 107),Z4666,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u65 Z1698 65),(R Z5513 u32 32),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6194 u28 28),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3384,Z7020,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R Z4837 u32 32),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1857,(R (R Z5649 u32 32) u117 117),Z1857,Z1857⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6409 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3637,Z7213,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R Z7528 u28 28),(R u65 Z65 65)⟩,⟨(R Z1125 u88 88),Z5045,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2061,Z5831,Z2061,Z2061⟩,⟨(R u121 Z2954 121),Z6710,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4416,Z7781,(R u71 Z329 71)⟩,⟨Z1497,(R (R Z5309 u22 22) u117 117),Z1497,Z1497⟩,⟨Z2323,Z6031,Z2323,Z2323⟩,⟨(R u126 Z3208 126),Z6867,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4716 u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1741,Z5559,Z1741,Z1741⟩,⟨Z2584,(R Z6236 u80 80),Z2584,Z2584⟩,⟨Z3430,Z7063,Z3430,Z3430⟩⟩,⟨⟨(R Z780 u8 8),(R Z4866 u106 106),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1894,Z5680,Z1894,Z1894⟩,⟨(R (R Z2718 u84 84) u120 120),Z6446,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3690,Z7263,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,(R Z4010 u106 106),(R Z7590 u28 28),Z141⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5206 u22 22) u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z5859 u117 117),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6748,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z410,(R Z4464 u32 32),Z7826,Z410⟩,⟨Z1581,(R Z5361 u90 90),Z1581,Z1581⟩,⟨(R u126 Z2394 126),Z6092,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3259,Z6894,Z3259,Z3259⟩⟩,⟨⟨Z632,(R Z4770 u22 22),Z632,Z632⟩,⟨Z1797,(R (R Z5588 u32 32) u106 106),Z1797,Z1797⟩,⟨Z2620,(R Z6296 u80 80),Z2620,Z2620⟩,⟨Z3501,(R Z7134 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z859,(R Z4899 u117 117),Z859,Z859⟩,⟨Z1937,(R Z5703 u117 117),Z1937,Z1937⟩,⟨(R u62 Z2789 62),(R Z6550 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3741,Z7291,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3808,Z7380,(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z976 20) 24),(R Z4975 u117 117),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R u7 Z1981 7),(R Z5761 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2876 u120 120),Z6626,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z247,(R Z4230 u22 22),(R Z7650 u28 28),Z247⟩,⟨(R u91 Z1386 91),(R Z5252 u22 22),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u44 (R u43 Z2246 43) 44),(R Z5972 u80 80),(R u44 (R u43 Z2246 43) 44),(R u44 (R u43 Z2246 43) 44)⟩,⟨Z3115,Z6794,Z3115,Z3115⟩⟩,⟨⟨Z477,(R Z4582 u106 106),Z477,Z477⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5402 u90 90),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u44 Z2459 44),Z6152,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3351,(R Z6941 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z699 u80 80),(R Z4816 u106 106),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u44 Z1833 44),(R (R Z5628 u32 32) u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2660,Z6372,Z2660,Z2660⟩,⟨Z3593,Z7183,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7469 u80 80),(R u1 Z36 1)⟩,⟨Z1060,Z5000,Z1060,Z1060⟩,⟨(R u71 Z2019 71),(R Z5781 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2942 57),Z6664,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4307 u90 90),(R Z7753 u28 28),(R u7 Z315 7)⟩,⟨Z1461,(R Z5291 u22 22),Z1461,Z1461⟩,⟨(R u44 Z2262 44),Z6008,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u126 Z3195 126),(R Z6840 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u44 Z550 44),Z4675,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u65 Z1704 65),(R Z5519 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z6204,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3390,(R Z7038 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),(R Z4845 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1866 u108 108),Z5656,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6416,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3645,Z7224,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,Z7539,(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),(R Z5052 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,(R Z5839 u117 117),Z2074,Z2074⟩,⟨(R u121 Z2958 121),Z6715,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4431 u32 32) u106 106),Z7798,(R u71 Z333 71)⟩,⟨(R u126 Z1535 126),(R Z5333 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,(R Z6044 u80 80),Z2336,Z2336⟩,⟨Z3229,Z6875,Z3229,Z3229⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4734 u22 22),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1754,Z5566,Z1754,Z1754⟩,⟨Z2590,(R Z6256 u28 28),Z2590,Z2590⟩,⟨Z3446,(R Z7069 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z811,Z4881,Z811,Z811⟩,⟨Z1899,Z5686,Z1899,Z1899⟩,⟨Z2735,Z6464,Z2735,Z2735⟩,⟨Z3710,Z7270,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z182,Z4042,(R Z7595 u28 28),Z182⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5227 u22 22),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),Z5868,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z6754 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4474 u106 106),Z7840,(R u65 Z422 65)⟩,⟨(R u91 Z1585 91),(R Z5371 u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2404,Z6104,Z2404,Z2404⟩,⟨(R u126 Z3291 126),Z6899,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z647,(R Z4776 u22 22),Z647,Z647⟩,⟨(R Z1816 u107 107),(R (R Z5594 u32 32) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2635,(R (R Z6312 u28 28) u80 80),Z2635,Z2635⟩,⟨Z3512,Z7147,Z3512,Z3512⟩⟩,⟨⟨Z909,(R (R Z4924 u22 22) u32 32),Z909,Z909⟩,⟨(R Z1950 u46 46),(R Z5711 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6564 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3762,(R Z7298 u80 80),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R Z7322 u28 28),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R (R Z4933 u22 22) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1963,Z5732,Z1963,Z1963⟩,⟨(R u56 Z2830 56),Z6580,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4058 u90 90),Z7613,(R Z191 u84 84)⟩,⟨(R u91 Z1369 91),(R (R Z5235 u22 22) u32 32),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u44 (R u43 Z2194 43) 44),Z5918,(R u44 (R u43 Z2194 43) 44),(R u44 (R u43 Z2194 43) 44)⟩,⟨(R u121 Z3045 121),Z6761,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4506,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1591 91),(R (R Z5377 u90 90) u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2430,Z6116,Z2430,Z2430⟩,⟨(R u126 Z3306 126),Z6916,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z653,(R Z4787 u90 90),Z653,Z653⟩,⟨Z1821,(R Z5606 u32 32),Z1821,Z1821⟩,⟨Z2645,(R Z6329 u80 80),Z2645,Z2645⟩,⟨Z3522,Z7161,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3829,Z7396,(R u65 Z25 65)⟩,⟨(R u20 Z986 20),(R Z4984 u32 32),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1992 7),(R Z5767 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 (R u24 Z2894 24) 56),Z6636,(R u56 (R u24 Z2894 24) 56),(R u56 (R u24 Z2894 24) 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R Z4245 u22 22),Z7686,(R (R Z271 u8 8) u22 22)⟩,⟨(R u91 Z1391 91),(R (R Z5264 u22 22) u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 (R u43 Z2251 43) 44),Z5982,(R u44 (R u43 Z2251 43) 44),(R u44 (R u43 Z2251 43) 44)⟩,⟨(R Z3123 u108 108),Z6801,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4643,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u1 Z1666 1),(R Z5410 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,Z6172,Z2482,Z2482⟩,⟨Z3372,(R Z6996 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z704 u80 80),(R Z4827 u32 32),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1845,(R (R Z5634 u32 32) u117 117),Z1845,Z1845⟩,⟨Z2665,Z6384,Z2665,Z2665⟩,⟨Z3610,(R Z7193 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R Z7486 u80 80),(R u1 Z41 1)⟩,⟨Z1108,(R Z5015 u106 106),Z1108,Z1108⟩,⟨Z2030,(R Z5819 u117 117),Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z6684,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4382 u106 106),(R Z7761 u28 28),(R u71 Z321 71)⟩,⟨(R Z1472 u30 30),(R Z5297 u22 22),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2310,Z6020,Z2310,Z2310⟩,⟨(R u126 Z3201 126),(R Z6846 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u44 Z559 44),Z4690,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1726,Z5526,Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z6214,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3417,Z7048,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z749 71),Z4853,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1871,(R Z5664 u106 106),Z1871,Z1871⟩,⟨Z2694,Z6426,Z2694,Z2694⟩,⟨Z3665,(R Z7252 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3986 u90 90),Z7559,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5196 u22 22) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),(R Z5848 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2963 121),(R Z6733 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R Z4448 u32 32),Z7810,Z387⟩,⟨Z1553,(R (R Z5345 u32 32) u90 90),Z1553,Z1553⟩,⟨Z2346,Z6068,Z2346,Z2346⟩,⟨(R Z3234 u64 64),(R Z6886 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z618,Z4743,Z618,Z618⟩,⟨(R Z1762 u106 106),(R Z5577 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2607,Z6271,Z2607,Z2607⟩,⟨Z3458,Z7082,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z845 65),Z4887,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1922 u117 117),Z5692,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2744,Z6488,Z2744,Z2744⟩,⟨Z3726,Z7277,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3786,Z7340,(R u1 Z11 1)⟩,⟨(R u91 Z954 91),(R Z4946 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1971,Z5741,Z1971,Z1971⟩,⟨Z2842,Z6596,Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4115,Z7622,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1375 91),(R (R Z5241 u22 22) u32 32),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u43 Z2200 43),Z5956,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6776,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z453,Z4546,Z453,Z453⟩,⟨(R u91 Z1597 91),(R Z5390 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2448 u107 107),(R Z6130 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3319,Z6925,Z3319,Z3319⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4793 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1825,(R (R Z5612 u32 32) u106 106),Z1825,Z1825⟩,⟨Z2649,(R Z6348 u80 80),Z2649,Z2649⟩,⟨Z3564,Z7166,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R (R Z7445 u28 28) u80 80),(R u65 Z29 65)⟩,⟨Z1041,(R Z4989 u32 32),Z1041,Z1041⟩,⟨(R u7 Z1997 7),(R Z5772 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2935 57),Z6646,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z290,(R (R Z4262 u32 32) u90 90),(R Z7743 u28 28),Z290⟩,⟨(R u91 Z1427 91),(R (R (R Z5273 u22 22) u106 106) u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2255 44),Z5994,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6811,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u91 Z522 91),Z4655,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u65 Z1692 65),(R Z5417 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6182,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3378,Z7009,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z713 7),(R Z4832 u32 32),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1851,(R (R Z5643 u32 32) u117 117),Z1851,Z1851⟩,⟨(R u20 Z2670 20),Z6398,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3632,Z7202,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,Z7499,(R u65 Z62 65)⟩,⟨Z1121,Z5034,Z1121,Z1121⟩,⟨(R Z2052 u8 8),Z5826,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2951 121),Z6702,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4408 u117 117),(R Z7768 u28 28),(R u71 Z326 71)⟩,⟨Z1490,(R (R Z5303 u22 22) u117 117),Z1490,Z1490⟩,⟨(R Z2319 u46 46),Z6028,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3205 126),Z6861,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z575,Z4707,Z575,Z575⟩,⟨Z1735,Z5540,Z1735,Z1735⟩,⟨Z2576,Z6226,Z2576,Z2576⟩,⟨Z3425,Z7055,Z3425,Z3425⟩⟩,⟨⟨Z765,(R Z4862 u106 106),Z765,Z765⟩,⟨Z1885,(R (R Z5668 u106 106) u117 117),Z1885,Z1885⟩,⟨(R (R Z2714 u84 84) u120 120),Z6440,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3675,Z7257,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4000 u32 32),Z7577,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1253 57),(R (R Z5201 u22 22) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2089 57),Z5855,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6741,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4453 u32 32) u117 117),Z7822,(R u1 Z401 1)⟩,⟨(R (R (R Z1578 u23 23) u27 27) u32 32),(R (R Z5353 u90 90) u106 106),(R (R (R Z1578 u23 23) u27 27) u32 32),(R (R (R Z1578 u23 23) u27 27) u32 32)⟩,⟨(R u126 Z2384 126),Z6080,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3247,(R Z6891 u28 28),Z3247,Z3247⟩⟩,⟨⟨Z625,(R Z4747 u117 117),Z625,Z625⟩,⟨(R u43 Z1773 43),(R Z5583 u117 117),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2612,Z6284,Z2612,Z2612⟩,⟨Z3472,Z7113,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z853 65),Z4892,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R Z5698 u117 117),Z1928,Z1928⟩,⟨(R u62 Z2780 62),(R Z6542 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3737,Z7285,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R Z7360 u28 28),(R u1 Z17 1)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z4966 u32 32),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨Z1975,(R Z5748 u117 117),Z1975,Z1975⟩,⟨(R (R Z2873 u117 117) u120 120),Z6610,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4214 u22 22) u106 106),Z7631,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z1379 91),(R (R Z5246 u22 22) u32 32),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 (R u43 Z2243 43) 44),Z5964,(R u44 (R u43 Z2243 43) 44),(R u44 (R u43 Z2243 43) 44)⟩,⟨Z3102,(R Z6786 u80 80),Z3102,Z3102⟩⟩,⟨⟨Z462,(R Z4564 u106 106),Z462,Z462⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5396 u90 90),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2452 u107 107),Z6148,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3328,(R (R Z6936 u28 28) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z685,(R Z4798 u90 90),Z685,Z685⟩,⟨(R u44 Z1829 44),(R Z5625 u32 32),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2656,(R Z6362 u28 28),Z2656,Z2656⟩,⟨Z3570,(R Z7173 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R (R Z7450 u28 28) u80 80),(R u65 Z33 65)⟩,⟨(R Z1049 u23 23),Z4994,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u71 Z2013 71),(R Z5777 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z6653,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,(R Z4288 u90 90),(R Z7749 u28 28),Z294⟩,⟨Z1447,(R Z5286 u22 22),Z1447,Z1447⟩,⟨(R u44 Z2259 44),Z6002,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6819 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z546,Z4667,Z546,Z546⟩,⟨(R u65 Z1700 65),(R Z5514 u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R Z6196 u28 28),Z2507,Z2507⟩,⟨Z3385,Z7021,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R Z4839 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1860,(R Z5652 u32 32),Z1860,Z1860⟩,⟨(R u20 Z2675 20),(R Z6410 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3641,(R Z7217 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R Z7529 u28 28),(R u65 Z66 65)⟩,⟨(R Z1126 u88 88),(R Z5047 u117 117),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2067,(R Z5833 u117 117),Z2067,Z2067⟩,⟨(R u121 Z2955 121),Z6712,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4422 u32 32),Z7782,(R u71 Z330 71)⟩,⟨Z1498,(R Z5312 u22 22),Z1498,Z1498⟩,⟨Z2325,Z6032,Z2325,Z2325⟩,⟨(R u126 Z3209 126),Z6868,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4718 u117 117),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1744,(R Z5562 u117 117),Z1744,Z1744⟩,⟨Z2585,Z6240,Z2585,Z2585⟩,⟨Z3441,Z7066,Z3441,Z3441⟩⟩,⟨⟨(R (R Z782 u8 8) u32 32),(R Z4867 u106 106),(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨Z1895,Z5681,Z1895,Z1895⟩,⟨Z2722,Z6448,Z2722,Z2722⟩,⟨Z3691,Z7264,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4022,(R Z7591 u28 28),(R u20 Z157 20)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5207 u22 22) u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2100 57),Z5862,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6749 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4466 u32 32),Z7831,(R u65 Z415 65)⟩,⟨Z1582,(R (R Z5363 u90 90) u106 106),Z1582,Z1582⟩,⟨Z2401,Z6098,Z2401,Z2401⟩,⟨Z3260,Z6895,Z3260,Z3260⟩⟩,⟨⟨Z635,(R (R Z4771 u22 22) u32 32),Z635,Z635⟩,⟨(R Z1813 u107 107),(R Z5591 u32 32),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2623,(R Z6300 u80 80),Z2623,Z2623⟩,⟨Z3503,(R Z7135 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z864,(R Z4900 u117 117),Z864,Z864⟩,⟨(R Z1945 u46 46),(R Z5704 u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 Z2815 126),(R Z6552 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3754,Z7292,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,Z7381,(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z977 20) 24),Z4977,(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R u7 Z1984 7),(R Z5762 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2877 u117 117),Z6628,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z265,(R Z4234 u22 22),Z7668,Z265⟩,⟨(R u91 Z1387 91),(R Z5256 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 (R u43 Z2247 43) 44),Z5974,(R u44 (R u43 Z2247 43) 44),(R u44 (R u43 Z2247 43) 44)⟩,⟨(R Z3118 u108 108),(R Z6796 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4583 u106 106),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5403 u90 90),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u44 Z2461 44),Z6162,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3352,Z6951,Z3352,Z3352⟩⟩,⟨⟨(R Z700 u80 80),Z4819,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1834,(R Z5630 u32 32),Z1834,Z1834⟩,⟨Z2661,Z6374,Z2661,Z2661⟩,⟨Z3595,Z7186,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R Z7472 u80 80),(R u1 Z37 1)⟩,⟨(R Z1072 u117 117),(R Z5002 u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2021 71),(R Z5782 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2943 57),Z6672,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z4308 u90 90),(R Z7756 u28 28),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨Z1464,(R Z5292 u22 22),Z1464,Z1464⟩,⟨(R u44 Z2268 44),Z6010,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨(R u126 Z3197 126),(R Z6841 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z551,(R Z4680 u117 117),Z551,Z551⟩,⟨Z1706,(R Z5520 u32 32),Z1706,Z1706⟩,⟨(R u57 Z2524 57),Z6206,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3405,Z7040,Z3405,Z3405⟩⟩,⟨⟨(R u71 Z742 71),Z4847,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1867,Z5657,Z1867,Z1867⟩,⟨(R u20 Z2681 20),Z6418,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3647,Z7233,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,Z7541,(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),(R Z5053 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u120 120),Z5841,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2959 121),(R Z6716 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4432 u32 32) u106 106),Z7800,(R u71 Z361 71)⟩,⟨(R u126 Z1536 126),(R Z5338 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2339,Z6048,Z2339,Z2339⟩,⟨Z3230,Z6876,Z3230,Z3230⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4738 u32 32),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1757,Z5567,Z1757,Z1757⟩,⟨Z2596,Z6260,Z2596,Z2596⟩,⟨Z3447,(R (R Z7072 u28 28) u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),Z4882,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,Z5687,Z1902,Z1902⟩,⟨Z2738,Z6468,Z2738,Z2738⟩,⟨Z3712,Z7271,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z185,Z4044,(R Z7596 u28 28),Z185⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5229 u22 22),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5871 u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6756,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4486,Z7842,(R u65 Z424 65)⟩,⟨(R u91 Z1586 91),(R Z5372 u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u43 Z2407 43),Z6108,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨(R u126 Z3293 126),Z6900,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z649,(R Z4777 u22 22),Z649,Z649⟩,⟨(R Z1817 u107 107),(R Z5596 u32 32),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2640,(R Z6316 u80 80),Z2640,Z2640⟩,⟨Z3515,Z7153,Z3515,Z3515⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4926 u22 22),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1951,(R (R Z5713 u106 106) u117 117),Z1951,Z1951⟩,⟨Z2825,(R Z6565 u28 28),Z2825,Z2825⟩,⟨Z3763,(R Z7299 u80 80),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,Z7325,(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4935 u22 22),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1965,Z5736,Z1965,Z1965⟩,⟨(R u56 Z2833 56),Z6582,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4082 u106 106),Z7615,(R Z192 u84 84)⟩,⟨(R u91 Z1370 91),(R (R (R Z5237 u22 22) u32 32) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u44 (R u43 Z2196 43) 44),Z5926,(R u44 (R u43 Z2196 43) 44),(R u44 (R u43 Z2196 43) 44)⟩,⟨(R u121 Z3046 121),Z6762,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,Z4508,Z436,Z436⟩,⟨(R u91 Z1592 91),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2431,Z6118,Z2431,Z2431⟩,⟨(R Z3315 u120 120),Z6918,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z654,(R Z4788 u90 90),Z654,Z654⟩,⟨Z1822,(R (R Z5609 u32 32) u106 106),Z1822,Z1822⟩,⟨Z2646,(R Z6332 u80 80),Z2646,Z2646⟩,⟨Z3524,Z7162,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R Z7398 u80 80),(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z989 20) 24),(R Z4985 u32 32),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨(R u7 Z1993 7),(R Z5768 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 (R u24 Z2897 24) 56),Z6641,(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩⟩,⟨⟨Z287,(R Z4246 u22 22),(R Z7736 u28 28),Z287⟩,⟨(R u91 Z1392 91),(R Z5266 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 (R u43 Z2252 43) 44),Z5984,(R u44 (R u43 Z2252 43) 44),(R u44 (R u43 Z2252 43) 44)⟩,⟨Z3124,Z6804,Z3124,Z3124⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4644,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u1 Z1672 1),(R Z5411 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2488,(R Z6176 u80 80),Z2488,Z2488⟩,⟨Z3373,(R Z6998 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z705,(R (R Z4828 u32 32) u106 106),Z705,Z705⟩,⟨Z1847,(R Z5636 u32 32),Z1847,Z1847⟩,⟨Z2666,Z6390,Z2666,Z2666⟩,⟨Z3611,(R Z7197 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R Z7491 u28 28),(R u1 Z42 1)⟩,⟨Z1109,(R Z5016 u106 106),Z1109,Z1109⟩,⟨(R u56 Z2042 56),Z5821,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2948 57),Z6685,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4393,(R Z7762 u28 28),(R u71 Z322 71)⟩,⟨Z1476,(R (R Z5299 u22 22) u117 117),Z1476,Z1476⟩,⟨Z2313,Z6022,Z2313,Z2313⟩,⟨(R u126 Z3202 126),(R Z6847 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4695 u117 117),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1729,(R Z5528 u117 117),Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6216,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3420,Z7051,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z751 71),Z4857,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1873,(R Z5665 u106 106),Z1873,Z1873⟩,⟨Z2695,Z6428,Z2695,Z2695⟩,⟨Z3668,(R Z7254 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3994,Z7560,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1177 u88 88),(R (R Z5197 u22 22) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2082 u120 120),(R Z5849 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2964 121),Z6734,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4450 u32 32),Z7816,(R u1 Z389 1)⟩,⟨Z1569,(R (R (R Z5348 u32 32) u90 90) u117 117),Z1569,Z1569⟩,⟨Z2347,Z6072,Z2347,Z2347⟩,⟨(R Z3235 u64 64),Z6887,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z620,Z4744,Z620,Z620⟩,⟨(R Z1763 u106 106),Z5579,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2608,Z6272,Z2608,Z2608⟩,⟨Z3469,Z7090,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z847 65),Z4888,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u117 117),Z5693,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2772,Z6492,Z2772,Z2772⟩,⟨Z3729,Z7278,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,Z7342,(R u1 Z12 1)⟩,⟨(R u91 Z958 91),(R Z4947 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1972,Z5742,Z1972,Z1972⟩,⟨Z2868,Z6600,Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4116,Z7624,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1376 91),(R (R Z5242 u22 22) u32 32),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u43 Z2206 43),Z5958,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6779 u80 80),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z456,Z4548,Z456,Z456⟩,⟨(R u91 Z1598 91),(R Z5391 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2449 u107 107),(R Z6132 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3320,Z6927,Z3320,Z3320⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4794 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u44 Z1826 44),(R (R (R Z5613 u32 32) u106 106) u117 117),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2651,Z6350,Z2651,Z2651⟩,⟨Z3566,Z7170,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3839,(R (R Z7446 u28 28) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z1044 u22 22) u23 23),(R Z4990 u32 32),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨(R u71 Z2007 71),(R Z5773 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2936 57),Z6648,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z291,(R (R Z4264 u32 32) u90 90),(R Z7745 u28 28),Z291⟩,⟨(R u91 Z1430 91),(R (R Z5275 u22 22) u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2256 44),Z5996,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6813,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4658 u117 117),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u65 Z1694 65),(R Z5509 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2504 u80 80),Z6184,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3380,Z7017,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4834 u32 32) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1854,(R Z5645 u32 32),Z1854,Z1854⟩,⟨(R u56 Z2671 56),Z6400,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3633,Z7207,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R Z7524 u28 28),(R u65 Z63 65)⟩,⟨(R Z1123 u88 88),Z5035,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2057,Z5827,Z2057,Z2057⟩,⟨(R u121 Z2952 121),Z6705,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4414,Z7777,(R u71 Z327 71)⟩,⟨Z1495,(R Z5306 u22 22),Z1495,Z1495⟩,⟨(R Z2320 u46 46),Z6029,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3206 126),Z6864,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z580,(R Z4714 u117 117),Z580,Z580⟩,⟨Z1736,(R Z5544 u106 106),Z1736,Z1736⟩,⟨Z2581,Z6228,Z2581,Z2581⟩,⟨Z3427,Z7060,Z3427,Z3427⟩⟩,⟨⟨Z771,(R Z4863 u106 106),Z771,Z771⟩,⟨Z1888,(R Z5670 u106 106),Z1888,Z1888⟩,⟨(R (R Z2715 u84 84) u120 120),Z6442,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3677,Z7258,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4002,(R Z7588 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1254 57),(R (R Z5202 u22 22) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5856,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6743,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4462 u32 32),Z7824,(R u1 Z404 1)⟩,⟨(R (R Z1579 u23 23) u27 27),(R Z5355 u90 90),(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨(R u126 Z2388 126),Z6081,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3257,Z6892,Z3257,Z3257⟩⟩,⟨⟨Z628,Z4749,Z628,Z628⟩,⟨Z1788,Z5586,Z1788,Z1788⟩,⟨Z2613,Z6288,Z2613,Z2613⟩,⟨Z3473,(R Z7130 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z854 65),Z4896,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z5700,Z1931,Z1931⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6544 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3738,Z7286,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,Z7364,(R u1 Z18 1)⟩,⟨(R u20 Z973 20),Z4968,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1976,(R Z5749 u117 117),Z1976,Z1976⟩,⟨(R (R Z2874 u117 117) u120 120),Z6620,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4216 u22 22) u106 106),(R Z7647 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z1381 91),(R (R Z5248 u22 22) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R u43 Z2244 43) 44),Z5968,(R u44 (R u43 Z2244 43) 44),(R u44 (R u43 Z2244 43) 44)⟩,⟨Z3104,(R Z6788 u80 80),Z3104,Z3104⟩⟩,⟨⟨Z464,(R Z4566 u106 106),Z464,Z464⟩,⟨(R Z1654 u88 88),(R (R Z5399 u90 90) u117 117),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2453 u107 107),Z6149,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3335,(R Z6938 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z695,(R Z4813 u32 32),Z695,Z695⟩,⟨Z1831,(R Z5626 u32 32),Z1831,Z1831⟩,⟨Z2657,(R Z6364 u28 28),Z2657,Z2657⟩,⟨Z3589,Z7179,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R (R Z7451 u28 28) u80 80),(R u65 Z34 65)⟩,⟨Z1051,Z4995,Z1051,Z1051⟩,⟨(R u71 Z2016 71),(R Z5778 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z6656,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z295,(R Z4295 u90 90),(R Z7751 u28 28),Z295⟩,⟨Z1458,(R (R Z5288 u22 22) u117 117),Z1458,Z1458⟩,⟨(R u44 Z2260 44),Z6004,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u62 Z3181 62),Z6824,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z547,Z4668,Z547,Z547⟩,⟨(R u65 Z1701 65),(R Z5516 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z6200,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3386,Z7028,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),Z4841,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1863,(R Z5653 u106 106),Z1863,Z1863⟩,⟨(R u56 Z2677 56),(R Z6411 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3642,Z7220,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R Z7530 u28 28),(R u65 Z67 65)⟩,⟨Z1127,Z5049,Z1127,Z1127⟩,⟨Z2069,(R Z5834 u117 117),Z2069,Z2069⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4429 u32 32) u106 106),Z7790,(R u71 Z331 71)⟩,⟨Z1499,(R Z5328 u90 90),Z1499,Z1499⟩,⟨Z2332,Z6036,Z2332,Z2332⟩,⟨(R u126 Z3210 126),Z6869,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4730,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1750,Z5564,Z1750,Z1750⟩,⟨Z2586,Z6244,Z2586,Z2586⟩,⟨Z3443,Z7067,Z3443,Z3443⟩⟩,⟨⟨(R (R Z783 u8 8) u32 32),Z4877,(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨Z1897,(R Z5683 u117 117),Z1897,Z1897⟩,⟨Z2729,(R Z6456 u28 28),Z2729,Z2729⟩,⟨Z3696,Z7265,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4026,(R Z7592 u28 28),(R u20 Z161 20)⟩,⟨(R u121 Z1279 121),(R (R Z5222 u22 22) u32 32),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),(R Z5864 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3018,Z6750,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),Z4469,Z7832,(R u65 Z418 65)⟩,⟨Z1583,(R Z5366 u90 90),Z1583,Z1583⟩,⟨(R u43 Z2402 43),Z6100,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3261,Z6896,Z3261,Z3261⟩⟩,⟨⟨Z644,(R Z4772 u22 22),Z644,Z644⟩,⟨Z1814,(R Z5592 u32 32),Z1814,Z1814⟩,⟨Z2632,(R Z6304 u80 80),Z2632,Z2632⟩,⟨Z3506,(R Z7136 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u20 Z879 20),Z4903,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1948 u46 46),Z5707,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u126 Z2816 126),(R Z6560 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3756,(R Z7293 u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,Z7382,(R u65 Z22 65)⟩,⟨(R u20 Z980 20),(R Z4979 u32 32),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1986 7),(R Z5763 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2884 56),Z6632,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z4235 u22 22),Z7671,(R (R Z268 u8 8) u22 22)⟩,⟨(R u91 Z1388 91),(R (R Z5258 u22 22) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 (R u43 Z2248 43) 44),Z5976,(R u44 (R u43 Z2248 43) 44),(R u44 (R u43 Z2248 43) 44)⟩,⟨Z3119,Z6797,Z3119,Z3119⟩⟩,⟨⟨(R Z488 u106 106),(R Z4584 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5404 u90 90) u117 117),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2463,Z6164,Z2463,Z2463⟩,⟨Z3353,(R Z6961 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z701 u80 80),(R Z4822 u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u44 Z1835 44),(R Z5631 u32 32),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2662,Z6378,Z2662,Z2662⟩,⟨Z3596,Z7187,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R Z7473 u80 80),(R u1 Z38 1)⟩,⟨(R Z1073 u117 117),Z5010,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2022 71),(R (R Z5784 u106 106) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2944 57),Z6677,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4310 u90 90),(R Z7757 u28 28),(R u71 Z318 71)⟩,⟨(R Z1469 u30 30),(R Z5293 u22 22),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2295,Z6012,Z2295,Z2295⟩,⟨(R u126 Z3198 126),(R Z6842 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u44 Z553 44),Z4686,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1712,(R Z5522 u106 106),Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z6208,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3412,(R Z7043 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),Z4848,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1868 u108 108),Z5658,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2683 56),Z6420,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3651,Z7236,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,Z7547,(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),Z5056,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2078,(R Z5843 u117 117),Z2078,Z2078⟩,⟨(R u121 Z2960 121),Z6726,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4442 u32 32),Z7801,(R u71 Z364 71)⟩,⟨(R u126 Z1541 126),(R (R Z5340 u32 32) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2342,Z6050,Z2342,Z2342⟩,⟨Z3231,Z6882,Z3231,Z3231⟩⟩,⟨⟨Z599,Z4739,Z599,Z599⟩,⟨(R Z1759 u106 106),Z5570,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2599,Z6264,Z2599,Z2599⟩,⟨Z3451,(R Z7074 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z823 1),Z4883,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,Z5688,Z1919,Z1919⟩,⟨Z2740,Z6472,Z2740,Z2740⟩,⟨Z3713,Z7273,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4046,Z7605,(R Z188 u84 84)⟩,⟨(R Z1312 u28 28),(R (R Z5231 u22 22) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2151 44),Z5874,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u57 Z3029 57),Z6757,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4487,Z7846,(R u65 Z427 65)⟩,⟨Z1588,(R (R Z5374 u90 90) u106 106),Z1588,Z1588⟩,⟨(R u43 Z2413 43),(R Z6110 u80 80),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨(R u126 Z3294 126),Z6910,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z650,(R Z4778 u22 22),Z650,Z650⟩,⟨Z1818,(R Z5597 u32 32),Z1818,Z1818⟩,⟨Z2642,(R Z6320 u80 80),Z2642,Z2642⟩,⟨Z3517,Z7156,Z3517,Z3517⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4927 u22 22) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1954,(R Z5715 u106 106),Z1954,Z1954⟩,⟨(R u56 Z2826 56),(R Z6566 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3775,(R Z7300 u80 80),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36854 ok36854)
