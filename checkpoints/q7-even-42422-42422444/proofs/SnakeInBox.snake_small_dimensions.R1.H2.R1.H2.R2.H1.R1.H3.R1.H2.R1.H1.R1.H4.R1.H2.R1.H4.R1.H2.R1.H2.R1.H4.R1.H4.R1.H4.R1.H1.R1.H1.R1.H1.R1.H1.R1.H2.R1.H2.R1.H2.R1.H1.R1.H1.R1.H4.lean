import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s34686 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126455380754443) (lf 891802896105521172) (lf 90117)) (node (lf 8486322024707295297670) (lf 1116987276057837596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448519) (lf 918834385179476022) (lf 14027448519) (lf 14027448519)) (node (lf 2056403) (lf 136347898544234) (lf 2056403) (lf 2056403))) (node (node (lf 112711552966797) (lf 112155823800331) (lf 8781623039076013375510) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 85769021194268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 981886981804605498) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 1130507970409906202) (lf 3219847) (lf 3219847))) (node (node (lf 10256777044239291965458) (lf 105563585478680) (lf 122058140074078) (lf 10256777044239291965458)) (node (lf 1153027620231151776) (lf 918844286689706056) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1008928926708908190) (lf 109958277005384) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162439) (lf 1130517867088445482) (lf 3162439) (lf 3162439))) (node (node (lf 2214846487) (lf 12885770264) (lf 1071984267817238596) (lf 2214846487)) (node (lf 128106595147973) (lf 12885770292) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608413863) (lf 1026940568519524436) (lf 128108608413863) (lf 128108608413863)) (node (lf 3187075) (lf 747678911399362572) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 9329000500) (lf 999900282278887444) (lf 1335431)) (node (lf 130303739125901) (lf 7379517370382741323804) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858317001) (lf 8412697182392592056374) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798679) (lf 1130491477332590612) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695883) (lf 136348502523988) (lf 972878684917268506) (lf 1695883)) (node (lf 1414164371814629418) (lf 9150593952646429409308) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16644833497) (lf 112163071639628) (lf 16644833497) (lf 16644833497)) (node (lf 3211535) (lf 1130512368859136032) (lf 3211535) (lf 3211535))) (node (node (lf 5972959257) (lf 11543412760) (lf 127558248349790) (lf 5972959257)) (node (lf 14161633475) (lf 119858310889556) (lf 14161633475) (lf 14161633475)) (node (lf 141302345441489) (lf 9150593976835685220424) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408215) (lf 138004682702958) (lf 3408215) (lf 3408215))) (node (node (lf 12819095703) (lf 1117004865827602456) (lf 12819095703) (lf 12819095703)) (node (lf 58829979607107) (lf 1117004865827602484) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355080093924) (lf 126452293746772) (lf 136355080093924) (lf 136355080093924)) (node (lf 100064618266648) (lf 828747003226963980) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 10000375941) (lf 102260219002891) (lf 7305604289999667413014) (lf 10000375941)) (node (lf 1466419) (lf 918839887569453084) (lf 1466419) (lf 1466419)) (node (lf 5704933443) (lf 981890284366020666) (lf 5704933443) (lf 5704933443)) (node (lf 141303956185305) (lf 1130525562193559572) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5570207763) (lf 119853881704459) (lf 936849888300892192) (lf 5570207763)) (node (lf 12953559213) (lf 11543593012) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967331868826) (lf 125357211287638) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244315) (lf 134704671260760) (lf 3244315) (lf 3244315))) (node (node (lf 120409073868947) (lf 123151745187864) (lf 909835988728627270) (lf 120409073868947)) (node (lf 1026932878649893058) (lf 1117012565899018330) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369789603) (lf 1117004865827668044) (lf 15369789603) (lf 15369789603)) (node (lf 3391845) (lf 1130514570432561222) (lf 3391845) (lf 3391845))) (node (node (lf 123708011454609) (lf 8456421400) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535388921869) (lf 1008926169741606964) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960551) (lf 1117019159478976598) (lf 7449960551) (lf 7449960551)) (node (lf 126452897726488) (lf 891813890684928012) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 1155211) (lf 126456723202150) (lf 127554490122262) (lf 1155211)) (node (lf 1396180759832092722) (lf 900805694495195164) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 52232641470535) (lf 8265060181606887161914) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105533) (lf 1103490770423824406) (lf 2105533) (lf 2105533))) (node (node (lf 46732801187861) (lf 125352782102539) (lf 114361558663248) (lf 46732801187861)) (node (lf 105015911309471) (lf 102266124812346) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701915) (lf 1117019164310962278) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 138002266636362) (lf 3359031) (lf 3359031))) (node (node (lf 88521223397517) (lf 102260219002904) (lf 130857454469230) (lf 88521223397517)) (node (lf 1035937878814244998) (lf 100061329932340) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003056068993060733092) (lf 9150611993433217990732) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408241) (lf 134705745363024) (lf 3408241) (lf 3408241))) (node (node (lf 8338730055520019054755) (lf 126452293746712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 936861435992506508) (lf 837769594705231926) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 24696963152) (lf 8486529217773582450784) (lf 24696963152) (lf 24696963152)) (node (lf 85771235786780) (lf 7010438369321756573716) (lf 85771235786780) (lf 85771235786780))))) (node (node (node (node (lf 548875) (lf 136350985707640) (lf 101166211039252) (lf 548875)) (node (lf 1342130966965346314) (lf 105563585675292) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 14966972619) (lf 918834387998048310) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 1130491476795719692) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980976582794) (lf 1026932871938015243) (lf 828750302701420570) (lf 7527046286980976582794)) (node (lf 9076653869361651826838) (lf 1026906483659030556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 1026922978078392378) (lf 48933972287513) (lf 48933972287513)) (node (lf 3383707) (lf 1130517866014703642) (lf 3383707) (lf 3383707))) (node (node (lf 100065692762246) (lf 85767678558232) (lf 891820489499525188) (lf 100065692762246)) (node (lf 4765294659) (lf 1008916279237279816) (lf 4765294659) (lf 4765294659)) (node (lf 6510338129) (lf 1008916274136924232) (lf 6510338129) (lf 6510338129)) (node (lf 3342663) (lf 138001461477438) (lf 3342663) (lf 3342663))) (node (node (lf 4228112411) (lf 109956800512024) (lf 1044953874094030918) (lf 4228112411)) (node (lf 119311039013061) (lf 109956934729780) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407143297191) (lf 119855223881812) (lf 131407143297191) (lf 131407143297191)) (node (lf 3383707) (lf 7231790286609372577804) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 8456142859) (lf 1044939577087213588) (lf 1597579)) (node (lf 1062952877763674276) (lf 8043600157037493141532) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724066449) (lf 9150593966940080570422) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130743) (lf 1130496974890811412) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433759) (lf 8456405003) (lf 8781623041275036631066) (lf 1433759)) (node (lf 105015911276715) (lf 1026906485403975708) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 1035940077366984780) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 138004279853088) (lf 3326223) (lf 3326223))) (node (node (lf 50031738707987) (lf 125355869110296) (lf 882809992917844030) (lf 50031738707987)) (node (lf 55530505183301) (lf 11543593044) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564909264) (lf 1026930674659786824) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227993) (lf 1130517868430622782) (lf 3227993) (lf 3227993))) (node (node (lf 1318945) (lf 123151745450008) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 123151745450036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080077512) (lf 1026940568519524438) (lf 136355080077512) (lf 136355080077512)) (node (lf 12886007832) (lf 7305631306099873546252) (lf 12886007832) (lf 12886007832)))) (node (node (node (lf 13221666949) (lf 102261695397899) (lf 7969714098252183502870) (lf 13221666949)) (node (lf 3959873587) (lf 1008911880117026844) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1116998273187381306) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812360920) (lf 1130534358286712852) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013707411) (lf 1026943869671735392) (lf 1044942876427452448) (lf 12013707411)) (node (lf 69823216705591) (lf 918834391085056054) (lf 69823216705591) (lf 69823216705591)) (node (lf 794715) (lf 12885934166) (lf 794715) (lf 794715)) (node (lf 3244321) (lf 138004682539118) (lf 3244321) (lf 3244321))) (node (node (lf 8043618171440365453450) (lf 136347495333912) (lf 127556637884486) (lf 8043618171440365453450)) (node (lf 1026932878448541828) (lf 1117015864433901664) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 195719848542276) (lf 8265123241897275113548) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359079) (lf 1130522267014070342) (lf 3359079) (lf 3359079))) (node (node (lf 1008911880453079184) (lf 1117012562409111576) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535388872717) (lf 1026943867054456884) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 8412724223781565628506) (lf 7449927759) (lf 7449927759)) (node (lf 94568469200907) (lf 1071957875780075532) (lf 94568469200907) (lf 94568469200907)))) (node (node (node (lf 1155085) (lf 136352327729163) (lf 936849887629803542) (lf 1155085)) (node (lf 101717107957927) (lf 8043699236229295472668) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511405016791359471638) (lf 981886979388637242) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153058959936815292) (lf 1130517865746268182) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 85771907383428) (lf 126452293746699) (lf 127556503502916) (lf 85771907383428)) (node (lf 864796144030826654) (lf 1116994973712973882) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364451407) (lf 136352327778424) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391803) (lf 138003206160472) (lf 3391803) (lf 3391803))) (node (node (lf 103914386186381) (lf 1035930175722176536) (lf 8191246185913173721150) (lf 103914386186381)) (node (lf 44535120453701) (lf 900822184887795764) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808365639) (lf 1035940072937799756) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359091) (lf 1103503968992739416) (lf 3359091) (lf 3359091))) (node (node (lf 125355869642914) (lf 819749700650844188) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695823) (lf 981890284097585206) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 9150621011627589025888) (lf 679987) (lf 679987)) (node (lf 1116978477548142603) (lf 738675011216424980) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 9518817198302440800260) (lf 12885327883) (lf 999890386674237460) (lf 9518817198302440800260)) (node (lf 102816082649251) (lf 85767678754844) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 100062672355382) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1130507969470382092) (lf 2023543) (lf 2023543))) (node (node (lf 148439304486922) (lf 112158642372619) (lf 7305676349792728727578) (lf 148439304486922)) (node (lf 136352328261814) (lf 8265123215508996046876) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769369) (lf 109964048384072) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 1130534358689366042) (lf 3260681) (lf 3260681))) (node (node (lf 1677910037) (lf 85769020735512) (lf 936857585284939846) (lf 1677910037)) (node (lf 6644392003) (lf 109962706534472) (lf 6644392003) (lf 6644392003)) (node (lf 6510223393) (lf 1117002666804428872) (lf 6510223393) (lf 6510223393)) (node (lf 3342667) (lf 138002266783818) (lf 3342667) (lf 3342667))) (node (node (lf 6375858207) (lf 1035937872303685656) (lf 8781623067663315697738) (lf 6375858207)) (node (lf 8560262142083443769540) (lf 109958276907060) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8781695141208057757862) (lf 1117015860944044116) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506559) (lf 7969660049559096819724) (lf 3506559) (lf 3506559)))) (node (node (node (lf 7158066364012550996100) (lf 100064886947894) (lf 1044943975133790228) (lf 7158066364012550996100)) (node (lf 1062952877763625100) (lf 7527109337371195686940) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8265082710607389065360) (lf 9150620988537844842550) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 206716307161176) (lf 1130507970007253012) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805715085) (lf 126450683002891) (lf 101166211137568) (lf 10805715085)) (node (lf 9224227824150620029098) (lf 100067101294644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905995) (lf 119859653066836) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162391) (lf 138000119136298) (lf 3162391) (lf 3162391))) (node (node (lf 87421711769747) (lf 11543756824) (lf 1071961177267748926) (lf 87421711769747)) (node (lf 97926681079912863791333380) (lf 123156845822038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214162190496) (lf 1117002666804592712) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3211615) (lf 1103490773510832196) (lf 3211615) (lf 3211615))) (node (node (lf 1297089471455674396) (lf 136347495596056) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 8043708269824413548682) (lf 136347495596084) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545429098538) (lf 1035951066443415638) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 112159246352408) (lf 999890386137366540) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 1630343) (lf 109964048818248) (lf 972867689532555286) (lf 1630343)) (node (lf 12550824099) (lf 1116998271174115356) (lf 12550824099) (lf 12550824099)) (node (lf 5973385237) (lf 900822185827434554) (lf 5973385237) (lf 5973385237)) (node (lf 9445854496202495295672) (lf 137999716368406) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14161207443) (lf 123152416636939) (lf 12349391012) (lf 14161207443)) (node (lf 1432213954964701214) (lf 1008906383632629814) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 794709) (lf 119859653197914) (lf 794709) (lf 794709)) (node (lf 3195179) (lf 16845832358) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 900819985864507416) (lf 1071967774337515594) (lf 18143888236557)) (node (lf 12027664488512367419458) (lf 126455380787302) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 128108474425541) (lf 9150566957436944203852) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359083) (lf 138004280164422) (lf 3359083) (lf 3359083))) (node (node (lf 11476967587) (lf 123152416636952) (lf 11476967587) (lf 11476967587)) (node (lf 130305886871749) (lf 1117018059967332404) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503584176538450182222) (lf 1026940568922259546) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 819740903148535836) (lf 8781541968785162420236) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 1207006483456303114) (lf 109960223162440) (lf 7305766419586253045782) (lf 1207006483456303114)) (node (lf 101717107859607) (lf 918820093004709916) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 1116994970223018042) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563509310) (lf 134705744887830) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 85771907383428) (lf 9060728938) (lf 130857454305390) (lf 85771907383428)) (node (lf 106115691389089) (lf 12886310998) (lf 106115691389089) (lf 106115691389089)) (node (lf 105784551419033653416149022) (lf 918844282260521032) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244351) (lf 16846225574) (lf 3244351) (lf 3244351))) (node (node (lf 103914386137229) (lf 109964048269336) (lf 1044943978355015748) (lf 103914386137229)) (node (lf 5436416071) (lf 102263037575220) (lf 5436416071) (lf 5436416071)) (node (lf 1612353545167495238) (lf 119852807929940) (lf 1612353545167495238) (lf 1612353545167495238)) (node (lf 3539315) (lf 138004280361054) (lf 3539315) (lf 3539315))) (node (node (lf 125355869642884) (lf 918828892453175324) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 105565331111990) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 1035953265735155812) (lf 2007267) (lf 2007267)) (node (lf 100067101294603) (lf 738678309751357460) (lf 100067101294603) (lf 100067101294603))))) (node (node (node (node (lf 1335429) (lf 5637570571) (lf 882806691967041556) (lf 1335429)) (node (lf 837764100167843978) (lf 1035913683047710748) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436448841) (lf 1035927976699150390) (lf 5436448841) (lf 5436448841)) (node (lf 8121147447) (lf 1130534357749841932) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 123154362794068) (lf 8781415875692177211418) (lf 1433745)) (node (lf 16644571321) (lf 981870489130188828) (lf 16644571321) (lf 16644571321)) (node (lf 103972048137830297449857048) (lf 109964048547912) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3244301) (lf 1130496975696117792) (lf 3244301) (lf 3244301))) (node (node (lf 5972893719) (lf 102266124582936) (lf 127557308825680) (lf 5972893719)) (node (lf 15235326147) (lf 112161729626188) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 981894677043822664) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342673) (lf 138003608961118) (lf 3342673) (lf 3342673))) (node (node (lf 14966595743) (lf 112155823800344) (lf 8781650092559614853200) (lf 14966595743)) (node (lf 1044953874766045382) (lf 112155958018100) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136904835916005) (lf 1117018059967332436) (lf 136904835916005) (lf 136904835916005)) (node (lf 11543830552) (lf 747680010911006732) (lf 11543830552) (lf 11543830552)))) (node (node (node (lf 565253) (lf 1116992771199516683) (lf 8781623037976501747732) (lf 565253)) (node (lf 12819226791) (lf 8412553052910864777244) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229187940496) (lf 900825491073204282) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956300009) (lf 1103496267847827476) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1204243) (lf 8456421387) (lf 7453250305681208459296) (lf 1204243)) (node (lf 9224227823600260169882) (lf 112161729380404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 12885770324) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 134703329083460) (lf 3293463) (lf 3293463))) (node (node (lf 120407060603027) (lf 112155286732824) (lf 972885284000301124) (lf 120407060603027)) (node (lf 125907840344261) (lf 136350985551958) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 1008918473160163404) (lf 7181492323) (lf 7181492323)) (node (lf 3342687) (lf 1130522266879852612) (lf 3342687) (lf 3342687))) (node (node (lf 123708011454623) (lf 125351037157400) (lf 123708011454623) (lf 123708011454623)) (node (lf 981897982089117834) (lf 125351037157428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676909) (lf 125351439925334) (lf 15906676909) (lf 15906676909)) (node (lf 9060401176) (lf 7453250294686092181516) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 106507) (lf 12886007894) (lf 891803995751366678) (lf 106507)) (node (lf 169328347856916) (lf 900805693153017884) (lf 169328347856916) (lf 169328347856916)) (node (lf 48934106587159) (lf 900822187169611834) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056429) (lf 138001058545686) (lf 2056429) (lf 2056429))) (node (node (lf 1220629) (lf 125351439925259) (lf 15570616484) (lf 1220629)) (node (lf 106115691405471) (lf 105565599924282) (lf 106115691405471) (lf 106115691405471)) (node (lf 696349) (lf 125357211336804) (lf 696349) (lf 696349)) (node (lf 3424565) (lf 138001863983172) (lf 3424565) (lf 3424565))) (node (node (lf 2214830101) (lf 100062672109592) (lf 1071971072872398928) (lf 2214830101)) (node (lf 127007083520195) (lf 136350985601144) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108474179749) (lf 1008918473831350348) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539307) (lf 1130522267282505802) (lf 3539307) (lf 3539307))) (node (node (lf 12013854883) (lf 1117018059967332376) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 8456585268) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040706222) (lf 1035947769519194202) (lf 16040706222) (lf 16040706222)) (node (lf 900805696441352220) (lf 738672812193136660) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 112711552868493) (lf 109960491614280) (lf 8191246163922941165590) (lf 112711552868493)) (node (lf 105015642841239) (lf 981870486714220572) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348761) (lf 102263037804602) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248821441) (lf 137999716401178) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447000599) (lf 94568469200920) (lf 108864000540742) (lf 47832447000599)) (node (lf 141300197695649) (lf 126456723505254) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025195679) (lf 981894675970031688) (lf 123710025195679) (lf 123710025195679)) (node (lf 3547567) (lf 1130507971483648042) (lf 3547567) (lf 3547567))) (node (node (lf 846763051944411276) (lf 119859653066776) (lf 8191327254005001420868) (lf 846763051944411276)) (node (lf 5973286981) (lf 12885606452) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777095) (lf 7114244180) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424633) (lf 5534689831825006821388) (lf 3424633) (lf 3424633))) (node (node (lf 819750800901554310) (lf 1008900885000749084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989319) (lf 8043681236124437119030) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 125352782151780) (lf 2023651) (lf 2023651)) (node (lf 11543830612) (lf 1044923084412551188) (lf 11543830612) (lf 11543830612)))))) (node (node (node (node (node (lf 155653) (lf 11543592971) (lf 936838892379308052) (lf 155653)) (node (lf 1400875) (lf 94568470003740) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 8265060179407863906358) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 1103463281961631756) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 112155958018059) (lf 1044957169407737878) (lf 6346382602072256233604)) (node (lf 9076653869361651925158) (lf 1116978477548601372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 8412724206189379584058) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 1130511268944838682) (lf 3252619) (lf 3252619))) (node (node (lf 100615985488019) (lf 900805692213133336) (lf 15570763942) (lf 100615985488019)) (node (lf 1153027620231119008) (lf 109962706190408) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123160269275294) (lf 1117002666804412488) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211591) (lf 1130525563669954602) (lf 3211591) (lf 3211591))) (node (node (lf 4228128799) (lf 136352327729176) (lf 7969930297422576746566) (lf 4228128799)) (node (lf 119311039013063) (lf 12885934132) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407143526599) (lf 1035947767908483156) (lf 131407143526599) (lf 131407143526599)) (node (lf 3219847) (lf 6272559594774731063308) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 136348502523956) (lf 127555698065428) (lf 1597575)) (node (lf 103915460010125) (lf 7527091322972686172188) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 981884781439172662) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 137999716352020) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 136347495596043) (lf 127555698114586) (lf 1302663)) (node (lf 1414164371814629402) (lf 1008892086894460956) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16644776136) (lf 981896881838440524) (lf 16644776136) (lf 16644776136)) (node (lf 3244303) (lf 1130514567882424352) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 11543429144) (lf 130857454321774) (lf 1269787)) (node (lf 15235375299) (lf 123156845822036) (lf 15235375299) (lf 15235375299)) (node (lf 123709622460577) (lf 1008916276150272072) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424599) (lf 1130512370872401982) (lf 3424599) (lf 3424599))) (node (node (lf 14966579351) (lf 112158642372632) (lf 14966579351) (lf 14966579351)) (node (lf 99739700883462732043010058) (lf 112158642372660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108541542600) (lf 136347495776340) (lf 128108541542600) (lf 128108541542600)) (node (lf 102263641554968) (lf 7305604284502109274124) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 11074117765) (lf 102263910203450) (lf 738678309885575190) (lf 11074117765)) (node (lf 3691421747) (lf 105563585937436) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 1026926280639807546) (lf 6107619411) (lf 6107619411)) (node (lf 141303956185273) (lf 134705744871444) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812127763) (lf 1117012562409111563) (lf 972878685319921696) (lf 1812127763)) (node (lf 12953559197) (lf 136350985551924) (lf 12953559197) (lf 12953559197)) (node (lf 1126021967331803290) (lf 126456722931798) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326235) (lf 138003608797278) (lf 3326235) (lf 3326235))) (node (node (lf 6862900449933387776138) (lf 125351036878872) (lf 936857586492899398) (lf 6862900449933387776138)) (node (lf 918844288368394372) (lf 119858311184474) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15504007363) (lf 112158642438220) (lf 15504007363) (lf 15504007363)) (node (lf 3424613) (lf 1103496271203270726) (lf 3424613) (lf 3424613))) (node (node (lf 864779649745649808) (lf 1008926169741606936) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5167996997) (lf 1026940568519524404) (lf 5167996997) (lf 5167996997)) (node (lf 8523735147) (lf 126452293746774) (lf 8523735147) (lf 8523735147)) (node (lf 9060565016) (lf 936849886958714892) (lf 9060565016) (lf 9060565016)))) (node (node (node (lf 1269899) (lf 126456722931723) (lf 855785094336987158) (lf 1269899)) (node (lf 11437512784544503578646) (lf 9150485866255372320796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641372183) (lf 8412634134196832010298) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 1130512368188047382) (lf 2007277) (lf 2007277))) (node (node (lf 83417800140907063963435012) (lf 126450951569419) (lf 118759605174360) (lf 83417800140907063963435012)) (node (lf 864796144299327662) (lf 981886984891613242) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825498701911) (lf 126456723128422) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408183) (lf 134704134406224) (lf 3408183) (lf 3408183))) (node (node (lf 103914654638235) (lf 102260353220632) (lf 7969876249829001691198) (lf 103914654638235)) (node (lf 1035941177416278150) (lf 981884780365135924) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9003074083391570215076) (lf 1026932873683042380) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3441009) (lf 138004280246352) (lf 3441009) (lf 3441009))) (node (node (lf 125905692565667) (lf 136347495776280) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062963875027697804) (lf 900825490804768822) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974947) (lf 1026943867457142880) (lf 974947) (lf 974947)) (node (lf 85771235803164) (lf 7969669061156398088212) (lf 85771235803164) (lf 85771235803164))))) (node (node (node (node (lf 286739) (lf 102263641554996) (lf 891803995617148948) (lf 286739)) (node (lf 10994736881380117200906) (lf 900805692213329948) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040714443) (lf 981884780365381686) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 134701315620876) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046286980775231620) (lf 1035940071326973963) (lf 7305631313796454940698) (lf 7527046286980775231620)) (node (lf 9076653868811560468630) (lf 1035913683047989276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 9150620990736868098106) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 1130522264061280282) (lf 3178761) (lf 3178761))) (node (node (lf 100066162565254) (lf 981870486713761816) (lf 936856485773312068) (lf 100066162565254)) (node (lf 5033730115) (lf 1026930677746794568) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 1026930672914841672) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162443) (lf 134703329247300) (lf 3162443) (lf 3162443))) (node (node (lf 6375596059) (lf 109956934729752) (lf 8781623065464292442182) (lf 6375596059)) (node (lf 128107132035269) (lf 981894675969933364) (lf 128107132035269) (lf 128107132035269)) (node (lf 135805189808295) (lf 1026943867054456916) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408255) (lf 7305577262904345001996) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1335443) (lf 105565331185718) (lf 7674728321559367811092) (lf 1335443)) (node (lf 1062944631225090188) (lf 8264961085922410414108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556881) (lf 1008906380545622070) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 134702523645972) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695903) (lf 119855827861590) (lf 91270472269856) (lf 1695903)) (node (lf 105015911276699) (lf 9150620974244193681436) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087627) (lf 1117004870659801164) (lf 6376087627) (lf 6376087627)) (node (lf 3178773) (lf 1130534359092019232) (lf 3178773) (lf 3178773))) (node (node (lf 85231410240267290920763402) (lf 126455380754456) (lf 891817192172601406) (lf 85231410240267290920763402)) (node (lf 55531042054213) (lf 136350985551956) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976446263456) (lf 1035937872572366920) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277145) (lf 1130525565012131902) (lf 3277145) (lf 3277145))) (node (node (lf 1297054836638056472) (lf 125351037141016) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 120410416455883) (lf 125351037141044) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 1035947767908483158) (lf 61030076604459) (lf 61030076604459)) (node (lf 12885098507) (lf 909817294078165004) (lf 12885098507) (lf 12885098507)))) (node (node (node (lf 13221798021) (lf 1116994970222805003) (lf 1044923084546768918) (lf 13221798021)) (node (lf 12550856883) (lf 1026926278626541596) (lf 12550856883) (lf 12550856883)) (node (lf 119860928987282) (lf 105565599547450) (lf 119860928987282) (lf 119860928987282)) (node (lf 9445854497302812360888) (lf 1130488178931875862) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161191059) (lf 1035951068658057312) (lf 7969885240535582031904) (lf 14161191059)) (node (lf 69823216705567) (lf 100067101540406) (lf 69823216705567) (lf 69823216705567)) (node (lf 745557) (lf 1008926176184107098) (lf 745557) (lf 745557)) (node (lf 3277089) (lf 134701584269354) (lf 3277089) (lf 3277089))) (node (node (lf 8043618172539877081226) (lf 8456142872) (lf 1071965575314260038) (lf 8043618172539877081226)) (node (lf 1026932878649892996) (lf 123156846067808) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 23891583074) (lf 8412697194487219961932) (lf 23891583074) (lf 23891583074)) (node (lf 3408231) (lf 1103503967784779846) (lf 3408231) (lf 3408231))) (node (node (lf 1008911880453062800) (lf 119855223881752) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5167947789) (lf 123152416636980) (lf 5167947789) (lf 5167947789)) (node (lf 8523735119) (lf 1008926170412744794) (lf 8523735119) (lf 8523735119)) (node (lf 85770967089180) (lf 7305766414088694906892) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1206980094170578948) (lf 12886007934) (lf 972878684648833046) (lf 1206980094170578948)) (node (lf 105015777091751) (lf 8265060165114212745244) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1008908577555513402) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 1103500666028621846) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85771907383428) (lf 136348502524010) (lf 127556637720646) (lf 85771907383428)) (node (lf 860289795624386718) (lf 109964049088584) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825364418639) (lf 918844280784126024) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440955) (lf 134705073930334) (lf 3440955) (lf 3440955))) (node (node (lf 88521223348365) (lf 102261695397912) (lf 8191327250706466537534) (lf 88521223348365)) (node (lf 48933166964805) (lf 102260219002932) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219142) (lf 1117004865827848268) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391859) (lf 134705745428568) (lf 3391859) (lf 3391859))) (node (node (lf 1026915284114751620) (lf 837764099160358940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 1035933479626129462) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 1035951068054077536) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 85770362912779) (lf 828747003763834900) (lf 85770362912779) (lf 85770362912779))))) (node (node (node (node (lf 1106053) (lf 109960223064116) (lf 127554490105876) (lf 1106053)) (node (lf 6862972516324592599178) (lf 981870486713958428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297862) (lf 1116992771199762486) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523817079) (lf 1130512367516958732) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187979) (lf 9060401236) (lf 7453250302382673575962) (lf 1187979)) (node (lf 136352328261814) (lf 8412697168098940895260) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426767385) (lf 981894682815184968) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 137999716450336) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346069) (lf 1116978477548142616) (lf 972886382303969350) (lf 48929945346069)) (node (lf 13356277955) (lf 112161729445964) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 109959619199048) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178833) (lf 134704134553680) (lf 3178833) (lf 3178833))) (node (node (lf 10805829787) (lf 109958276907032) (lf 1044953874765119568) (lf 10805829787)) (node (lf 972891882211819716) (lf 1117002666804314164) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9076843046387410583718) (lf 123153758814292) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539327) (lf 8191020978444014092300) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1089541) (lf 1008906381149601846) (lf 1044949472692011028) (lf 1089541)) (node (lf 11745452199) (lf 837755298235498524) (lf 11745452199) (lf 11745452199)) (node (lf 941365585509941392) (lf 1116992771199942710) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 25233924214) (lf 1103490770289606676) (lf 25233924214) (lf 25233924214))) (node (node (lf 14026940557) (lf 7114244107) (lf 891803996422455328) (lf 14026940557)) (node (lf 9224227824150620029082) (lf 102266124582964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909840411) (lf 123158187999316) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 16443179172) (lf 3211543) (lf 3211543))) (node (node (lf 102815008792731) (lf 100059182432280) (lf 891820490707484740) (lf 102815008792731)) (node (lf 112713432342723) (lf 125355869110358) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 109959619362888) (lf 1859683) (lf 1859683)) (node (lf 3244383) (lf 1130512371275055172) (lf 3244383) (lf 3244383))) (node (node (lf 1297089471455674392) (lf 8456405016) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 927853687049044106) (lf 8456405044) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1630363545428901930) (lf 1117015860944044118) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 9060384792) (lf 127554490040332) (lf 9060384792) (lf 9060384792)))) (node (node (node (lf 598041) (lf 112163071557643) (lf 127554355904534) (lf 598041)) (node (lf 12550824083) (lf 105563586281500) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 8043681238323460374586) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056411) (lf 134701315702806) (lf 2056411) (lf 2056411))) (node (node (lf 12013756563) (lf 1117015861950873696) (lf 104464746053694) (lf 12013756563)) (node (lf 1432213954964668446) (lf 1026920782142144566) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 794701) (lf 1117012567241195610) (lf 794701) (lf 794701)) (node (lf 3309867) (lf 134702926446654) (lf 3309867) (lf 3309867))) (node (node (lf 2214830107) (lf 100061195714584) (lf 972891881070067792) (lf 2214830107)) (node (lf 12027736546106405347394) (lf 1117019162968784998) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 125909316706469) (lf 981896877409255500) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391851) (lf 1103512763877933126) (lf 3391851) (lf 3391851))) (node (node (lf 12013838499) (lf 1117015860944044056) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 126450951569460) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040902862) (lf 9150612001129799385178) (lf 16040902862) (lf 16040902862)) (node (lf 819740903416971292) (lf 8781623033578455236620) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 86321394720901) (lf 109956800512011) (lf 7969849206241004863510) (lf 86321394720901)) (node (lf 135802102669479) (lf 9150503880653881835548) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603545) (lf 102263037788218) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720444884026638398) (lf 138004279771158) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10470203524) (lf 8456585227) (lf 101166479622186) (lf 10470203524)) (node (lf 141300197744825) (lf 119859653738586) (lf 141300197744825) (lf 141300197744825)) (node (lf 105785658228184424664121374) (lf 9150503904843137646664) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277119) (lf 134706147672174) (lf 3277119) (lf 3277119))) (node (node (lf 720662262378037388) (lf 112163071557656) (lf 1044946177378304068) (lf 720662262378037388)) (node (lf 5973286983) (lf 109964048269364) (lf 5973286983) (lf 5973286983)) (node (lf 128108608643271) (lf 123151745466452) (lf 128108608643271) (lf 128108608643271)) (node (lf 3252619) (lf 1130534363252768862) (lf 3252619) (lf 3252619))) (node (node (lf 127005338427555) (lf 94568469659676) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302214727) (lf 7527172402059630149686) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 9150621013826612281444) (lf 2007251) (lf 2007251)) (node (lf 102266124582923) (lf 828750302298767380) (lf 102266124582923) (lf 102266124582923))))) (node (node (node (node (lf 1597573) (lf 9328820276) (lf 891813891221798932) (lf 1597573)) (node (lf 837765199679471754) (lf 85769020932124) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510223437) (lf 100062672371766) (lf 6510223437) (lf 6510223437)) (node (lf 8523800679) (lf 1103464382010146836) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695889) (lf 125351037141003) (lf 882806692369694746) (lf 1695889)) (node (lf 1531963) (lf 8412724189696705167388) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 1117002671636545608) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260685) (lf 138001058627616) (lf 3260685) (lf 3260685))) (node (node (lf 2214797333) (lf 12886310936) (lf 1071971071664439376) (lf 2214797333)) (node (lf 13624729795) (lf 1117004869317623884) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490641) (lf 981894678385999944) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391829) (lf 16443572408) (lf 3391829) (lf 3391829))) (node (node (lf 10671579287) (lf 981896874993221656) (lf 1044957173836922968) (lf 10671579287)) (node (lf 1044953874766045380) (lf 981896874993221684) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 128108608659657) (lf 125352782102612) (lf 128108608659657) (lf 128108608659657)) (node (lf 11542921227) (lf 6272568601973985820684) (lf 11542921227) (lf 11542921227)))) (node (node (node (lf 1409392645) (lf 918836583665713163) (lf 1044957169273520148) (lf 1409392645)) (node (lf 16040452263) (lf 837755299711893532) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 918839889582719034) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 1130517865612050452) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1543675923) (lf 1008926172358901850) (lf 855785095008075808) (lf 1543675923)) (node (lf 12953559227) (lf 11543412788) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 136352327729236) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 134703463301190) (lf 3326231) (lf 3326231))) (node (node (lf 120409073885339) (lf 5637570584) (lf 999906881764573252) (lf 120409073885339)) (node (lf 112713432342661) (lf 11543756886) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181459491) (lf 1026932871938080844) (lf 7181459491) (lf 7181459491)) (node (lf 3408225) (lf 1130525565414785092) (lf 3408225) (lf 3408225))) (node (node (lf 106113677893777) (lf 126450683002904) (lf 106113677893777) (lf 106113677893777)) (node (lf 1679437) (lf 126450683002932) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 1117018059967332438) (lf 15906480301) (lf 15906480301)) (node (lf 119855827861528) (lf 7674611223571009454092) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 221195) (lf 12885606411) (lf 936839992025153558) (lf 221195)) (node (lf 169328347856916) (lf 8043681221830785957916) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232775721031) (lf 9150485882748046737466) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056381) (lf 1130507970141470742) (lf 2056381) (lf 2056381))) (node (node (lf 29139004497941) (lf 1117018060974129252) (lf 104465954013246) (lf 29139004497941)) (node (lf 106115691372719) (lf 900822191598796858) (lf 106115691372719) (lf 106115691372719)) (node (lf 630813) (lf 1117018064799334500) (lf 630813) (lf 630813)) (node (lf 3473717) (lf 134703463317574) (lf 3473717) (lf 3473717))) (node (node (lf 2214830093) (lf 105565598990360) (lf 999917876880851032) (lf 2214830093)) (node (lf 127007486189767) (lf 105565330522164) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307497435301) (lf 9150593979034708475980) (lf 130307497435301) (lf 130307497435301)) (node (lf 3285391) (lf 1130525565817438282) (lf 3285391) (lf 3285391))) (node (node (lf 15235080355) (lf 125352782102552) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323533) (lf 136347898544180) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407076245678) (lf 1117012562409242714) (lf 131407076245678) (lf 131407076245678)) (node (lf 918820090991050763) (lf 747680011447877652) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 95118293049477) (lf 1008916276754251848) (lf 8781541974282720559126) (lf 95118293049477)) (node (lf 100617327796375) (lf 1008892084881096732) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 8412697184591615311930) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303889002688) (lf 137999850618906) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10256632915856673923090) (lf 85765396856856) (lf 111063023796298) (lf 10256632915856673923090)) (node (lf 869299194305118368) (lf 12886311018) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123160269373646) (lf 1008916274136907848) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195205) (lf 1130511270018580522) (lf 3195205) (lf 3195205))) (node (node (lf 846764701413179532) (lf 123158187999256) (lf 1044953873959813188) (lf 846764701413179532)) (node (lf 5973352521) (lf 119859653066804) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777063) (lf 136347495612500) (lf 131407277777063) (lf 131407277777063)) (node (lf 3449251) (lf 5682263784414951669772) (lf 3449251) (lf 3449251))) (node (node (lf 1035923583015338118) (lf 1026915283510263836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 8412616117599299239990) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 1117018060370149476) (lf 2023635) (lf 2023635)) (node (lf 11543412747) (lf 8781370836397368541204) (lf 11543412747) (lf 11543412747)))))) (node (node (node (node (node (lf 548869) (lf 11543863402) (lf 972867689398337556) (lf 548869)) (node (lf 1342104577679573002) (lf 819740897712701468) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 16040730831) (lf 8412634131997808754742) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 1130484879725854732) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 112159514869836) (lf 1071984264730230806) (lf 7526974222789667537028)) (node (lf 9076653869361651925142) (lf 85770363371548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 9150593969139103825978) (lf 53332287332377) (lf 53332287332377)) (node (lf 3350935) (lf 1130512368456482842) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 918820090991050776) (lf 130854233096302) (lf 819742003734659206)) (node (lf 1153027620096901280) (lf 109962706206792) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 122610177917086) (lf 109959619182664) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227975) (lf 138004279935018) (lf 3227975) (lf 3227975))) (node (node (lf 6375612447) (lf 12885934104) (lf 1044949476047454278) (lf 6375612447)) (node (lf 128107132035271) (lf 918844280247222324) (lf 128107132035271) (lf 128107132035271)) (node (lf 127008828350631) (lf 119853881704532) (lf 127008828350631) (lf 127008828350631)) (node (lf 3416479) (lf 828743704692031500) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 136347495333899) (lf 1071957876316946452) (lf 1204363)) (node (lf 130303739076749) (lf 819740899725983772) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 8412724203990356328502) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986667575) (lf 134701315686420) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 136348770959444) (lf 1044942876024799258) (lf 1433735)) (node (lf 1414162721943142426) (lf 1026906484061798428) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136354476007624) (lf 1008918479602712652) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260687) (lf 1130522264463933472) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 119858310889496) (lf 127555698245674) (lf 50031738724379)) (node (lf 1613893) (lf 125355869110356) (lf 1613893) (lf 1613893)) (node (lf 141302345441441) (lf 1026930673317609544) (lf 141302345441441) (lf 141302345441441)) (node (lf 3490135) (lf 1130514569895690302) (lf 3490135) (lf 3490135))) (node (node (lf 14966841503) (lf 5772050456) (lf 14966841503) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 5772050484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 8456585300) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 102258473893899) (lf 738678309214486540) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 13221601413) (lf 1026922976333217803) (lf 747685509140316182) (lf 13221601413)) (node (lf 3959857203) (lf 105563585953820) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 1035933479894564922) (lf 5839151123) (lf 5839151123)) (node (lf 141303956054201) (lf 138004279754772) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10134659219) (lf 119855223881739) (lf 127555698163744) (lf 10134659219)) (node (lf 12684992669) (lf 11543756852) (lf 12684992669) (lf 12684992669)) (node (lf 1126020317460381850) (lf 12885770326) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178785) (lf 16443572388) (lf 3178785) (lf 3178785))) (node (node (lf 8043492070650799079562) (lf 126450682724376) (lf 972886383511928902) (lf 8043492070650799079562)) (node (lf 8412634141899923931268) (lf 1026943871886327904) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 1008918473160179788) (lf 15504007331) (lf 15504007331)) (node (lf 3457381) (lf 1130517868967493702) (lf 3457381) (lf 3457381))) (node (node (lf 1008894837821505680) (lf 1026940568519524376) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 42336231399437) (lf 119853881704500) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960527) (lf 136347495776342) (lf 7449960527) (lf 7449960527)) (node (lf 136348502523928) (lf 972878683977744396) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 1400971) (lf 12885770251) (lf 882806692101259286) (lf 1400971)) (node (lf 1396180759362289686) (lf 900805695837372444) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 103367511432038939215151174) (lf 918836587021303866) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007229) (lf 1130514567211335702) (lf 2007229) (lf 2007229))) (node (node (lf 83418980732527781374738436) (lf 1117019159478976523) (lf 15570763940) (lf 83418980732527781374738436)) (node (lf 864796144299327646) (lf 1008908582655885370) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332690001951) (lf 136352327729258) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424567) (lf 138002669289552) (lf 3424567) (lf 3424567))) (node (node (lf 86322065875085) (lf 981886979388424216) (lf 1044942878440718398) (lf 86322065875085)) (node (lf 1035941177349128326) (lf 100062672109620) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9003074085041038983332) (lf 1035940071595622476) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457393) (lf 1103512764549021776) (lf 3457393) (lf 3457393))) (node (node (lf 125905692565637) (lf 8456585240) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062962225558880396) (lf 105565330767926) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 9150612004428334268512) (lf 974899) (lf 974899)) (node (lf 981870490002604060) (lf 8191029990041315360788) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 548883) (lf 102263909990452) (lf 936839991890935828) (lf 548883)) (node (lf 102816082665643) (lf 918820090991247388) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 1008906378532257846) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 137999850504204) (lf 2040053) (lf 2040053))) (node (node (lf 253963) (lf 112157300195339) (lf 101166211088410) (lf 253963)) (node (lf 136902151184567) (lf 85769021210652) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 918844288031883336) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 1130525562596212762) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 1026906483658555416) (lf 972885282792341572) (lf 819742003734659206)) (node (lf 5033746499) (lf 109962706370632) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 1035937872303800392) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195211) (lf 134703463465030) (lf 3195211) (lf 3195211))) (node (node (lf 4228112407) (lf 1008916274136809496) (lf 1071984267951456326) (lf 4228112407)) (node (lf 128107668906181) (lf 1008916274136809524) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266394310) (lf 1035951066443415636) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3441023) (lf 7453151215494289850380) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597587) (lf 105565330522123) (lf 1044942875622146068) (lf 1597587)) (node (lf 1062952877763674252) (lf 8412535038512355262492) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085524113) (lf 1026920777712959542) (lf 123709085524113) (lf 123709085524113)) (node (lf 136356019617974) (lf 138001058529300) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695919) (lf 123154362794070) (lf 972867690203643936) (lf 1695919)) (node (lf 105015911211163) (lf 1035913684658733084) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087579) (lf 112163071967308) (lf 6376087579) (lf 6376087579)) (node (lf 3195157) (lf 16443031716) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 11543592984) (lf 999903583229689918) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 11543756884) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564909216) (lf 9150620998433449492552) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3391835) (lf 138004280098878) (lf 3391835) (lf 3391835))) (node (node (lf 10625756950164884652056) (lf 126450682986520) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 120410282221763) (lf 126450682986548) (lf 120410282221763) (lf 120410282221763)) (node (lf 58830516477995) (lf 119855223881814) (lf 58830516477995) (lf 58830516477995)) (node (lf 109960223064088) (lf 101166210973708) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 1237127) (lf 102263037575179) (lf 91270472187926) (lf 1237127)) (node (lf 12282388643) (lf 1035933477881298972) (lf 12282388643) (lf 12282388643)) (node (lf 5704933445) (lf 7527172404258653405242) (lf 5704933445) (lf 5704933445)) (node (lf 9445854497302812229816) (lf 1130491477466808342) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403111059) (lf 1035951066443415563) (lf 1044943975939096608) (lf 10403111059)) (node (lf 69823216672799) (lf 100067101556790) (lf 69823216672799) (lf 69823216672799)) (node (lf 745549) (lf 1026940574693621850) (lf 745549) (lf 745549)) (node (lf 3326241) (lf 138000119152682) (lf 3326241) (lf 3326241))) (node (node (lf 1286173) (lf 837769590141796376) (lf 936859785516154954) (lf 1286173)) (node (lf 1630279) (lf 125355869159524) (lf 1630279) (lf 1630279)) (node (lf 195719848542276) (lf 8486484170782192386124) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424615) (lf 1130525565549002822) (lf 3424615) (lf 3424615))) (node (node (lf 1335331) (lf 1026943867054456856) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 1117015860944044084) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324327) (lf 9150593986731289870426) (lf 69826438324327) (lf 69826438324327)) (node (lf 85765396856843) (lf 7305793435686459179020) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 9887797112474035109892) (lf 12885934091) (lf 127555698081814) (lf 9887797112474035109892)) (node (lf 105015777091735) (lf 8412634117704157593628) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 1026922976333430842) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640414) (lf 1130522263792844822) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10470203538) (lf 136347495776267) (lf 999917875538673752) (lf 10470203538)) (node (lf 106115691421881) (lf 112163072344140) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825364418591) (lf 918844280918343752) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522875) (lf 138003608813662) (lf 3522875) (lf 3522875))) (node (node (lf 103914654638229) (lf 1116994970222805016) (lf 7674737355146901635140) (lf 103914654638229)) (node (lf 4899528773) (lf 102260353220660) (lf 4899528773) (lf 4899528773)) (node (lf 1612353545167495266) (lf 112158642618444) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3424627) (lf 1103512765085892696) (lf 3424627) (lf 3424627))) (node (node (lf 125355399856260) (lf 105564660269084) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 105565330948150) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 1117015860944126048) (lf 2023669) (lf 2023669)) (node (lf 11543830580) (lf 7305604288900155785236) (lf 11543830580) (lf 11543830580))))) (node (node (node (node (lf 1138821) (lf 112155286732811) (lf 7453250299084138692628) (lf 1138821)) (node (lf 783720904639398026) (lf 1008892084880834588) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 100064014532662) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 1130525561656688652) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 5772050443) (lf 7674611231267590848538) (lf 1187975)) (node (lf 16644513974) (lf 981870487788011548) (lf 16644513974) (lf 16644513974)) (node (lf 103971162662587912732344344) (lf 1026930679088971848) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178765) (lf 134701315784736) (lf 3178765) (lf 3178765))) (node (node (lf 2214797335) (lf 85770362912792) (lf 127556637737030) (lf 2214797335)) (node (lf 13624713411) (lf 1008918478260535372) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738332016672) (lf 8265123239698251857992) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211601) (lf 138002669437008) (lf 3211601) (lf 3211601))) (node (node (lf 10805829783) (lf 1117002666804314136) (lf 8781623070961850581072) (lf 10805829783)) (node (lf 1044949476249747652) (lf 109959619084340) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 1035953265466703956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 85770966892568) (lf 1044916486805815308) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 106501) (lf 100064618692662) (lf 8191327227616722354196) (lf 106501)) (node (lf 12819226795) (lf 837755298369716252) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 100064014712886) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 206716307161176) (lf 1130512368053829652) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14027071633) (lf 136348502523990) (lf 972868789715271712) (lf 14027071633)) (node (lf 9224227824150619963546) (lf 12886310964) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765570287405265141786) (lf 125357211287636) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227927) (lf 16845832356) (lf 3227927) (lf 3227927))) (node (node (lf 120407194837147) (lf 102258474123288) (lf 909834889216999492) (lf 120407194837147)) (node (lf 125907571876035) (lf 126455380754518) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 1117002667207360584) (lf 6913040483) (lf 6913040483)) (node (lf 3277151) (lf 1103496271069052996) (lf 3277151) (lf 3277151))) (node (node (lf 106113677910173) (lf 119852807929880) (lf 106113677910173) (lf 106113677910173)) (node (lf 981897982156300426) (lf 119852807929908) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1630361895557480490) (lf 123153758814294) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 5637341195) (lf 7231889365801174908940) (lf 5637341195) (lf 5637341195)))) (node (node (node (lf 145140366901252) (lf 12886007892) (lf 101166211055638) (lf 145140366901252)) (node (lf 837769598262853778) (lf 7527172387765978988572) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704818709) (lf 8265042167208377647162) (lf 5704818709) (lf 5704818709)) (node (lf 2056379) (lf 137999850586134) (lf 2056379) (lf 2056379))) (node (node (lf 14161240211) (lf 123154363039840) (lf 108862792564806) (lf 14161240211)) (node (lf 106115691405495) (lf 100067101720630) (lf 106115691405495) (lf 106115691405495)) (node (lf 794653) (lf 119859653361754) (lf 794653) (lf 794653)) (node (lf 3375413) (lf 138001461329982) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 100061329932312) (lf 999913478834339920) (lf 15944730714125)) (node (lf 12027736550504854519879) (lf 136350985551978) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 130307766132933) (lf 8412724216084984234060) (lf 130307766132933) (lf 130307766132933)) (node (lf 3441003) (lf 1130534361642156102) (lf 3441003) (lf 3441003))) (node (node (lf 15235063971) (lf 123153758814232) (lf 15235063971) (lf 15235063971)) (node (lf 130305886871693) (lf 1117019159478976564) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040902830) (lf 1026940570264436826) (lf 16040902830) (lf 16040902830)) (node (lf 837755301926486044) (lf 5682272796012252938260) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 95118293082253) (lf 109960223178824) (lf 8191210135125922136086) (lf 95118293082253)) (node (lf 135802102669463) (lf 918820094346887196) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 1035930175722405946) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018081) (lf 1130534358420930582) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 136348502573176) (lf 104465954029630) (lf 1237015)) (node (lf 141300197744801) (lf 123158188621920) (lf 141300197744801) (lf 141300197744801)) (node (lf 105785658223678075989245982) (lf 918844283602698312) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309887) (lf 138004682555502) (lf 3309887) (lf 3309887))) (node (node (lf 846764701413228692) (lf 12885590040) (lf 7969930296323065118788) (lf 846764701413228692)) (node (lf 48933703852101) (lf 112163071557684) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608643239) (lf 125351037157460) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375481) (lf 134706148212846) (lf 3375481) (lf 3375481))) (node (node (lf 127005875298467) (lf 94568469676060) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 900819986669961270) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 1035953267077333092) (lf 2007219) (lf 2007219)) (node (lf 12886311051) (lf 7305631310497920057364) (lf 12886311051) (lf 12886311051))))) (node (node (node (node (lf 1138823) (lf 9060401204) (lf 936849887495585812) (lf 1138823)) (node (lf 95119232770189) (lf 1116978477548339228) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223433) (lf 1116992771199778870) (lf 6510223433) (lf 6510223433)) (node (lf 8523800663) (lf 1130485979774369812) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302667) (lf 126450682986507) (lf 891813891624452122) (lf 1302667)) (node (lf 34638576115755) (lf 8486511165991677591580) (lf 34638576115755) (lf 34638576115755)) (node (lf 136354476007624) (lf 109964048711752) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326221) (lf 1130507970812559392) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233365) (lf 109962706092056) (lf 999917875672891480) (lf 48930482233365)) (node (lf 14161600707) (lf 112161729790028) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 8412724213885960978504) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490133) (lf 16846225592) (lf 3490133) (lf 3490133))) (node (node (lf 12819095707) (lf 1008918473160097816) (lf 1071984269159415896) (lf 12819095707)) (node (lf 1663051) (lf 1008918473160097844) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 126450951569492) (lf 136904835915977) (lf 136904835915977)) (node (lf 9060122648) (lf 738675010679554060) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 4630618117) (lf 918836587893719098) (lf 1071984264596013076) (lf 4630618117)) (node (lf 16040583343) (lf 837755301054070812) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 105565599203386) (lf 5839167571) (lf 5839167571)) (node (lf 136905775456441) (lf 1103500665894404116) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812111379) (lf 1026940568519524363) (lf 882806692772347936) (lf 1812111379)) (node (lf 12685107373) (lf 11543429172) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 12885934164) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 138002266619978) (lf 3162395) (lf 3162395))) (node (node (lf 120407194820755) (lf 5771788312) (lf 127556503666756) (lf 120407194820755)) (node (lf 125907571875973) (lf 1008926174841929818) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 1035940071327039564) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 134705745264708) (lf 3514795) (lf 3514795))) (node (node (lf 123705863938193) (lf 7114244120) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921925) (lf 7114244148) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307430383788) (lf 125352782102614) (lf 130307430383788) (lf 130307430383788)) (node (lf 123154362794008) (lf 8191120057635816423436) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 352267) (lf 125357211574372) (lf 972868789044183062) (lf 352267)) (node (lf 20669964308) (lf 8412616103305648078876) (lf 20669964308) (lf 20669964308)) (node (lf 52232775720983) (lf 900822188511789114) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105589) (lf 1103489670912180246) (lf 2105589) (lf 2105589))) (node (node (lf 46731190542357) (lf 1117018059967332363) (lf 107764488896580) (lf 46731190542357)) (node (lf 106115691372703) (lf 918836590108311610) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 125357211500644) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 138001998200902) (lf 3506485) (lf 3506485))) (node (node (lf 1946329101) (lf 900822184887795736) (lf 127557845844056) (lf 1946329101)) (node (lf 927851487757353094) (lf 900819985864507444) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9003074085041039229124) (lf 1008918475173527628) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309935) (lf 1130534361910591562) (lf 3309935) (lf 3309935))) (node (node (lf 12013887651) (lf 126450951569432) (lf 12013887651) (lf 12013887651)) (node (lf 130305886822541) (lf 7379535399074901999670) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407076245678) (lf 119855224012890) (lf 131407076245678) (lf 131407076245678)) (node (lf 85770967351324) (lf 6272568606372032331796) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 112710479093893) (lf 1026930672914726923) (lf 8191327228716233981974) (lf 112710479093893)) (node (lf 105015642742935) (lf 1026906483659014172) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106505241) (lf 8486484160886587736122) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162371) (lf 1130496975293464602) (lf 3162371) (lf 3162371))) (node (node (lf 10256777031044749778962) (lf 819740897712504856) (lf 114361558679632) (lf 10256777031044749778962)) (node (lf 1153027620231151800) (lf 136352328155256) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1008928926708908190) (lf 1026930672914825288) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227973) (lf 1130512369530224682) (lf 3227973) (lf 3227973))) (node (node (lf 1302559) (lf 125357211287576) (lf 8781623064364780814404) (lf 1302559)) (node (lf 114912455614661) (lf 125357211287604) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805324288199) (lf 8456421460) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473785) (lf 5903624713299868942348) (lf 3473785) (lf 3473785))) (node (node (lf 1035927981061849222) (lf 1035922482765021212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 9150485880549023481910) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 1117019159479009382) (lf 2023603) (lf 2023603)) (node (lf 11543830614) (lf 91270472171540) (lf 11543830614) (lf 11543830614)))))) (node (node (node (node (node (lf 155659) (lf 136350985551883) (lf 127554355888148) (lf 155659)) (node (lf 1342130965958639626) (lf 837755296490618908) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13893198023) (lf 918834386655871030) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 1130488178260787212) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 981896874993221643) (lf 738678310154010650) (lf 7527046280383705464964)) (node (lf 9076626847213796245654) (lf 981870486714236956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 9150611983537613340730) (lf 66526426865737) (lf 66526426865737)) (node (lf 3482023) (lf 1130514567479771162) (lf 3482023) (lf 3482023))) (node (node (lf 86871553228934) (lf 85767544340504) (lf 127556100866110) (lf 86871553228934)) (node (lf 1597507) (lf 981894681473007688) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 981894675970048072) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 1130534359763107882) (lf 3260743) (lf 3260743))) (node (node (lf 2080595991) (lf 918844280247222296) (lf 8191327255104513048646) (lf 2080595991)) (node (lf 128107668906183) (lf 109956800512052) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805726941383) (lf 1117012562409111636) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359103) (lf 7010429357724455305228) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335435) (lf 9060728884) (lf 7969849205141493235732) (lf 1335435)) (node (lf 846771849111306380) (lf 819740899860201500) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085556937) (lf 1008906379203444790) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130791) (lf 137999850569748) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 9060728916) (lf 1044949473094664218) (lf 1695879)) (node (lf 105016045559963) (lf 9150611967044938924060) (lf 105016045559963) (lf 105016045559963)) (node (lf 136354476007624) (lf 1026932878112227404) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293455) (lf 1130525562998865952) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 123156845821976) (lf 7969903260431649685546) (lf 50031738740763)) (node (lf 46734412161093) (lf 126455380754516) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345375905) (lf 9150611991234194735176) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178841) (lf 1103496270666399806) (lf 3178841) (lf 3178841))) (node (node (lf 8191210140627843104918) (lf 119852807913496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99740291233317385855918090) (lf 119852807913524) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355080093896) (lf 136347898544212) (lf 136355080093896) (lf 136355080093896)) (node (lf 102263909990424) (lf 828750301761896460) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 11074183301) (lf 102263641948218) (lf 828750302432985110) (lf 11074183301)) (node (lf 3557187619) (lf 981890282352754716) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 105565599383610) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 1103512760522489876) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403094675) (lf 1026943869403299936) (lf 1071957877122252832) (lf 10403094675)) (node (lf 1564735) (lf 900819992575541302) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 136352327729238) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211553) (lf 134706147655790) (lf 3211553) (lf 3211553))) (node (node (lf 8043618172539944263818) (lf 7113965592) (lf 999907981276201030) (lf 8043618172539944263818)) (node (lf 1026930679425286276) (lf 123156845903968) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1035940071327055948) (lf 1876069) (lf 1876069)) (node (lf 3539301) (lf 1103500669249847366) (lf 3539301) (lf 3539301))) (node (node (lf 1008911880453079196) (lf 119853881704472) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436448837) (lf 119855223881780) (lf 5436448837) (lf 5436448837)) (node (lf 8523735143) (lf 8456585302) (lf 8523735143) (lf 8523735143)) (node (lf 9060728856) (lf 127555697999884) (lf 9060728856) (lf 9060728856)))) (node (node (node (lf 1663115) (lf 136352327852152) (lf 891813891356016662) (lf 1663115)) (node (lf 105015777091763) (lf 918820091528314908) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215151126) (lf 102260353433658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1941693) (lf 1103496267982045206) (lf 1941693) (lf 1941693))) (node (node (lf 83418980840614172431630340) (lf 1117019160754192486) (lf 130854233079918) (lf 83418980840614172431630340)) (node (lf 864796144299262110) (lf 102266124976186) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825364451415) (lf 12885934186) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359035) (lf 134704671277144) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186389) (lf 1026922976333217816) (lf 7969885257028256448574) (lf 103914386186389)) (node (lf 1646665) (lf 105565598990388) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 9150621000632472748108) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 1130534362313244752) (lf 3482023) (lf 3482023))) (node (node (lf 94569074278532) (lf 94568469397532) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062963875027648652) (lf 105565330784310) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811059) (lf 1026943868799320160) (lf 811059) (lf 811059)) (node (lf 1035913683047514123) (lf 1044917586854330388) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 548899) (lf 12886007860) (lf 972868788909965332) (lf 548899)) (node (lf 102815948431523) (lf 85767544537116) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 1026920777310175286) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 1130496974353940492) (lf 2007269) (lf 2007269))) (node (node (lf 647199) (lf 1117004865827602443) (lf 7231889373497756303386) (lf 647199)) (node (lf 12886417590) (lf 85770363387932) (lf 12886417590) (lf 12886417590)) (node (lf 53332287234073) (lf 109964048367688) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 138004279803930) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768341) (lf 1035913683047514136) (lf 999906880556613700) (lf 18143619768341)) (node (lf 6644359235) (lf 1117002670294368328) (lf 6644359235) (lf 6644359235)) (node (lf 53332689952801) (lf 109958277021768) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244363) (lf 138001998348358) (lf 3244363) (lf 3244363))) (node (node (lf 6375596055) (lf 1026930672914726936) (lf 1044949476315889738) (lf 6375596055)) (node (lf 128107668971721) (lf 1026930672914726964) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266394278) (lf 123152416637012) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473791) (lf 7674512144379207122956) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597603) (lf 900819990092513334) (lf 8191246162823429537812) (lf 1597603)) (node (lf 8707709974640019669132) (lf 7379535384781250838556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322191048) (lf 1026920779055136822) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2039929) (lf 1103486372243030036) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574581133446) (lf 123151745466379) (lf 127554355986464) (lf 7600842271574581133446)) (node (lf 102816351084699) (lf 1116978477548781596) (lf 102816351084699) (lf 102816351084699)) (node (lf 6107521051) (lf 12885606484) (lf 6107521051) (lf 6107521051)) (node (lf 3227925) (lf 16845684900) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 136350985551896) (lf 127556101013566) (lf 85232590957989897410068490)) (node (lf 97926090784102505085681668) (lf 119858310889558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564843680) (lf 1035937873914544200) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162463) (lf 1130534361105285182) (lf 3162463) (lf 3162463))) (node (node (lf 10625756950164884652056) (lf 7114227736) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 120410416439491) (lf 7114227764) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545429098570) (lf 1026943867054456918) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 109955994812427) (lf 891803995080278028) (lf 109955994812427) (lf 109955994812427)))) (node (node (node (lf 1368199) (lf 109964048785480) (lf 101166076837910) (lf 1368199)) (node (lf 12282388627) (lf 105563586117660) (lf 12282388627) (lf 12282388627)) (node (lf 5973385285) (lf 900822185693216826) (lf 5973385285) (lf 5973385285)) (node (lf 9187586568371679461560) (lf 134701181485078) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013723795) (lf 123154362876000) (lf 1044953871543894048) (lf 12013723795)) (node (lf 1432179320012849182) (lf 981884785868357686) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 745501) (lf 1035947773948379226) (lf 745501) (lf 745501)) (node (lf 3162411) (lf 16443179174) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236565) (lf 105565330522136) (lf 127556906319946) (lf 18143888236565)) (node (lf 56630687899719) (lf 125355869323364) (lf 56630687899719) (lf 56630687899719)) (node (lf 23891583044) (lf 981896876067078220) (lf 23891583044) (lf 23891583044)) (node (lf 3457383) (lf 134705745281094) (lf 3457383) (lf 3457383))) (node (node (lf 11208532131) (lf 1035951066443415576) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 123153758814260) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324303) (lf 1008926171754922074) (lf 69826438324303) (lf 69826438324303)) (node (lf 85771235524636) (lf 7969885229540465754124) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1207006482449645572) (lf 918844280247222283) (lf 1071957876451164182) (lf 1207006482449645572)) (node (lf 135802505339063) (lf 8486421093999130017820) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106603593) (lf 102261695610938) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884563640382) (lf 1130525562327777302) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10000416900) (lf 136348770959466) (lf 127557845680216) (lf 10000416900)) (node (lf 106115691421857) (lf 12886310996) (lf 106115691421857) (lf 106115691421857)) (node (lf 105785658228184424664186958) (lf 8265060189303468556360) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3162431) (lf 16443572390) (lf 3162431) (lf 3162431))) (node (node (lf 103914654638221) (lf 102263037575192) (lf 7969885260326791331908) (lf 103914654638221)) (node (lf 48933703852103) (lf 102261695397940) (lf 48933703852103) (lf 48933703852103)) (node (lf 1612353544697692230) (lf 1117004866230616140) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3506547) (lf 134705745477726) (lf 3506547) (lf 3506547))) (node (node (lf 1026915284114751620) (lf 900814493943660572) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 1116998272918945846) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 1117015861346893920) (lf 2056437) (lf 2056437)) (node (lf 11543150603) (lf 8781343814799604269076) (lf 11543150603) (lf 11543150603))))) (node (node (node (node (lf 1204357) (lf 9060384820) (lf 855785094202769428) (lf 1204357)) (node (lf 837765199746654346) (lf 1026906483658752028) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465225) (lf 1026920777310191670) (lf 5436465225) (lf 5436465225)) (node (lf 8121147479) (lf 1103512759985618956) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302673) (lf 9328836692) (lf 7969759136447480545306) (lf 1302673)) (node (lf 136352328261814) (lf 9150566931048665137180) (lf 136352328261814) (lf 136352328261814)) (node (lf 103972048137830297584074776) (lf 1035937878343729224) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3195149) (lf 137999850668064) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233367) (lf 11543150616) (lf 972891879862108240) (lf 48930482233367)) (node (lf 14161584323) (lf 1026932876770050124) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 8412697192288196706376) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244369) (lf 134704671424600) (lf 3244369) (lf 3244369))) (node (node (lf 12819112095) (lf 109959619084312) (lf 1044957173300052048) (lf 12819112095)) (node (lf 1044953874296258756) (lf 112155823800372) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076870067985174806694) (lf 125351439925332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 85771235328024) (lf 8781316788803793485836) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 172037) (lf 100064887128118) (lf 1044953870738587668) (lf 172037)) (node (lf 16040452267) (lf 8043618171436002656284) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322158224) (lf 1116992771602710582) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 25233924184) (lf 1130514567077117972) (lf 25233924184) (lf 25233924184))) (node (node (lf 114359947894924) (lf 9060728918) (lf 127554490204192) (lf 114359947894924)) (node (lf 9224218816401005428890) (lf 109962706092084) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066955) (lf 126456722931796) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 138001461313598) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558611) (lf 109955995041816) (lf 936856486981271620) (lf 102814874558611)) (node (lf 125907840311491) (lf 11543593046) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 981896874993287244) (lf 7181475939) (lf 7181475939)) (node (lf 3318163) (lf 1103500669115629636) (lf 3318163) (lf 3318163))) (node (node (lf 123705863954589) (lf 123151745466392) (lf 123705863954589) (lf 123705863954589)) (node (lf 981896882577490058) (lf 123151745466420) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676941) (lf 1035953265466703958) (lf 15906676941) (lf 15906676941)) (node (lf 9328820248) (lf 7305676342096147333132) (lf 9328820248) (lf 9328820248)))) (node (node (node (lf 1138699) (lf 12885590027) (lf 882796796496609302) (lf 1138699)) (node (lf 20669964338) (lf 900805693018800156) (lf 20669964338) (lf 20669964338)) (node (lf 12544182333624451366932) (lf 8412616119798322495546) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105595) (lf 1130496975025029142) (lf 2105595) (lf 2105595))) (node (node (lf 7748434236364146507923) (lf 123153758814219) (lf 118758397214808) (lf 7748434236364146507923)) (node (lf 106115691405487) (lf 100067101884470) (lf 106115691405487) (lf 106115691405487)) (node (lf 696397) (lf 1035953271506518116) (lf 696397) (lf 696397)) (node (lf 3391797) (lf 134703329099844) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 1026920777309929496) (lf 127557308973136) (lf 18143888187405)) (node (lf 12027736550504854511682) (lf 11543756906) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 130307766132901) (lf 8486511192379956658252) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457387) (lf 1130517869235929162) (lf 3457387) (lf 3457387))) (node (node (lf 11476983971) (lf 125351439925272) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323589) (lf 136347495776308) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407076245678) (lf 9150621008329054142554) (lf 131407076245678) (lf 131407076245678)) (node (lf 105563585478667) (lf 5903633724897170210836) (lf 105563585478667) (lf 105563585478667)))) (node (node (node (lf 112710479126669) (lf 109956934729739) (lf 1044942875756363798) (lf 112710479126669)) (node (lf 105015642841255) (lf 85767679016988) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 102261695627322) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018049) (lf 1130491477735243802) (lf 17249018049) (lf 17249018049))) (node (node (lf 30238650343447) (lf 136347898544139) (lf 107764488912964) (lf 30238650343447)) (node (lf 106115557171361) (lf 125357211877476) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025195727) (lf 109956934828104) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 138001058709546) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413228684) (lf 12885606424) (lf 1044949475913236548) (lf 846764701413228684)) (node (lf 5436416069) (lf 12885590068) (lf 5436416069) (lf 5436416069)) (node (lf 135805726957799) (lf 126450683002964) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408249) (lf 138004683096174) (lf 3408249) (lf 3408249))) (node (node (lf 127005875364007) (lf 981879287236476956) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 900819986804178998) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 1117018059967381604) (lf 2056439) (lf 2056439)) (node (lf 112161729380363) (lf 7969714097152671875092) (lf 112161729380363) (lf 112161729380363))))) (node (node (node (node (lf 1204359) (lf 9060565044) (lf 972878684514615316) (lf 1204359)) (node (lf 130303739125925) (lf 85770363109404) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632502292552) (lf 100064014549046) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8523800631) (lf 1130488178797658132) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433739) (lf 7114227723) (lf 936849887898239002) (lf 1433739)) (node (lf 34638576050203) (lf 1008892085552283676) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034163400) (lf 112163071623244) (lf 15034163400) (lf 15034163400)) (node (lf 3162383) (lf 1130511269347491872) (lf 3162383) (lf 3162383))) (node (node (lf 5972893717) (lf 112161729380376) (lf 127557845696600) (lf 5972893717)) (node (lf 15235342531) (lf 11543429204) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490593) (lf 1008916274808094792) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359063) (lf 134706147819630) (lf 3359063) (lf 3359063))) (node (node (lf 14966579355) (lf 1026932871938015256) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 112157300195380) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835899593) (lf 1117019159478976596) (lf 136904835899593) (lf 136904835899593)) (node (lf 9328558104) (lf 6272586616372495335436) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 4630683653) (lf 102263641767994) (lf 6272586621870053474326) (lf 4630683653)) (node (lf 1071961176664260774) (lf 900825489059938332) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6107603027) (lf 105565599219770) (lf 6107603027) (lf 6107603027)) (node (lf 136905775325369) (lf 1103503964429336596) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3422724115) (lf 1035947767908483083) (lf 891813892027105312) (lf 3422724115)) (node (lf 12685107357) (lf 123156845822004) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967331868874) (lf 119859653066838) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195163) (lf 134704134389840) (lf 3195163) (lf 3195163))) (node (node (lf 120409073901723) (lf 119852807651352) (lf 1071964475802632260) (lf 120409073901723)) (node (lf 125907840311429) (lf 119858311020634) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 112157300260940) (lf 15369789635) (lf 15369789635)) (node (lf 3375461) (lf 1103512763743715396) (lf 3375461) (lf 3375461))) (node (node (lf 123708011454621) (lf 136347495612440) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436448843) (lf 8456421428) (lf 5436448843) (lf 5436448843)) (node (lf 1957999) (lf 126450951569494) (lf 1957999) (lf 1957999)) (node (lf 125353386082328) (lf 882806691430170636) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 614411) (lf 125357211287563) (lf 999890386808455190) (lf 614411)) (node (lf 1499191) (lf 8486403079600620503068) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 918836584202731578) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105581) (lf 1130511268676403222) (lf 2105581) (lf 2105581))) (node (node (lf 46732801155093) (lf 125353386295396) (lf 108864000524358) (lf 46732801155093)) (node (lf 105015911309487) (lf 102266124795962) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034775) (lf 126456722964582) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 134703731753034) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397525) (lf 918836583665713176) (lf 1071975470918910040) (lf 88521223397525)) (node (lf 8486430125394151096454) (lf 100061195714612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 1026932872340865100) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375473) (lf 1130525566220091472) (lf 3375473) (lf 3375473))) (node (node (lf 15235113123) (lf 1117019159478976536) (lf 15235113123) (lf 15235113123)) (node (lf 1062963875027697860) (lf 8412553067204515938358) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 909393) (lf 1117012562812010586) (lf 909393) (lf 909393)) (node (lf 85767544340491) (lf 828744804740546580) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 112711552835717) (lf 1117002667811340360) (lf 1044953870872805398) (lf 112711552835717)) (node (lf 135802505322647) (lf 1035913683047972892) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882073) (lf 981886980462428218) (lf 66526426882073) (lf 66526426882073)) (node (lf 3187075) (lf 138001058578458) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044239291973655) (lf 837755296490422296) (lf 118759605190744) (lf 10256777044239291973655)) (node (lf 9445602264933595545760) (lf 12886311038) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123160269373598) (lf 1035937872303784008) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342661) (lf 1130514568553513002) (lf 3342661) (lf 3342661))) (node (node (lf 2214846491) (lf 126456722931736) (lf 1044957172494745668) (lf 2214846491)) (node (lf 119310502125765) (lf 126456722931764) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805324288167) (lf 1008926169741606996) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539321) (lf 738671712144621580) (lf 3539321) (lf 3539321))) (node (node (lf 1035927981531652230) (lf 94568469839900) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448523) (lf 900819989488533558) (lf 14027448523) (lf 14027448523)) (node (lf 2056419) (lf 1117019159881777254) (lf 2056419) (lf 2056419)) (node (lf 125355869397092) (lf 101166076821524) (lf 125355869397092) (lf 125355869397092)))))))
set_option maxRecDepth 524288 in
private def p34686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5fc0a892a9812201b4953c69f0f021a52928c3ff24a14a961fb83fb1e811a1638480910d0a1aa2951c68325431a8c048529f81220d4c351929d8ee61c12928c0610ca64942930c65b0cae195430185f7050e498294dc30d08c60d5a942c6530a09494e9118235249300ac10d522d846a086a75ac063249120168f68f4c8d031a0493992530eca48b44028ef69d371ad407d48058eca1a0491682390cb6195c32a805d100a0c1417182e704be09f40be81a5033a3a6a402c7650d0248b493982390caa065c175825f04fa39640278eb5030e030c02e8805250a02bc1f480910d461a0c35a81010bbe3c5420184011e324a662318f0ea50b02d42ef8f14900b019c40285ab1e213ad673f9223002e00ac0f38eb4a4ff019c921c3ff015d48b693992530472013c32a865304d6497c17581f9013a02ac0be81a5033a00bc0e681cf077248b49218ebca45b196c0bb86531c1e39f474c8eff1e06054425989f68d0308e40278681039e4a1411c87650cb6195c32a922d02fa06940d0819d032e0c14171825f24fd4a5e94a8090a5274a4c048528d8ee61ad293fc06124fe4a3294ac6b50ee61a8a946d2811d37396474d8e7f251a045406192938d4a477c07d522d847248b434081cf00c249fc02787650cb6195c32a82e705d602bc182825f04fa49e494081fb252639fc78e83e90b02396406180911e1e1a8c34186b50202177c2318f1508063c62949ce59030e39fa948c5df1d114a269418e8d031e392a941c187031639ba940c05b00ba39f2340c68125113a4e030816b247d1ac63c086b08d034a0432d86590472018493f82290eca025c0be81a5034206740cb928300ba394473c8e931d860ff494881150d014a46030814d029e020c0208e22a51f0244923d2470d154a3678c83fd01214a2e11c804f250b09ac0fc52838472013c0fc826b1ded4a0632d86590472018493f82290eca194c00c802b005e49749448097015605f40d280830772053494081a125054a06015925d00ba4a04942524380ba0fdc2d5820724861b42940ce791d864a0475e528984721954175826b1d694a1632d8659047249fc1148655250a4a1e175826b04fa3962942c02b24ba00bc32980ab034a06841dc8e4b1cca39bc2d584b3167d4a0e9418e56a45b196c32b8655012e02c491652839cfa3c0c77f805b2503030c1fe84b324d549fe32a81d7043549f62b38356a4f7061c07d527982c2499293bc7830d7d49ce32d86590caa08b41188065046a49ca93ac23124e7074410d527188121412380c7810e0149be1f6818b01221a7c351867f0d061c4c382841f09be0d42936c6bf0f061a82935d245025949a636281aca4cf491c36252658caa194c931c063028d498618282e2a4bf19540cb82f105cd1a0606180910d3e1a84351867f0d021a0c36286bf0d6a06b409684df01f949760ce9222a4b7031408252598d8e495e3c186aca4ab1e243b452538caa07c603281f0a4a30f3c1da51d580ce4752927c78b0ea71e143a9524d84da0412924c6550ca649220f8c235042d07a60f4801903e1492e32a826d05e20b8a91cc063249148de2828f728ecb1d9491c9236a49303340a552478f021a7a922c6bf24871a04920c6a1012148fe0208082a47b194c1fc83f524773d548f68f5ca473195405180a505d548de91b82391de948de3b28ef51d9348bc76452358caa025c04c82eaa467013c918c239245f073c0fc47659e4209ac77a46878d0e1d92916c30505cd48ae30986890cdd48a6028831306c1489e00d802f03cd2ce62738b38a44b132c5a052238caa194c910c06302954696206850485cb184c8d242e385ca02a4171521f81560b9a902d2050dcd48760ec81db0c1547de16191f6a437481c344c6890f0d486603b83e6a42f184c33851ffa3fe1b9a90ac25924271ddc908c7850dad1a2634487750c69483e310834f08c94836314860d0cee0a34326520ba3b200c2904c1d1008607aa903c61f0ce11b863c486e0a40b1e2436a4b45968a1344592520388ea0d3c8c5520181f2098a3b6c76d0bd547fe3c48774a3fb06fc298471f8f121c7a8fdc65505660ad412882148db31dec36c51f980ee06f40bb51f7837601dc0bb51f58466085221cc66d0bc21e1c3c4875e885f10bc04d8438a3e7005c0168342a3e3074c0e891e8a3df0acc8f4806503a208d410a51bf863646fa8f6c067080e0c6c1dc46518cea19428f5c0e9005607b215bc655057a0ada8f4c655056d479e04b809b09f91bbe3c086eea3cb0b0433451e380a20d728f0c70723bf1d6c35b51dd8ae615f430551db8142029c01851d983a6075430551d780a2101c1ae51d588120ee28e9c0510c92189c1b251d18c8e129a8e7c411015d40be065844a9fcb40d47f2845f205d47360cc84fca397189c32751c9805a03c2397c7810e5d072e06280ea838f072c04b81c6a38f126c32851c58a3a470e2018436a3831e0438951bf80ce101c1d845278a4e19a228dc51b0cd146ee0cc81c3038a19e433444ff80ce0c548dd44fb89fe02ac27d51bd833214742018500a3770f341ff83b0a3730b1433451b78c0217cc8dac2c30cd146ce11b8216a36318cc2a591af8eee1d063c28740a35b16ec33451ab819603540ba51a9884a10b405751a78c26165c2df91a58c6619bc3ba91a38f121e1a8d0c6190c69467e0eb82330401) (ReplayFast.packedGroup 6 0x491c5de4e1f9d1e39fc745864703d639ec1388e4b0ca6387c27d84a51d1a0e1c2318e849c3f39fc4888e1f1cf23a3c3238299008e06fc0794e8b9cf2244470f80471cf639fc0f582711c963a2c08c80f3135e26044de81bf08da2742923c24504b21b7c37c877f25f148c63238298a40b1c6437b869c9c830144200831306b9306e02380ee922339fc48882991302047c74786471d152b560eb8233043524460f58e7f051a195448889e512d6251c4f1895992b21e143bb92f892b3091436b49118222392c1388e7a908f20d44a38baf01ba286a41ac83501b6037c5404835935e038448841af835e1b9e28384fa83d71b9c41a81ea906f39bc3358e74906b195c32d8b57058e06a418041eb8dce2d5c163865b0cae20dc18092310dce211c41a865b0cb207ac70f8193244649e40158ad51c4d07ae42386e7059220d44ac8eb50326488c93c802b002e481432d86590222014c72a8e511ce634cc0fc823303fa166c11681ea95ab07e4119822d15a9256642386e7240a306c4ac80f9032a392a4acc6e7108e481441a810b183603e47254837906e2562613c371184702449238054906f20dc3298c23186a48c43738847106a2d5c32a92f51c3e064c9118147005606fc61384e11c82140471380ad03f14bd63738847240a20d45ab811125ea392c0ca810aa5eb20dc3298c23186a195475a81932446051c01581bf1caa309c0fc84e1015a14047374959a46239dc7108eb51c9a04444ac52318dce194c32a923100c6031c0a4815f0cae196c5ab8ea5858e0c0260dcc1b0592371a736c11902423932478ce6d022a3a9241ac8f1059220d2918c8470dce2d947259205023239fc7458e8f0c8e0a52902c959059227925b2c04d018a042251dc65b0cae0c02423c6550ca631fc2658c6e8dcf1b9c4238e811e120a3c32a865b0cae19641809205032649e41188ae6908f1b9c32a8b6f108e0b8c5b28a3b033a0bac11c8ed10caa1b9c5b782e3108e2d9497a8a3b8caa196c73f8e1f05e205d451d80e118dd2d969708e7925c248c473d46e78dce4b5c5b252f98c2618ca902c0630cb6194c32b86590caa0c040c9814b24f200ac00b81e7045a086c1198ed48e5b1e1439646e7849248143734bc58daa095a373c6e7178a481c97c878a978b194c5e284e717794be63c286e925314bde1c28432a5eb19540ce82eb047a19fa373c24905461b9c3c486d517b2279412c80df1b49271e4f289c709ce26f23bcc77b0ef11a9e3538090a5e73a0475a8e5aa5e31c9439e87908e371e1438d52ef848a09625abc65525de311a56ac65515ce2d5c1648ad4a5df2fb41648ce6a5db18742718670a5d7091412b52e99e4a0fdc79752e580c6195497252e7833a0baa972c219042e00ac0549222a5bb064c93c4eb583363ad2963c0630ca61954063816502914a6612482c905453a4e0588e92a46b04540888e2124f2381272cc23d167310142ec47878f121e1c90b46ad8d5a1e0c34649259cfa16ac74345ef8bde1a044928ed08bdf24947688655047a48d41758925058e09f42ea85890af64b1c72c8f190bde4a6459d45efa58e3c642fb85ef0cae192c2df86530bb2101496e8b3916814b7678c86571ea23d8c915846308d6142c2948b30a58f10442ec5235924a196c32b81a5032e0c143298aff15e62bc42738f1893eb104428049258cfe08f4136925f25ca27d491a826b1caa3a5c73d81151d5e011c0f3802b124948d633f823d0caa4b741754e0787f20fd496349f5847a09b492f865b0ca619540ba92e7009e09ac91a82eb03f202740d280190106381c47c8a0313ee27a44fa80f909ce39ba973c65b02ea395474b8e7b1c4e043c0a788f884db19540d0826d05d54b9633f823d0caa067492e82eb0056005c13581e71d5d4b8e11e85d8a5c3031c92e52df839e079a91fc097013a48fa703d2df25c238140a78e06a5c3055c0a88e1ea5bf388473b81551c11493602681a12499249632d86530caa249448c812511f203bc0ba52dd8156176296dc3e90bb14b6675181811cc94b5e1229204a5ab05f474c817f030239f475a8e568d9f1e0436752d38ca63bfc8f68efca59f395c71492bf822203ea929c1a104da1a0a925c6c90d1f1dcc3474683809a042a33fc7650d0219549298683009a0684136924b05d6027c05682351d9a041475a8e7b1d2e05fc964865b0ca600b406283b91c4e05d4770814f0b562a5404884b30d3e3bb433f85010d8a141c0d846838d02494c3b286531caa1a0c0c0818f1d2e3bb48de92d4a4a7195402b805b00ba39ec766819d24a51a0e3408e55257e1d9496486550ca6024434f86a30cfe1a0c36286b5259e3b349698e97032e497c1788099015a0b8c12f92c50a0a0724776845d1dd2148c96ac5df1dc94b4e08a92bf0ca603f40d9850709f63bb423184df09c63b746ee91ed25a316ac77052cf8caa019411a92cd8436074475752cb822a06aa964c65307ee0fec963cee123da3b72962c091252a040295fc0b901864afa961c65308c61414776520584ae481415152c1816a148c0e452bfa4ba39ea95ec0ab05d5384e329806723da0ed470983cf1e894aee12b9213a42618ca36bc6d704ad4ae632a86030bee065c92f828705d54ade3c18696a56b468c39f52b39e8a4ab47af52558bd6495439f52b18f061b42957c1bf06094ab62069284a557)) (q (ReplayFast.packedGroup 6 0xee4017821b1d99054e1fe817d00b6024435087830e1a1afc34f87810d2a069c0ca81a1015602743298153076a0ee41dd923f062a494474b805b1db2383401c815100d948fe0d381951d2e069c0ca809d0ca602ac0d083fd02fa016c04886a10f061afc38686a50eb61bcc0a983b5077647b434f87810e2648fc335829f05a148fe7948f230a1e0dc420f415380b60ff40be923f258e3c9425985ab02a54b1e32986550cd60a7c2568c80a47f194c32a923f1d3949862d58c7ea47f3a8c14f85ab096631fa0d3c1a71ca9054e1d4800d02a604b2917c1a703463952757c65307ee0fec98947858332069474e476b8f0a1dac2f54e739d1a066473b4c79870610da0d3c0a90156069c9904be18ca619545f48cd5059231020d3c1a71d2e066477680a901ea4ae476a86030bee0a2c35b8e7b0caa19ac7398ecd053e2f844b780f918f139ce054809d1cbf195496641a7834e06a407a80ab015249842ec867e9c130c4c1a141af808e03a20d3c1a901ea1adc0d386030bee0a2c73d8ed51c1238340d7814d029e389c91f8e210d6e39ec76a8ecd053e196c32b865506022d5c6258e5f0b863bd272fc0ab01521762710c21d1d5d06be35b8e7b022a05f4054809d0caa06bc14f93229c131adc73d805b022a05f40a881ab0d961d6c34d803500d506be061805b0256194c35f87830d8e06ba6e2c5670bb91ade0be80ab015202743298655033e064c72f8e730d6e3bb474b93191d9a086c015802f02920ee40a68ee100be045498f81ab1d161b2c96f875b1c4e1a6c963806b1c191ade72f8193033e02ac054928b261622bc91786b6915f195c02e805900be3a647078eff25a64944231852f1e02143c45746b79cbe064c75a817d013a194c32a86b71b8a04547048e21006a031c04881490d3e05343c0869500d51ade7398e5f02fa1adc00192928d6f39cc72f817d013a194c32a86b7029202e494953278d4a024235bc14d261605f404893271ce6397c0c9817d0ca61a7c35186a50f021dcc3ad86c50d6a03ec07f80bb1c121adc0d684e31395382670492c71c414c9e0be9325a54e01aa985d28b1ce6397c0c9819f02fa3a9c781805d264a024434f86a30f021dcc36286b526154c960cf80ab0152194c9928f5b23da3d341fd85d91ee54c9605580a907e60fdc7a68f731ee316242ee4e739ce6067c12f8eed25163c0c0918147015602a4051809d0ca607e47b8802f262e0ee47b985ab1eb539ce054809d0caa39cc98c9323a59a3b3298cce070246051c0be80ab0152017404886a30ee61c1498c8ee10b564c862ec8ef4a63f00d401b8e0d258e389a98cce071cbe02ac04e865323da0ee476e8307062a118c1a8930d86da3b62703c6531c0d39ce05580a91ce648be1fe85d9247939ce73987050ee61a8c0be922f00be0242758d28b1ea23ac2739ce73245d49f605580a9014602743298f2523da0ee4791802f060e118c93e8200a45f4a2c12f8e5f032605f405580a901460274329865503f200ac0178149077205347518eff022a0174048869f0f021b140d54e73a516097c72f8123028e02a40518e730b5607fc78285670b024a6c77e4f518152028c9174e7384be39cc72f4ec984be02a40518ec89ce702a405181ff0ace4a6c7398f550b023dda739c589262e3d4272fc123028e067c75a817d1caa39bc945930d1cae017404886a30ee61c1498c825f1cbe39942d58e75262e39ca72fc0ab0152028c04e865323da0ee4731802f060e0c541008e5f0ace4c761b68352a637159c0fd53199d6a067c737930d033a396c72a928b1cae05f402e80910d4a1d6c37982d31ce619ac73a9317815602a42bd85dca62b0ff491e53139d4647b475046b78d961adc0be809d0ca6195408a80fb01fe02e426f8149029a06b2988c66b05a54c3e3ad86f2a61705f404e86530caa045407d81ab01724c2a933c09124ce06ca986c65307ea0fe473291ed1cc54c2e0a68148a6134a3436046d38e6e1b4a983c0c526094c0e9818e90821301340844ebd87723af2982c04d0346041a981c29f1e0d2dae06e80db16d54bf602680c525f91bf63b986fca603074411652ff809a4bf60ca81068e131bdc38452fb818a03ba0e5c16b03954a9e9538090a5eb010c10e81d103cd49b614f809124da04aa8e0c091083e470434f52df817a02ec73d8eb51ca94a2e0328ad49b8b04446e2523184d60c02754c1cf25153a3e02392de9ca304447164e2380d6015470fc68f0d3131de06180fa94770a7c10241eb80ba08120a3c1eb1222051c51d8eb500c6196c30185f70cb2064c93c927318ed1b5e3c286d6828f244475a8e1f1ca228ec03186530caa064c0a3815f1c4604444964e1f922207ac70f81e71d6a180c2fb802b039e49741454e1f80c6196c3298655002e011c02181490296064c0bd4c77851608b456ac65515a928ee4888e1f033a28ec63b46e98f0a1ba2745c181035603ec736d28d0d91387e63b89111c3a251c32a896b0cb6195c18082c725ad387632d80630ca619540a39223018e05ec0348eb5246a38746e2c11b1c9931de4888eb503d6180c2fb865518ee0a14143819d04720b9a63bc91113023ad4478ce6d11e231dc9188ea898ef04549188e72922307ac32d8657122239dc73f8e7b04d609c41808e4b022a2602488ce7f12223a3c32a8e8b0c8e387c63b8dc51b8e) (q (ReplayFast.packedGroup 6 0x109c70781771d320c040a88a3e9d3f3a7c0938ea325163b6420185df1e013b660a992849d47049c7518ecc9d8712bc8d28f409d7b054c32991a51db93a8e0a986531cbe02b42824e5f80ca397a750c4030a093a7e0938e5b15ab3c1c0328ad51de93a6e1f983ed1dfe3ac47ab4e5b8ca6054c72cc4110a09049e09384ad1cb6385472c8f2a9c2b016c0c48f730ca647b47a683fb00ce024434f87810d2a177c7af925107fe244470a4e5b895a12bc7ad4e598d023bb2379c5c106e2019c329892506aa0c1c26f86f3076d2446488826c9c2719fc7684c778eca3cba136c03500dd049e093826d18ee3b22136c12718ee2ce4093826d18ef08ec776426d84da17625abc3eb061a24961b8835284db049c7ad8f5f081e3d345ab8f2b124a09b4941492586e2049c7ad830d07d624947ad83eb00b61a125abc127081e3d341b8830d07d6016c0c480910d461dcc382892586a60b462b385d4824f0b44093823b015a027c259818b00b6194c49291ed076a0f341dc83070ba6159c76e83f925461c149868352924b08ec77042d1824e08ec056809f0966194c77091ed076a0ee41dd83071dca3a7c76e41279672049a094c65500ca086c0108924824f3b2409484b30316049c02d8f5707de024435086a30f061dcc36887050bb23d5c1f780a705a1249632d86590caa019410b821b015e074475e42d1881e3d04102c371040a0734007835326363b82094c4b31cf23adc75092d2824f04940948e13024e0b4411e8e591e550b4673781530caa396479582eb04be3a2c753925f1e31049e092812700b60b44492841518ee08f472d8e97006a4c92492c2d100b6194c32c892500ce102c1da83b907760c1c18a83e700d231dc11e8e5b1d362d5a63bcec9124b0b442598e13025204940a9865518ee3c9411e82eb04be3a2c751925f1e210b4625986530caa0a7c4928021003a008c05280a704360b42709ce131cb23cac11e826d84da3c6272cc29f1e06019456a8eec9c2701344928e1316ae08f476c4e13809a24942598125024e016c32983f91c2610542028e591cb63b0c7924e138966013449286530cb2384c033840b076a0ee41dd8307062a0f9c0348ed9047a3a7c72d4ed98966384c764c40b0bb1384e792823d04da3c42492c4b3053e384c492806515aa3adc7704ebd816608c275bc65500ca08dc10d802f0ca6102c1dc4e13853e12cc092812700b6194c1fc8eb71d7a10542028eb11dfe384c761c067076a00d41dd92a89d7b12cc0a986530cb239e4033840b076a0ee41dd8307062a0f9c0588e9f015e08dc7804eb787f212cc02d86531d4210542028eb11dfe3a647098067076a00d41dd92aa9d631014757c2370bb13a8625986530cb2195473c806708160ed41dc83bb005e0c1c18a83e700d23a7c709823704353a7e02d8e9b86e249ba73cceff00ca2b547704e778a4610da739cf7308c639d26d6c6531df2395c7818f0708c619ac6d64e5b9e563ca470884b31e75384e7818e0f1e0212cc9288efe99cf3d547508f5d07e2054470946a98d52024263bce6f09663992625c00b0409311e329923a96af194c7918f2b23da12cc7924925a5a612cc7814837a502194c32a8925190204bc0618836924b4c0c14f8e571e0619ac23184f492230eec1da478586e2044402a46f38776107a378c11101f91ade08a80fc8753118c73243a7828e249474843a18b560ea2169c25f03f10b461dc8efe84171a3c38b41a7853e0034007812f0742082a0a9c0ab0152176437886b702a64a2c940817d0d020e9c0a9928b0d021bc435b928102fa196c32b865512220b4c04882d10d4639dc74c83010ee60a7c6258c470e0a16ac0d342d387ee1e12168c1990de2054c94589110d6e4a040be80910d4a1d6c37982d10cd639cc781829f059e097c7a88ec285a31adc0a9928b250205f404886a50eb61bcc169825f05a23ac435b8153053e3d4473c49118d6e054c945928102fa3aac98181991ee648f404886a50eb61bcc76482ce834f1e14055809d0ca619ac2e681a703323a8c8f683b91d420c1c18a835306da3a7a0d3c0ab013a194c7ad91ed07723d341838315034d1e163298eaf07fa0fec0cc8804874f1e1474e8e811e5e3be479581951d2e396c04880c30d421e0c35f870d122216ac259812d09b60e9a488c17d1d2e024435187730e0a194c792927d23da097c79188f188c64b12378c153015602a42ec86810cae196c0d4830125161adc32c865518ee23c47488f071e1208a40e7815325161adc9818e9102fa02a405181f91e42097c13882cf1cea1bc408a80c30ee63a6a478c153015602a4051809d0ca623c40fc8eb116ae00bc0e785ab1d7923c635b815325164a040be8ce701221a943ad86f30d3e1e0436281a90ca6097c16982cf0b862444668829f024a3bdc0d5827111e131de35b815325164a040be8e811e5e339c63b809099cf17142e58ce69d1704547454c778d463adc76c87731ea2396c35a825f022a31da7aed2a51eaa0fcc7ae522f8d3e024279dd2511e493c2614f8ad89db33adc78482711ea1054e05580a90bb2054a74bc65307ea0fe479291ed1e45054e77a922f02a63bb2402c8051eb5069e98e8f3a82a7069c0ca81a10cb6194c32b830102a63b6474b8ed51dc219ac2598cd49db31adc73d41538d6e054c73d4e97815602a404e86530caa) (ReplayFast.packedGroup 6 0xb46924814a834f06340c88e6f1d6a3a32094c2d1024f017c3428b568217042c09381290eca1a049644129824e042c1f492e2824f042c093865b0ca6195c32a81290d424c5427a81a7053e31fc64085cf0da23dca0d3c10b0d424c540d3865325d231dc79591ed07f60ed2350c10b0d4208ec96d46a182160fa40a986530d423a5c2828f2a8d431a8409481270cb6194c32b8655053e1afc368d1bd0602310235fceed1c0e042a350c1290216069c0a986531e521a847a291ed1eae0fd495946a182160fa478481a707e60fe47ab8f391ebd04a608581a702a604a498a8ad507f60fdc7a68653100913d60859315034e194c7b38f5f07f60fdc1da91ed1ead04a608581291df213d496983f51cb63c0a27ac3f91d363a8c781412987d23aba085c10b02521a047094129821608f40d381530caa0bac59c825f00b63b9413e8f091cd249f493780c3030e23c2085c1a7024e016c3298ddd01221a843c186bf0da21c34373810b025213d463b8f2323da3c942d583a1001e081a094c10b0dce069c6ee805b01221a843c1870d0d3e1e0434a81270ca604a47948c771e923c94033925107fe244470841298216069c6ee805b01221a843c186d10d7e049c625410b834e04a494581271e023bdc0858f3b1dfa3c14352c04f070a16041b1410b98fa04a494581a71e023be43738ddd00b60244352875b0e6a1a843c186bf009e049c09181530cb6194c32b8dc517c20c048de810b106d3716945865304e214146d64c7d82524a2c0d38f011df21b9c7838ddd00b60244352875b0e6a1a843c1870d024e100c1ff8e151dfe19ac18683a309a613ca373c1a71bba016c09480910d421e0c36886bf04761b9c75b8f29080a17742bd8f2c8dcf08ec9458f01080a17742bd8f048253069c6ee805b01221a843c186bf0da204a476a8127034e13d66ee805b18950ea69688ef482533b5427a81a71bba016c37380910d4a1d6c39a812702a63bd476e8ecd1d7a3b942008eed025219ac1d484f289eb1b9c1a684f51b8a17dc2ff8597024e194c32a8c7f190231f42e68ef489eb3b5409381a70dce3b942fb85ff069a165c6ee805b01221a943ad87350ca63bd47668e5f1db213d47764e5f815a397a373c1a70dce37760c4817f1d3a3ba2373c6e7024e016c04886a10f061afc3688ed518970a7c62546e78dce3ac47664ce7877610ca373c1a71dc90ea628380990ca6377420085ff0bee10dc2e083850b1e37620d3c1a707da0fc41f5923d1cb6311a0d3c5df034e339c945805b0dce062404886a10f061b4435f81230751339e0d3929487533c1c9818f18834f0ea40a98655034e08f41758ce71e1209ac7874ce799ce4b8a0d3c3a9024e016c73c928b1e121044205840f1dd23d047918efd01221a843c186bf0da21c340d383bf074539e61d481530ca6339c9308ed500b6024435087830da21afc73c8eb7853e3c6273cc3a919ce176411b8ecc99cf103c76e43a999ce0ea42ef876487530ea40a9865324c2339c75b928b1cf13ade94a8ce787524b8c1d48f0902a6194c930805b19ce024435087830d7e1b4478c8dc5853e3b52673c3a900b602447668eb7046e371467343a987524a8c942928b075239e602d80910d421e0c35f86d11cf23c6414f86e69e33049c02d8c4b989604ba73cc5df1e0d0ea694280ad02a6195420883a91dd23dc494143a98816104494280ad02a6195473c82eb04be09ac13e837100b6024435187730e0a1ad47998f1924760ea2951c1890dcd4a1694292958bbe3bd2942c411250a062c776523b80b6024435187730e0a48ea942c05b015a102c04886a30ee61c142ea856716ae3b8273cc40b015a016c73c80909e9b4ab41da4f3b9e7649f49429295254a4a8c7a652a59e52100479152a38ca6195414f866b19014a5693e8f6708023d52942cf0108023bf293ec405081e3d12937c411080a3d7a930c5051dd13d3632986551e9a3c0c7b991ed053e49847ad4e15824e016c7b98f031c2a3d247ad4f0f881e3c3a7a4c30d07413cce1a8800d061a040473240eb809203aa774c18903163caa73cc2d119cf1a8c3b987050d421e0c35f8b57124a39e479243b58ca60fa40a98501024e048c32d8f5d1e8a019c1da925109fe46f428b842702ee3ccc6738f4906f2296a27ac66b09ea376422d834f1dd2346c1c78ef0a4bf1e0c386523f80ce0ed291ec65307de0fac40244f58cd613d291dc2d116ad39e60c4812700b60034186812f053e39e2102c091252a03f2093c1270ca6054c10285049d3b194c79491bd1d393dc613e82ea9eb3194c7a8c0670771081610281270822100c7a88f290d023b927a8c12708220814373c5df18ed1a5e01a83c100da1a5c3c187150dcd3cee201840d1e893ce6033865308120ee418a81530a020ed414f82030cb6196432a8ee524a2145c213822d15b60dcc1b68f38840b194c093815324e20812797c377083d081609381530ca608141f485049d8708ec7b84205824e054c3298ec3024e054c32982050a093a7e1b983711eb2145c7ab42059d3e016c0c480910d421e0c36884af1e5e013c35187730e0a0a7c09380ad080608147ab4f2f895e3b82788c4111e1308ec2ec4efb880610447b346e78ca60dc4373841e9d47019c329840907720c540a98501076a0e7416381230cb6195c9698efb07da0db47809251237a)))) (q (q (ReplayFast.packedGroup 6 0x8e4175826b05ce196c32b8091028e0c12048c1290216054c32a823905d609f4945809125123c441d3410b8252054c32986550216019c3868eb5029600b41dc80ad08120bac95c825f034d042e09481530ca619543868063029600ac916870d02a63ad409482d30eca042c0a3d27924e617ba085c0910216051c96a85ab25b10b4e09481531d6a194c32a823d05d64ae412f8e59034f194c32a806302a6052c05c9265029a3ad404881a71d16063c75341a79c9a06147374091825202440d382d187521a020d3c09100ce054c32986550e1a052c01683b9015a0fa40d3409182520b440a9865504720bac13582e7009e196c329865705a6018c932814b25c202e418281bb015e0fa41ae809100ba017c1da435d8252054c32a823905d609ac12f86a30ee61ad41ae8e5101f50d7609481530caa08e494342d382520b440a9865504720bac135810b1cfd0b4616881290216051c16985c50ec90b4e16883e925c604a2168c10b028e04a438681a7046a08f43b292d11d99069e329865500c6054c0a580b9005649940a68eb502520bac95c821b04be3874402805d01221a7c35187810ee61b1435a81ab01f63932094c10b02a6194c32a81291d024bcc0318eb5029600b405c80c7034e3c948f683b91e4602b41f4840b07fe10241688c771e5601740c786850121069e085812925e63a04329865500c6054c0a580c71c62044405c801f0056051c02f8ed525163be42d58c7704760b4c0d3818f1e223caa0d3c1a701210b4e1f483f31d863c8a0d3c6a30ee61ad416980fa8253042c0a9865302520d74027928b0752069c32991ed00ce0e7408581530caa1a5c6238e85029600b41dc83ff0bbe3d1234bc65300ce054c32a86a10d2e052c01680b9018e0ee41f483ff08121afc342809100ba016472b8f031c1e49e445746858d461dcc35a85df1cd21a147af46bf9e0e39d47248f6700ba00dc0888c268d2f042c0a986531c964a0474883fb01221a8c3b987050d2e3d6418383151d060db41a884630a0a3a32350c1531d6a1a5c7ac802d020d1a5e0858e9107fe4a421d4c40b1e11069e93881a686bb194c09491ed1dba04a41ae865300ce054c32a870d029600b41dc86bf07fe3b921aec10b02a6102c7ac802d244639ea094c10b028e04a434b928b074e3ad437981290d2e4a2c1d386530caa018c0a9814b018e02e4016802b1d6a0ea43508f411cca38dc77f8037022201741ae809107d24c542828f5a86bb013c34f86a30f021dcc34586b500aa03ec1b3825f06b91a86094869725160e9c329865500c6054c0a580c7017200b40158eb50752017c350809107d20fd41fb92368d43042c0a3928b0da2013c34f86a30f021dcc34586b50d4216ac77e8e29259e00dc088825f00aa0d9c1aec1f9015a0d72350c69f0f021a2c0278e491eaa00dc088805506ce3ddc2c083608d2f0ea408581530ca61c3475a8697031a069c8d28e628d2f3b84094870d0d2e080c35083f715a91a86972805f02a649940a680910d3e1e0434a931f00d638847064697906e3bd21d4c1290216051c1d4928b074e3ad437983a70ca6195403181530296031c75a834d1eba1a8434b8eff1cca38dc02e80370222024434f87810d1601541b88e9f0e6a140234bc65302a6141402f80910d3e1e04362868b0216051c75a86d10ca6195403181530296031c932814d08061cd43c286970b5648d40d586e68d430e9c329865500c6054c0a580c701723ad41a68f5d0216051c488805f01221a8c3b986b50da21a842d58e730de23922350ce290d423c0a368c6d11ce9244677f8e651c6e3d6c02e811111e3118c10243a98252042c38683a9034e2f8435f8734875304a438680631d6a194c32a8153029600ac05c80c707520d347ae891100be3b821d4c655015a086c1d4412982523c2409488f10e1a018c0a986530caa052c00f802d1dba0d942bc8ef091e304a4784812911e22f8459c8ee097c3042c0a986530a0a069a59cc3f300be194c32a806302a6052c06380b91d6a244604886a30ee61ad472a8e2725861bc2478c1291e121c360858e7a8253042c0a986530caa028405380ad07d2104420781a711e23ad40a5802b0172031c0948f411cc638d402f811101221a8c3b986b501f60b4c76e41298caa02b4050865302a623c40a5802b018e3ad40858411034e1014053812903f6159c2bd870d1ec51e167148e571e0200dc3c24129880a3b9477083e9021610440d380ad025123c60858411034e101420783e9015a3a1c74481291d0920de08581470b563b321d3c10b074d201672b8e8b1d311cd605680a10216051c0a986530caa100c77d84091d123d5c0a585ab0056086c780470d86e20fa405680a1024e0ed47328e3700ba00dc0888c228d7f195405680a10ca6054c0a5802b04361afc20483a88de7063473a8e650da316ac72b43a98216051c1d48ecc8d7f3ad42fb834d0bfe165c32a80ad0142194c0a9814b0056086c0169265029a0dc420a83e90216051c0d38413076e0eec77686bf1b5a0174048869f0f021a54389841f0a1e01c436885c10dcf3aac93c8e188da3194c6ec84e31b551afe08581471d9a0174048869f0d461e043b987130e0a1bcc77a46a188c61bc2342c4630de238ea27ac7010d150b4608581530ca619547408ef900c60b421dac10b02a6194c32a8e871dfe) (ReplayFast.packedGroup 6 0x3dc60c0929701fd3d9e2d88f63858e080c1584f5f85ce0aac74445cf85aa092c15844e989d2173c3364f5d8592486a472c08102f5233629a854a917f171c88248638ada200639c873e81e719dc33440ed81e6005c07647e78b8619ba375c7e7117e1bac47288630c1a194c40088cd0cd1222e11a82e8900320042dd888a919b19d44664f5b8a920d2e39e875486830d0400d834a91d302cc04348e3808a0f4c18a8342913b19242fc855e896b139c25a46eb8dd61ddc3a988e28fcf1f9c26c889c91c723a402f805d11c53d5e040813b02f13d5633c85289e8318142af855d00960c5c1a148b189ba485a375cf41113a11c445846d98dd61b6497748e391c616ce2e185b29e9b06fc17f4f49827613027a2c54100613d064748f3b8c2618d279cc23505cd3cce30787109e53150429f8030919b3ca44664f2d857a19a2795c1bd036e02ba445cf2b1115218e1618862917f22fc265889c9e57135c44e4f2989a22272152c24505493c9602f805d1e313c8e3bc87549e3314dc2da4f0f846a0ab49734f0980c202c40574f07802e079a782d1f7058602bc03081769e070c4c1bf91e29e0301140424efda47e3d4418a83e69df7011c0f64129833202d409442d380763be416986b10d293be60ab806a9def183c0f64ef58d4e0c0c1674ef1878a00f40374eed878a00f40854ee980720db41a98ee589ea0152770c19b019a050a76ec5bb07c93b6604d80990bb139fe0358e7f03593b362ac83489d8700f41e4806e9d7b050c93180d5097d3ade02080ee8b0f100c28145838b06161c305431f863e0c743054eb580ba49b2758c523085d3aae18c83429d4f10041af4ea387020d7a74fc15103553a761f7870a9d3700d41bb83c91d33015470f806c9d2f068c0864e8985ce0ba415f8e889d2302a40e14e8d8a464742744c24b23d13a1e16c80ae9cd306947344e8586120d42741c107005a478a740c1ad00da39fe95b86c69cf30c641a34e7588223872739c27f04f2182a737c40d06c939a611e91ce9ccb10341b14e638d5e1a6272fc1a11475396e1898e57881a478a72ac02b01dd308e34786af251a308c02a4e5189a606b2726c3c900d9392e1a385b707c5392601781ec9c7710048f14e378a2606b26eec5591bb938d626285048447089411186689c630bcc3344e298626478a711c6470945038e96b80e28203118c0804e218e1649a270ec23d0bb5386628b84369c2b114c0724e13a3e2079a708c0fd261204b2706c31306c9381e1848352845710041b242278456199c1134ddd86260e041a34dc5808602c41118dad82de020a63ec559068d1da63928768989706843414c47805603c2613c0b307b2021a611c0e508de03f218cc319062e182a5f0c043044a0f740434b6f83161c2a59cc23d05d12b5605a84309477031408349258cd2155c11281e8915f0454457428980824bea140c2810bfa0a223c4c05f24d51e0e00d91c882170164085412787e6049a3c0c05d14750e8602f83a08ef7017c7a4477387ea4a6a3b8c0591c451dbe30691d28edb011c8f547678caa47ba169c18105a51ade0c086b68ebb0fb4492426d80b209b23adc04703cd1d5e30691c68257016c095406f80b201ba103c05d040d04b602d812c825f016c097406b80b201aa1d2c05f07490e8e02f83a280db0164036407180b201c2104c05d04111d363bd876c8e871dec3a647238ef61c8a372c77b0dc91cf63bd87428e531dcc39446af8ee61aba385c781245d00463c080108df31e0438546ed8df21bb236fc6f90dbd1c9639e87248e3b1cf438e47518ece1d5a3a7c7670e9d1d163b387448cfb1e2433e47498f121d4239cc7890e911bde37b87388e331bdc38c46ff8dee1bfa39bc7370eb91cae3ad872a8d971d6c36546fb8f061bea2f5c7710bd51da63b785ea8cfb1da42f540118cfa0042488c29f03120b3a457c0c324f51a9620086a4906f01948fa46518c1a194241ac60d2395201605a91c48763019c1d8408b80c2022a043c061010d157e307855e83f3013c0fc43b380ce0eca1dbc067076d0806027820083fb013c0fe41fb809e07ea0ffc04f03fd086e032821a84270194109421580ca085210bc065042d086603282188567195415946498c1a1922260c6530981130e32984c2898b194c26244bf8ca612fa1afc05106bd0436026810c810b0184042408380c2020a044c0610111041e02681068abb183c2ae45658c1e15922b0c60f0ac1158e30785628c971834325464f8c1a193a326c60d0c990ae632a82b8856b195415a42b18caa0ac20a2c0630289050e03181428293018c0a444c78ca6131a1b0c05106c10d8e02883628f0b0c6c8eb4735809e467a388c5b70cd11c3609081ac8e0b013492d46f587b210ca379c67b0cd11bc62dd82c104511b9e41a8b6e8da306543414105809a065408246bf8b7608a235ec679058246b235ac5bb07bd1a8e0cc91bb0582070a350c523038d1a7e02080e88d2f05ac02080f28d0b066428c81c486cb01441b24681833214122f7c5190773066428143b5816a10ca181c7370de90bee181866105f50ea637b8710874f1a541aec7810d790b4e05d810f01f50b460e781ec834f025c04d850482a701948d9414b846e17720a3c0650cb6196432a9275042d04a620180ae82174a9c03740918122042c1688128812304a408581530caa)) (q (ReplayFast.packedGroup 6 0x4a748ef92a1000e03f29b1c53d0abd4d862d485a70a7a158a9afc5350a914d762ac8efa8b2b484412e45918b2a17e42c8534d814602540e4533786da44da63ec023002631f2954c01f0026059c078508b8ab24cda7d4c059006a4aa2731c1571cc53e8e7d1908b02aa3ea27d1c157029e3e8a2f4c5e90bca11929a4c6130cd94cd62dd808107cd4a9e18683a29cc701b473180e4a50303bc8c3520f857e4d2228ac5150f7a13443d95199887a483a8c3c04d1fe541861b883772265145628a90610c8e013c026801f0026415408880ef20114186027804d20c2007c00980ef009e0444809507d8c520a34953483fa50207b228ac515082a01440269335230e4d34906883f07321eb4417919910ea03e483e483fa69a48348c39335009e01349ae87ad105e20fc82e535d8b3e4cd49ab534da66a1ea40518095039242d28c3d3350a2a46640288371230d4cd628a841500a24cd49a68398a09b117c8264ee986123ba286ac051009e43529adc8cd26b349ec12b50b5809e013482e811521694d5e0278013004207b486b5355809e01349a9c119023e3f6a9a6c051009e01340098021266a167c0f6934d26a3413422f90d4a69b004c01081ed009e01343dc811920994cd699a934d115a123c43a534d88f211f443d53358f7a1eb423a87b88a2b466428a804f223a4cd49a6534f8df60cba9a6c04d009e417a99ad33502321ef423687b2a66b1454026804f223a417c08c87b8a333029c05185028a2b029c05185030a293fce7f9811502363f7a7f9cff30222411a88cc01f002603ba28ac5152332191c9999118a333145499a508383920b0c0e245158146029c2819199009a420c05180a70a0614548cc8111003e004c077903aa333191c1c791548a2b029c05280a30a2a4d342b3934f071e176c28187c70b8e46629a7c5150146029c281864726694d3628a8647014e028c04a87c10b3a10dc2819154a6972354453c4d1114d145605380a501461ef43e3851526961e843d48677254e17ec2fe8503269a0bac26484d50f763d243ca534d8f7a028c04a912d05921e8c15d82b305fe071409d84c90f754d2e05280a3009e01341408629050e4a9c12582e69e5b1954796473b8b8e19b228ac7c70c8a11ac3de879d0f520a343d082430a2a481c36b878a8a2b090c16382c90f460aec18081a90a2a1b5c39d48e5858a23929a4c13b02e94d1e9088258a68b4cec1a3483f81f221d23eec2bb06011f2e3e587dc901720fc40580df0f4544660279118a6871f043d6834f0f714d0602790d0a67f22b499ec4d111254cee028804f267314f42c95337802600840f65335a2aa4cce0538095086d4cc600c81f8800b1a44383837106a2001402a532f83060b3a996c24b26570af415953298336041a991c30906d60d42990c3eb077a0e8c197870f8dfa1c3a1afc40f06bd4c7e2c092608bbb026c04c85dca63b0f4c98dc31507614c6625c9220a62b48740fc531381064c3615f8668a61712cc09753098646182a981c4bb237d4bce0248348a5d3102c19183b2a5cf3cac29752e1820e0a2a2e7c2bb0b9d4b7e96f92e1121a037c53e52e181b603844d552df9286285c06e8baa8fbb1e543d980e10f391f2e40b87cb01be1f7240bc0dd01b6205a800d001200a117c7ec52db8caa0aec33451e58cf24792115c39704560e6a96cd27b04b14b5e195854ca5a74b4c3a2854b0bc6179c96ad2150c654b4e36d877d04b6179431952d1832e472a3b2c765047a1752952c53d25494b3e2e18f5b8a6e3d6c2d752cd8a6e1cfc3a485aea593170429c85aea58f0b142dd808104594b0e19a833d00614aee022808aa57343dc1b690f8a56743cc87d85ab22094ab639e8762a557189c953c6770c95392e72583e0a54b166c2ae52a38832178294dc06700c6130a94bc4270a614a568d1866e9fd73fcc7f581511f094a4606f928984b24a1e36f877f0c694a1616092838c1e4a062dc8668a4fb152c93dc7450db549ce12180db04b13f7612182589fab018403181788fa70b0c03080630fa5225e12192ba90633fc40a88f7e8fcb14dc2a547d3837e05da38fc71f05861ede0308025002a018c3cfc0ef02f11c7e3cf871f0fa61364418479f8fca225c3cf80e10f6d225e06e80db10351f963cb87cf01be1f8238fc06700c6225c26c84cb0faa1e5c3e787e50492096426284c30daa10ec3f184dd0e3e189407c847308cd225e012801501d249cc03280630f6e210c40d824904b21b5437088970c4a03e41318fdd053e3f5293cc625240149d600a802703cd49ce04e8025021949be00a802703d949b621b83e29c3f00d402a8e1f04d92036070880ca4d71d343c652698466075c0fd5265808a021a0eec1dd03be182a931c05d0d4d49860e781faa4b723a416280849d470c4c751524980be0fd4385523d8c3619ba1e8c3d10cd148ee0cc80aea46f148c24f5235881e0d8a3c3c7870ee948be2a791afa35e18ca2a6c5370a9948b60258e78a4373c8c2d851f58d0e1df2772cee506a147be7c881191ef147ae147864ca3af02d40588f8ea3a700d41e0806ca39f12cc1d1412b830e030c0954e15807e38528e5c065046a02ba8e3c23903f11ab61bc84530d5a01528e2c0bb01863dea356c6ad01c946ee0699220a367012c8d6c55903d946960258030a33f150c7bbc62b0c153dce0cd80cd0219) (q (ReplayFast.packedGroup 6 0x4e3c04393998032006c9cbc215015a0eca9cac13b09854e4e09d84c10c1247a29c8c05b00ba0a929c7c0990136085401783b2a717103478153898bfa0ac29bfc8030b7223629bec1bf0a5d4dee0e781f890fb126c43e832d10e54dde1258282902b4ddc40a84d710314dde2dd87ee81cf114c07353718056005c0f64dad816236b29b7c26903f94dae0e781fca6cf181c2c9534d8c120a1a044c0b30111052e205814a94d3132c5345345a29e45842d59124a6870cb42a64a6989b2135c53453338c42185c30e8dfea633269c2678906a5530dc47d751839a5634bc2e08d329a57171c2e18d2aa2df18ac29e858ca2232e3c67e80e114b940469bb9010a21f035498c505f8c160c642a28030a0b7184c888505786160ef41d1483785d60ba415d91e886bf15e41af45d583ae20da280c409097614022e9c5d3015a1752822c5c70cde1e34372874304c2179c2b64f318a6a23342e388629d03011404148ad88e611e423f8d908f5307148f281c28deb1bd444c847711251bd62418471115912969b38632854f1ef423687b882db01340b6804f094a0a9c1b9905c82db1294153816d06ce029c04a84370f5105b625282a702da3cc428b8523009e013437a8e81030a417a740c04d009e411237ac523009a013c822836d06ce013c0268e8120ae013402786f51f313a0608d80370a0e3a041dd936a9e630a9c25287a9809a013c1b8905a894b0a9c1b683711e621294027910a894b05b408882a70f520d9c25282a706da3cc43d4804f0a2e443c0b6811126e20a9a8b6c161010912968b784a49e631ea479892a902da04448b6516fa6e214528b6c7a91e620a9c1b38023002645b431f9345268545b61b384a30f514446344866ca16705640d6508b8976051283cc1e70ac5416621b90418a4219a279bc1eb0da6498a3fec44b0c151ea6153837106e61ea402791168f530a9c1b68373009e443415387fd02da04449b8904106ce0dcc1b68f3701224dbc28d87a905861f2a820c2a706e6013c88e47fd86ce029c04a84370ff9403636581b28deb029c04a86f49e630a9c1b6804f21ee1ffc84593409c330f3421947ff809e440a3fcc18f08c603f2153c367014e025402882a70ff238643ff90611cee450a70cc16d009a01443fc906702220a9c1b3937d228a4ccc28e937f228d1fe63fc87ff8ffe422c86a47ff80a2013c88a47f9854e01441b387f926f638647d747f980a205b415387f9255231f23fcc05106ce029c04a8e19201a3cc421985b70b76410442c87ff0ff20cac237916ea08306fc3e54f31a01a14741b3805101223cc470c938120813cc61b38e8d1e614106028804f2082444c028804f06f24422820c52326993ebe8b88377230931f663e837b06f245b263ed16f06ee460a611c16f0cd10a9e1538051009e42ca153c2a700a2013c888836700a2013c1bb90d5221231f488a42a7814a028c028804d184606040bf818320ce41048388faf05da0a9c1734faf984606040268051030a41e4730816d0236024406c8367201a146c9c8938902f61e52611c367014e025421b816d0236036404a801327261b247d7938f1846496c3ca8013004223940f390d498474e3c08d803700a202441b3804f009a416476d80bb18464e2c8894faf82da00dc36392b706ce029c04a93951f5e339c0364faf80a2013c7d7539580a2013c0ab8faea727141c0b6811b035a4e460b6938f829a1f2a9c6c15700d91b0635786c09d03055c7404e638076398a9c5c5210cd24e260538095270f0f6c21953858c6e402e8fa85e082db0144027816d2232402a70cc523266522ae29e855c82db014c70c816d06da22ac9b8c4630f7122ae027804d20ad05b600f801301de013c809816d1156191c1b385a90ab24d760278ffca553191c1b384a29f53171c2b548ab86ce4dc40b68e19014e0254028804d0046004c9ae936f06860eec1e683d91156406c83391411f82063c1fa843700a202442918521217e19a49548fa9213922ae9c2935d06ce02440b68e1909ba013c02693331156118c82a48ab8046004c1a183cd26de4dc429086692552130c44984cb11554e169ae836702da38640538095009a3f7c23184370a46461c3dc5383a0360dc480e535da6ba446480e535d86e2014488c901aa0570dcc1bc913282db05b43fed02b009e0dcc1b8911682db38649ae8367201a0db41b984dd014e0254027804d201e4174886911f02da118c3fe535d9c32403426e8367014e0254028804f009a444c805905906f211740b69109222a1ff6219802126de4d741ec82310ff905b6330816d0a594e0633c866905ee14b29bfc45d0f714df69be837306e2454a9bed14506f6450a9bdd17106f24622798cf4706f23cc29bbc37326ed4de623188aca6ef0dc48c95375a4f6153a9b5c36726d53cde9b88f36a6df029c04a936ea6e71e1c97c416d803e004c0b680e8a427484c7ee53718046004c3078346a6df0f5c219536d8276092c1594e19a2323862943d28725dd40ee3bb92111fb940ae028804f22260dec8885011a30a0dec8c44e199c320144027900aa01b0d9c9994e1986ce029c04a837106e6403481b90331c3240ea806c367201a4ccc1b683712056422c801500d86e60dc40279011201a145c027900ea023013c808536b814e02542194fa982a23ea29b4c63126cf19f43ba53658e0e) (ReplayFast.packedGroup 6 0x16dca09806100fa01dca52949127820afca458d7f0cf60ac417a82f30b9e00ac08480ef27aa3fcc26884c9134d4f562db907927a95236083828093a33fcc4e889d4a7ab35fc33d85b7057e504c030807d00ee4f042e794a52922522c01593d505620424077948d05e60bd47f989d2a94b029c9fb843707bd4f5633d85cf0056094408480ef05620b1c17982f51fe64f544e8c9d3277227429e0d3c1014a0844a4854a3857e1814304844b0ac604dc3b35079805e006c29f9078a94346ac225549f8a7217042d8549d8812140aa4dc5c30c3e10e25dacbb5178e137c5df4bb589c613845da4215814a08524a0d49b128211fc5db549b892211dc49e5499857e517c0ba8179003206ec0435497857e5224159819702e9416e5e08bb717962f3c82d8bcca92b0acc15a80652915524e0318065056912362488477091a262aa48c2bf291600c4a47c13728bd5236a46847f09263422a46c98d08f626daa45c25104a600c2a44c17502f202c40e45413a8260f9292cc0e524b206b2a43c31507655216307865504a2150430554838b864d22805d00b1e75520629c85cd1ece48f2327c5990c9d51fe0dd8300a8fb0b5412592e0a8771574a1d8564a8f7171c2f054798b26163ca3bc40f23c551d605481a523f54fb62db93eca8e7107480592f89aff183c2db930c89d335fc2668d38859b170c30f92f905ca1ddc3ba82cd0ea6468c2d985af09d251c629d8f36a8df139c336546d8b8616bc2f1866e953f2a7c26884d515012a7e6c784d9153d51ae9c9938f0b6e4b42a34d46909a213246c25469a8a2363a82fc6550062094482f53778b9e0b549bb5467862a0eda61ac6130c3230d2a32d1b10eee179c36b54638bca4d62a30d27b1199517e8f482b3046a0852a2ec0d91fb949f693e825c9b07360c2668d3ca72f17349cb924f2479516e6c484cd1a85480e3068655049618a43054b27965a2c8c5818b2724062c7a9e0d3c10429516659084c91645515e2218b1e94f7515c26484cf14f5515e6bf84d514f146be8d7854ca8ab110c6bd544fa72e493ca274a9189b22a425cdc4cb09ae2e6aa29c5fd03f2165a9e8c0df27a14f062a093c0a8a3132c2688dca9523132c2688a90a61b19549864d538996135c6a9544f8b9a186c336544d84864da26a4c4cb09ae13446a44dcf899613446e7544b88e236d2a24c0b10105511e06e894aa88b080c2e754438496173c16a8629051a1754141544185c2472a515c4d1145550fe3a7856aa87b090c311867c9e8b15942af833f1e89507693d825ca5a30afca0e83ab02764e4c26086050c121d9c1598563046a0f4c19f821502ee1e7c01092d0a877181c3b35439849618ac143543788e2121c684543581be240a3cfc0770f3d4dde2ea9376a8673d8c33754318c2a18ca9c9c2bf27254c261909308a73311c42418daea72f14e42e685aea71f4e5c9cc938f057e04ec3cf542f8dbe096aa16c40b015d50ae15d824b05aa0aca9cbc02b005a4e5a535ca6b2856299c2698a7aa857135426d8d3894d7135c26884d914d550a60218084a84f2a0c26d8d40a84b327c26d8a42a847090c12b542187fe14a2a0fc3ff0a5d3fee05980849fdf3fbc7fd81511f2d507622481410981506e1ff83b2a33f1954125919ea8330c6c20383b2a82f10fc21e8da8a82b189c2cb53d1a7a218d2a09cf5107fe0f9aa08c0ab05d1416e2e184e720b5503e0168f50a81b0b04079540b8eaa1cf42a6487f82da21fa427c16d109d50269b08564a80f00ac016821b015a3d429f8c0a901564fc2a02c19d05cd500e016801b01dd50062648cb2a7ff0ce499a53fd885202ba12cc0df04b14fde01193f6a7f7183433a8668a7f304cc0bb53f7814e3d423c8c7910cd9129629c861509494fd619183150ab94fce0ef81d10abd4fc610d802f1ea14fbe39d8e479c8e1e329f6c33925494fae0cd80cd02894fa605a8436a7cf166429e93daa7cb038412e48ab8b3222aa9f1c75327c31d842f053df883a178239dc61b0e754f761708284a7b7189c2c653d98b8e337a9ebc5c71b394f56691805313a94f4e07080df12294e8624293a0a7a316543bb434b8a6e0d2c96b53cf81c2037c48053cd803607b29e5c5ed0cd14f2606f896aa78f0084052821a81e7183407945b5815207221a5c34b0b694f162e08da08f0f1e1c31a53c38b86416a9e0c1d10ac54efe2cb858f0b3a478a9dec427093614a29ddc3390ac54ee62e1922aa76f012c1f353b586760f9a344c68925d948562389214a07740ec8d052158486038490a91a0a76716cc2e193b18ea21e3c33753af867e07942b14e478ef24be2717ce3f1c5e19ac72353ad8b8e48f29d5c33f07cd204e0b68812a753184c8d847d982da1f62791cf230b654e9e0b68870a7470e3c9d153a583ae08cc10d53a387061642240c481090611b468853a1890211b44c5539f88ee26929cec1d103d9480e2e69202a62719549894f5d8c3e3d72766c04b1d993ad60c48eb481cf00fc0734fa98c363ea2990c30b26414e6e02c92a0a5531054954530b83164c2a9c6c03b1df112d622184b49eaf0afc7ab43a187ee0e823bdc3f30ef51dc601a8770a6df07649b7505787d6415a280c19f0a014ca60cf908aa51700ec9c6525b819a4ca259cc1a5167139f6059925a8eaf19d43ab4e7b80b6017473e928b1cf5443e0cf910ea71f))))) (q (q (q (ReplayFast.packedGroup 6 0x2cb2936d26d295a532c10a82bf0276527430482b323d2517c010820305b20b1c306867725b604ec2de91f723960eac9ca84dd09a22ebca67c5c3298553360918174a99713445d954c984865322a63d4c7159553269359348a98f187c2e1866d298b4ad43f254c3a96e493c33954ada0b652b2a60c61d0c3e305aa5fc4c9297b134459054bb89c2138c4da54b98b864ec69d894b78a6e16c2a5ac5c30b61416e82d949ca71f04ec9c784c2a93b04ec15f8f49098a1f0ca4e54b382760afc2628f4907561f0c28154b187aa05daa57c4d109923602a56c4d1295949eea11927b0fc94d669ac87e4a95b132465854ab89a22eba9fec5390c4617042b6442188424ff2a54c24326b5529e18f8364a4070064015920288f305d475b817688eb11d467b8479131152962688abe891f123c68484731319528e0688108a933102491f549787fe48faa39c39d07bd51ae1ce832507bd1296252926d89a213245d3448f88de12244db447588ea123c4d244a59752132c5e04215857e085425286771afe525c09d926d28d6517ca4c8e5580323952a35c13b057e182412984c508120ecc00d920381de456a82dc13b057e51ca4e8d15b113301140bc44a5842a0afc2529497027649b44e884dd0f86145482d88991116182412984c508120ecc00d831528d6456a44cc13b057e08544e8824b1132480aa48d2c30ab9352626484d11b112c562ea826b0561129615f84a5162a04ec9368d490f86222c3048b27a93a131258ac4e9094b524410a8b15292e2c9c252488ba3d2222c1594b279afe19042cc85d30b3e39942688b26a943186c6865497962a516626894589a930afc09d89d1042a092c901945f089200640778d48a9232c542688cb8a90b00ac017844aa8eb0cf42b054738c122266224945f00322262a35cc1b0ac150ee29c944f0e9a0e74a1d4b15842a2bd433b8d7f162950ee21d84c49abb364c26b8d5ca7ab4f540e44deb8b8237aa82dc5b7057e50ec19c833f091a416aa1bcb2309962cf27b3c7610ebe1d4c8d1866d0ce6178c7b353f78ec21d7c3a991a30b663d8ca3653ab89a24eaa9eac09b0a054eae2698b96973b2ea426b8b9ca7134eac9c453498b86187c3364e479c8e4d229d5c4d1275547ee17491faa757134c6a053899b22135c6ad533b88120eca10ac21525a32c5426884d316252c5659184d7162949b609d946b0985486e11d81f8a3e3197c2b2519b8a7a15826a4c2bf233535162388d4489d33524274519ba8be00648adc17502f202c404350ed8b861782867c019005e0d0a274c4e909a6132469b4f778c1e14f47bb507999d6134c67d505f8bbe44fa82dc2bf13a216dc2ae855f066e47c4a485045a43618ca782c5b700fa4eaa6e6c61f0cdd34862db801b00fa0cfca094ccb8c3e41124e8c6070a82517a316c4d10c59226607794968f7713442658cca842b0afc10a813b094a1f0c2db85030142029c1d5840d08221eec262833706720cfc2fd86050c12112401891e90baa4fcc2cb85a68f870274a3a47bb88060eac1ef44a58b6e4b449ca448d80c2019c04980a124d90bce0b687ac842b1eec6908215067e0bcc00f80ee85e735fc19b833f0f860bcc031809d013e028478242f3867e0cdc72a9490842b16dc69084a50f760ce4240849d067e0cdc6bf82bf1faa123410a889905e6204c3de44a589f61eec19c8481093a1564252905b176a43b2252c7bb094a123200ec063003a52523e1c2bf05ea057c077801f292918b62658dcc894b0cfc15f84a50c5a517c09b80ee8c5b094c07744a5867e3952246d15b1a421eec19f8339066e35fc2db82bf1faa123410a862d05f20bd49c484a48c5b16dc3dd8337067e0afc7ea848d042a456c6908d7f0c5a0bcc158860704a2079c2af462d857e05d47b985b709f60ce424e833f066e129424085fd0bf218b42af4215a7e60852316c2bf1faa0cfc19c833702f60f647f9862d2922014480887ac8c5b074415882c713a2464c867850f2335129615f8fd50b6e35fc83c9491042a007c04a80a727ee4cec2258437094a0f8c8c3816105ea0ad2246c2bf1faa456c69084fb0f760cfc19c83371afe15442ac848d05f20bcc0ba817b20be04cc03b88e307b21f0c2fe862d0aee15f41588413106608523e1c5510f86169a246c7bb057e3f548ad8d2106720cfc19b8d7f0902123417a905f27a91f0e83c9491003e112c3e150798056112ca42505f809e17543ded48b0561123619c85590aa20afc7ea84fb067e0cdc0ba94a102f604cc09b8f7300ee238c1ec8ff3094a1f0c2fe85770afa15fc2098833292212343de48338042078410880ae8f87183ca42905f23b6013c02880a50bb2165a252c62d290a5244252848d90fe1f0c3d687c70b8651ca240c833090212344d888ad1af520ce83c943710654f563dd8339093a43fa9e0c4c91b0d456e2db8d210f760ce419f8337057e092ca1585cf117604cc09b85d528fa18ac10a85a727e5085610a9490a0f335cc6c8847b19f5348633d8d7e9177018c013945e913313ec82d8bb522b520ce690846f1b651eee6bf85b7057e4f549f6867b20f2504ca51806100fa4f042e7862d294a521400f80ef052a079c2b1860728be05848c387bb09961eca252c8d3113222ec4678833119610fc12184a4a94b16dca0994a300c201f4a429490a7ab4f542db9078a7ab) (ReplayFast.packedGroup 6 0x334e2658cd0965f077c12582530482334c0df88bb114a04ec5978b21163e2cb427394c699a7077c5778cd30ea1354633a849b23d52cbe2658537165e2b3c583843d0c4a495496b4cf383be334e33a82bf0caa4fec12585fd0c1204ec7a484c507aa05dc28c91ea96b31d049f0475189962bca258c2bf2406517a221c4430be61a24258875109ae35aa3a8c2bf027647a410182b3058e12c49c784dd299e135c6b744b18d12368c6d38d7b0c3a0afc09d82b323d20b1c10194b88887110c2584673857e04cc3e144b18ce620cc2588da30996376a258c673106612c43a8847716b2132c6bd4b5989ce132c568c61d0a6e2ec42e1866d0f161e343a994d1296e5114609475190662d02258c4b11b4d19ce6728b2b0ce6132c669467396b2077c15f813b056647a41638203046a1e7c27c82e1272a0e7478c87510f1e1f9c2f4c61d0c3e3072258c4cb1bbd110e6f581df0962510c41988bb0266110c255cb3f09962ca2221c1bf114a17a433984cb037e19d415f85c30956110c2f08415060a4df429886470a0a104420683712319110e5fa8cf71312187c273844301f24bb49a44673964206fc4528675057e170c583832b25ae378439f87410406468c3b082b10bc20b1c20a867309ba4df22f4cb4309962cb2258cad1099632e426581df119232f429b84cb057e170c67984ab0bc212c458f861d09ce19b43c5878d0e821dac391854d06d217a2255c5c31ece12ac9fb4cf38b86132c64786750776141c0a6849b084e4ef445281990a0a102420883e92322465425790a9083e058438a8fd3256e01c2568c8c9167e2b444648cb103be0afc67985c319260cac96b8de10e7e080c8d182b1058e19bc30e8b2e99e7170c33a93bd114a0664282840d082210241f4842709360d9c1dd8507232246548c5830d083e0e8c5e4d25f0e292b464648b429163189c45848c9857e04ec3a682b305be0b843cf48bb83be06fc15f8478916319d424d859d0c91229633a849b252d20ce15f813b05660b5c16c879f857e22ec0ef813b28be47e401080af075613dc9ca474d9bd6077c15f813b111606dc23c46898d12132c2668d408d13361c26b8d508c6b0cac67945f3857e077c32a85bd27f512c621f945688ef10fca2a42158856108c05741df8c6a11dc10a84b10e9a37946c58de70c26077c1208bc9252227320efc477096208546c584cb1b9204ec26b8d551bce1d346f282bf1bd61d9ca2f91e9003217543cf85f302760afc8f481df05660b1c30988c905c222c441945f388ee12c410a8d8b099637245e484d71aaa1d346f28de70c26378c6128d950be518d623b821509621d346f293991b1512c623b82150d122b44a57447788ee18d44528d8f15a25142166c5371b5e4f0c25882cc914b229423b944d25e111de23b84d1165111de31a8609293a229429b824b08ee4ea48fbd1f716594da621f9368a89b2b4431a544ba8c6152a31ac689168e1a24452863525e31bcc6e746358a6e229434482bf02760acc8f482c7040618d49d4944b1b2518d65a586130c694bb697884668d131324344524f84061d4ca5b47878c261e1a379c6130de518d631a87770eea1d4c8d18f19242e0e7426e84c28d13532ca5e88a5057e04ec15982c709a211dc3098689163d11de23b8483163d1bce29b91b08be71d3415f86550276527415991e9111617cc3e1819709864e3c0bb83d50de522c631a83ab0eea4e548d188b0a3ef2d0c21f8ac51b5e2b5a452c74d042a50ec3a68b4909a22292568c609293922963a68d91289a2ec44528c1315a250aa452cda31b4e4f0429b82bf0276229415982b50c12080c7a484dd0b61229609d88a1114a0b1c16c82d709a635048fb80af075613146bd843b29a21e3497645b18b864d2492785b0a89b1d3465d543b9bca13446cc5295a40a107a82dc6f90d293786a0594b69b5f1864a264ad182764f0255fc48b08e226da3a6cabf0e9a08546c5905b1bc236bc5684de1957e1d3410a8b3c9b5f1d3410a8abf20b6510c6128de31bce2f2430f8d958b86090c10a82bf0276379c8fb8de3118e36bca59843d0bf6181430482b323d20b1c16c85d5239619bc1d5878b272a1dac20684110a72165c6f04b3d89963722598d2950ebd2b4633b860d042a16f496d4abf8e9a2d1c6ca905b288614dc3a68b4b167a2b4455f425b8a6e10f433e873f0daa153422a825a95a32cc46da8ad09b9f373c6c9505b8e9a2bd26f5c2bf0056523a6dac61d0886139ca644d95827614dc3a6860d042a0afc82d867728864b6ca4e85bd0876181430491f711760acc8f4945f058e0b6416b82030baa008405783ab272a1374208840d282a3654a6194b7185636d45e794d10ea936562e18dea84b3090c12c474d842a1d34a57874d295a510c33b860d042a0afc09d949d25b6181430485bd11760acc3b391e928be47dc16382d90baa20cc1d5939509ba1044206941524da530426886711756365c6078d950f1a090ca1d526d89a2366a3a6d459299649b4a5694430cee183410a82bf0276527496d843b0c0a182445d82b30ece47a4a2f82c705b2175426885bd29a647dc6bc8c1110661874976824307561e343a693950a6a104420694151b39534e09d82bf23d2175410182b305b20b1ca2f87671176183433b92db0b7a47dc41983ab272a1374a6754d1848618943a654cb89a2)) (q (ReplayFast.packedGroup 6 0x176243dc8cf11a6145446a816d10f6513446585c700a20134a2b88c70b3e42149bc918ca8af23540b6887b289a3cc446554558f1651463a088cca89b0144027859d0b21233ea2688cb11aa1854319877d0e9e233c2e386150a7215b2a26c16d10f6014402785910b36231c46a86f3119d51163bb87410fc9510e37a88a108da234a798c61b1e614df60408edc952319e49be4a7b952229ea9d7c5bb275d4e662dc9398a883060c77a4ee586ee001601c805480070454002837123be1adc00680031dc94fde2a191e2982347cc8504c07980e135c60853f380920d0a9f0c20d0569407e80f811120d54bb603a82309d13018403383e4813f018c03384c4803b0afc0318065013a027c744801c99474bb465184d719614f0e2b2855f0a7e0d0a9d0d2770d1911de3098476a0f30b0c0df817a99df41e426884d719dd164e3158592a73315040f1855ea72b032c0bc538fa7e6086a2dac0990b694dd60c99220a6d305ec0bb9333818e306a989c031026e5252978c197111534e62488d3884eb09d430548c9919211c42438c9097372e6c5d384cd172d4bb626584cd193d46be031806523d145e6330817aa2c745e48b14d5da35e3572824c067209145f60d282b295eb2bbc2688af4a2f345e4335917c9b6b04e46da52d78a06130a94bc2c705c9393601e8e4ca52306749104f0780563c1a824c31500613fde1db853f062a158a70ece1d047a4af27f1d0491fee04547f1524f817603f2824c1110236412211ac2350435081e2d58206a4570c841d84477a66611da098c23903f5035e0988175032a035a912c3ad07bd480e224813924064cec2625203897e13041d9813923b5409e09a84c09387270c81351ff8bf651e28fdc62b1892182a6e7c03700a935266a48dcea3f30a1c8fbc0d10c1531261268c48984f011461351eba3fe18da624c24f00612fbe62482c917dd46be26884d31a851f0e3cf87c2a32b1374723519181020f8a8afc6090505270e0889072936f52ec4e184e7136d11d69d08474a153272c26f89c0a14301240774fd3987a0b245f24fc5826a13126f5c6291bd53d9e06480cb0c153a96147864a8bd3184c2f44e87813602ac0e44deb849e0a0a6f1c19705cd378603a81769b6b11242604d5185ae3a1a4bbc2c500ea08b2226c977089a122423789c092ef35f44d9847d1a0911ce6a88473091211bc4bb4d51995e323c23e8974936b354ca2d47c39aa232ea3cfc7c308e21f0c24589768ce71e7c238848b136911ce4b88473192111366898473132d08462e18438825704ac10881df08d619e40df852d0ce614c4211842b057e141409d844d02ee17d403e83db262536be16387e68b6310341cc4211825616c423582110ea31d4457749af935e11c424589bc8423092c0ef82bf027608448fc91e928be0acc211802128811f0e657847f12e91e7e4d3847f1ae1084615f813b23d2517c3e182110f3d36566f08dae99e73654679848908e634426a8ccc708e6260a2d8c5b1159e04aa227c613089e46ba669c48709262692567cacf08e2122c4914acf963e11fc49049af9af211fc4d748c9991e11ec65745b18b622bf23e1c1df057e1f0c0db852a8e9b10ec3b545b1825616c45948b37119211bc58645b18a6e1d342d88de315762cb458f8acb1b6a2c822d8c53703be19d415f8d51114a4ef42fe81b709ba141405682e90562080c669853709962d0c2d88ace99a72cb42d88aca8e9b077c3a685fd1aa2378c6f548c983be35442fe88c919a537ae55d927b159537866f089bd08de264a6f2c1330a09378e6f1892308de24726f1c48908e62c126f0c48908e6343a6d7cd79135e11f46804d959af626c423e8d0299e7265423789be99ab4dd412b4b6399e2133468c4b2f82761312568d1530bbe457a419c9c9099a268223bc61b1b810f4604c809705d10b362d4858c852714dc2d7412b8526077c0958679037e0afc32a8b29059a18242fa86690b7a11dc6ca42cd965211346ca42938caa077c0958679057e20cc2fa8669049609043048537037e0a4c14d85bd08ee0b348fb83d10c264da2419c12b089a077c33c81bf05260afc14d85f3059a132c1e842cd8a6e2c8455d8acb059a47da2f9c1df096319e40df82bf05aa0c02226c13b106612c21e8cb431d4a4ee2095c2930be60f4425585f502550f4657785f30496090414983d1089a132c568444d899614dc56786191b5e11348d74ad18a6e2d8c30c91a1235e1ddc226876a87a317cc2fa829302570afc32a812b0b7a0f44334412b8c5e04aa31ac4cb09ae353a2f9c63505260afc2f984cb15dd18d615f829302760acc163863515f522ee315858e8c6b4ee457f45f399aa33442e1922b1e760b1c3bb924f0561110e19686348527110c2f985f5057e195414985bd0cd21a241e8c1df0cf2092c30482bf02763d2426284f909ee147c03383b302ee47ec00d8099010d0a4e2fa860903be0afc32a8293037e19e433483d1244a11de15f813b296213121e8c1df037e35ec6d18da707a2361c23b84e715a10f4612982bf074f04ec23c429396564894095c24b04a617d430481df057e053432a829b02763d2426284f900ce0eb408691fb014a522c1498479006601f428f85190a3a3f141e8915320d6428489c8e4d074e04aa2f9c5f304a62cbc67988bb027612aa6cac4cb167d33ce5978cb919e6) (q (ReplayFast.packedGroup 6 0x174618583a48b57159cab18f8f04663e0c02e823b1f2e02b404c92632aa21c2c39b929d0d8a55942e885ab1f2a3e342c08f8b06aa0d5c1b383092a8a10caab2c0ad015219ac7c985030a0e147428b8f7d1f22045c0d955638476552aab0c70b0d8a1a9c181825f04e24cbc4888f7905363dec08a9293259602e4aaa555f8302060c7bc827d1f0d47de06791f6aabb3e3caadc3851f2955661b883731f1e145c7c85557853655560a68142aaa7060c385555180ba4a82aa7c4050a2e140a8d2c319234955367c282711ef1552e2ef8f96aa93177c7c7554784d63e12a6dc3cd29b555161e68f88aa8712ec8f65541857e05eaa9fc17d0d0554f61c0835ea2eb0b1403a817aa1870db41b891749fd7122c2488d8a9f433e847f55047a18604648234bef97de33a2a9dd1a1185d3f5e08c811f02423f5aa99c2bd2a6554e6a2389b2aa235444a9c89f301be279aa9cc0db01ba2aeaa88c92111f2038448b470f877a1c3a168c60f05a1542600c80849e8f117ca884e6180960d22719c0450c1e0c54a8449d59cc23d1c71989d52a2154de10293652a6b00341a85533856e06741584a19921e29fc06f8a18a88f4f4ca238a1eaa63034c0a1446f920e11bc4844b03960613644f754a18c3a5282a97c2c301d907be1a3802f03dd54b600c802f068d4bee02492faa5af136426d8d3c9c970df42ae483d9086135c41e47e380c6019c2618061005200544028e4a8fc31f8423887e2a373028404e806700c64b5a843c06100ca197c330822e9fd316ec8dc483190623fa27d2cfa5210e05547f8552b8c1e54a62dc91e4891b16dc24683391d113e9e032806304960ada7d1cfa31f4d4d9e2fe9366aa4f05440d6552581420274281552380ca018c15e82b4aa430aec15a4f458b6e3d1212ac02f005a0952a8fc5b70ab95476016844729b31314a6c84beaa3732cc26a8a4295432a0c2688aa0aa3313542688a7c946f28dc26784cb146528de51b84d918d14b3e1f383e3064a0e7496747bd857a546410787bcaa3300c40a09494aa2f19543298c7eaa2b54547b049339266254c07088fcaa2b0dc47a751cd8976473244bc619112d39260258e49068d54462289510aa27179c12b5511974a183c6ba860d0bc635eaa87c60f0c1a16a2a86c13b285513d627a88d4a9cb0f3c05994e4aa1706fc2965255a4aa1522a84c3d306913d2e1cb83991e96541e1ec8f00aa0b0df41c28f3ca153363424889ac939f120c24589ce943b2a0c06f8a1c93bf277c06f8bd49e9702cc1cc493d927a242407089a493ab117c22e8f4a936f26dc85489d4aa0718ac14554c5a98a1f9aa80c6230ad94fd69fa83b2a08b14e42e09044a9ff0a0c14381a123f2041aa7ec20f056d53ee11c826b262953e62dc855ea2fb067c8be54f78c1e308c1ee85b924c906c628781b0a5c7199c0bb4027805e009c0108019057e1ef277dc1cf1df5496605d818124b11c3e18583a50e1e0cc28afc04311d10a8616482490541422620892e29f43457c8448fa0a9eb16dc2b254f38b8e186c21c515f82ae3e827fac5fb22bd2fae6718c4505922faa11bc23704353fb620083629f4f3e9c7c5480d901a210a7d3cff502a23fb27d0cfa7029e3e82844c155211141ae090811520d514560908514a9e300d403554ef818603f2a76c0c3025953ae16181768427077410954e9881212ec98d54e789520512a72c3ff0865538e1be8e40a9c30c341f98352a9bf00d402a54dd812e02ac21954db87fe521a151c249054553660cf8142a9af068c3414f9f80ba016c7cf46ff8dfe1a72a6ac5b90ab9534e33a8530a9a314f42cc855e83af075c11981f8a99f07fc0548682a993101c18d8364a98f0c5499d5465847607fa9a3c0df268d508627b9421097d512e15d84c1098a102418a8d512929178ea3285e328955196a32863283df012c0f754c383ea079a935c60509821314191933a8ce349ac33854bd88120ec2398c4f1025a49dc39854bb8b862d643f252ad88320ca42f092ad0a9152e6a5882e4a9671f9ca58c2c705f952b616e82faa94f1d3c3c7549da8aa4eb2a47c5c30c2614e497c877d0e9e15b2a31c5370e8a152a94bc5c3252e0c029f1d3e30b5d516e0259048a74319d424d8648a487064c03180b524854d2e0b28144a67f48740fe533d8b023a8a991c037017a053c927c12d2742015288ed36f06ca529c017827303f941ee0c7845d249d41461fc9322a06b0fb422f932291ab0fcc1868350914f0df472d487b817a05fc09648278a1a0614386481d819a4ca2356c0370d590bbe17a82ef0cd104060c781008a2b045482842a7854e145431784a08a2b21ec99e887b0a2a209c411451591aa21ec45385148deb097c14a42a7814e028c281887b009e4d2c153933f09c64472153c6f510f64d2c40e82a709c611b428a88a0854f207443d8893090a0a9a40ed34b223240d440e8893009e41ec3dc503590f6138c28a903488cf04ec30482b2888b02ec2228466a8b304eca2bc2bf056551360b68874a88703847ee5379848a0a8a453c4e3114d209e28a84e3104d4aa60d5924b00a940d626888a091ab21ec46a80a70146140c45a94431142007c00987c501de128406f90349f5f3ebc954836d22ed41ee06f900e91ab23d427188b491a7181c2fc8286919f091433e48cb8b8e41ea463c04d1fcd21ee43d80a7014a) (ReplayFast.packedGroup 6 0x3642316c62d2782364214fc5bb232109ce30385f9050507e61f781910e1505f6063934a8207253c4c282c912b50406161830081ff0f3c474801b2835001e0038f811efe073c081809903f63e5498f857b02fa3e2a003c0071f02551c9198f7e800f001c07f8f7f039e3e0207fc103013207e47c040079f0e001c7c040fb8a320a7a003c27300b63dec02e8f83000e097cab58f79031a040c08080ff115e475c7be811501f63a2c35c814d0606381a457cf95239a49a2139c25f2ad63de40c6810301321c2c95086c5253a4a3445782731f123e547bf931f24c23e2c2b38910915f55ac7bc818d0206040407f91d71efa22bca208f7b2aae4b2a139c103012a024c0808e051c063e1413482731efe38660e791a48ee70d9c3c2435f87fe38620f9c5172385040e7c0810304763e5caa4810304763e5c0f98f7f1f2a3e141c2838f07163e2c7c88f892562388a0f9cf9503e61a947c541f383e60d7c9b58f7e86bf07cc081823b1f2e08cc7c182391f0e0d7c7be8f7f1f0a3a3471141f3820608ec7cb82331f06017411c8f87015a07cc7538f8d1c323e2418487729d4f3e5c7c1805d061a1dce2b383fb020203fc7bf91b31f120db41a9929d020e4a840c68f788207013c07f81031f1e49fc7c6805f1d4e3e2c1f9830d1f2a3dfc7c292611d524dec13885671f0e3de40c692a1253a0d4c3b9836706e63e4c7c8955923a13a9e0818f8f009e03fc20080af00523e542c083851d4d040e7ca8103239b15ecaa546bd88661af421b4e198716386277ad21d03f5381e8e6814292230fb41b48e0686bf017477a955f04be013c08080ff1f0a3e547bf82712ac2073c7bc83e91222492402a835f1f12012c8f7524987d2013c080803300723e248f7d049267a3e341f98f8a92231a2c48886ef239b0a6c997435f86ce0db41af8f8b1f2616047324911820203fc34586910dde1b2c48892cb2aaa3dea77ac1152a99388e1fd8e231f0601747c08f9106e63aa49b58f8704e23de48f7845f031a54da711d2691f011e060c181b28ef702d420295628b070c4ca9e412f830a4922080c0ff004a007c01685831f1604bc7bd810107d20fec1fc83f307da3e5c7c98f8d1f1e12ec1d885012ada0852080cf8102023e4c3c082331f0608ec7cb805d2ad63de411c8f87031a1aa41d4877b015a03fc282477b825e3dec2c18f8b095212ec3bd8f8c8f0304bc7bd80d5005a005c00f80250056381470181f903f647ec2ba8f948b5710442f7429f88124732080c02b1f02040411c95451f020404ab58f79031e160c7c58463025e3dec05c92c500ba3e0c15693a482033e1c2c18f8b017255ac7bc85ab02024a347c0818f08c64b14aa88f8304660a7c7cb866b117116ae7c0825f2ad63de40c785831f16118c01581fd0b5607e214fc12f1ef600b4015805d00be3e0c7c6840b043605047a8412f9f0204bc3c0802b1c4608cc11c8f831f0e55bc14f4e23825e559227ec4030a2e13f23c0c5831f160fec9b28f96825f00ac09782392a8e07e2097cf871f2a15ec7cb812f0b063e2c1fd829f1f061e0414d93a48f0355ac7bc805b030e3bd214fd56b1ef2016c0c386a706062442097c5831f163e5c1fd956b1ef2061c02d80b9005a00ac07f825f03f2075c92080ad1f0649dc14f812f09523d447c6930b0a0a3e4a2c2c0d301aa16122c1cf810b0616047ca4583805a0d94ab58f79017200b41f4840d080e3e4c7c6818f00be160c102957106c1160e2008f8f2ad63de41f4840d1f26063c2038f8d00be1c2c3458583005a03e422e83611f220dfc7728f888b0755ac7bc80b9005a160c1f4840d080e3e4c7c6818f00be4b1422e8f911c461e041b04e238b0610347c9956b1ef20fa40c780b9080e3e3402f92c508ba3e441ad8f851c463e522c1c02d23c655ac2c191df0d223e04aad8f8f2ae23b947c4933d1f29160eab58f792ae6061c7bd80d301aa55740168e051c060d942c1954aaae755ac7bc80b901f655c63c091eeaadf097c0fe556d84763e02ab5cf811f0a09c4ab5458b895214122c2c5850b16182aab5c0ff0d05559601581faaa7f0e1471d536584763e542bd810284eb093c0688274a62f15e4a6452b19f0200e418483fb06d6159c1a987090d264a74235805523de09c40eb953f2aa23e0a8e2c12100a93dc69b283508f030e1c7ca473786d23a121afc3f91f160ff41fa8f971f1a0c6c1af40ff81fe3e0213dc3831fd903fe07f8737262e3e5a0bec3fb1f2d03fe05480ff020749847bf40ff9f2a05f405485670af616042bf8f971f160fec07f8f790342066c7c38f7b00b63ba49208f892562040c0fc81d7039a1e047c14103814602747028e0303ea09ec08191a51efd03fe7ca857b1f2e16047c583fb238a03fc7c981991ee1471605491c49ee33dc47be40ff9f16118c2b3817d04be03fc35d870906ae00240069292a3c3478407f5317a62e3e5239bc7371f2247bc09081951ef91cde39b95651ef91cde05481151ef23e1439b8f80aacb55947ca473784e21cdaab4c3830f09559e2318354aacb02ac04b85df1f1e558e1c78e769ee302a47b8825f238b4dec7bf4f719f2a02ac7028e031f0a4c5c7cb8f711f16160488e4f7182fa0fec7b884631f26067c7bd91c500b64a4a7b8d3651ee201740048f8306ae159c934554584be07e2931c1a102191cde0fc802b0211)))) (q (q (ReplayFast.packedGroup 6 0xd1c1a185b726c546268bd918906d2464a7b8c18f08c647849df4009aa6e00247b844b7896e102491542b1857a0ac28b5c617288145a61f583c1083e48140374fb980ba016402f8fb8890b0c2494f446d890a11b28b3d16908c611748b35169a2d2117c8b5529f87f64a7aaa7c6530c16553622484470061552e2dd8abea85f29a45335047835e03ac2b15045a85e411a30ac6152089552602181ecaa8f166c8b7554588160eca5b7c05b16dd54c622e92c4855706741559530979f025c0558436976f2f3c2738bb6aa7b138426f8d12aa730aec158552789b6135c52b542789b62662539d42709b2135c53945a58b4a4572a8ec2e32916222aa8dc4f7098533ee7008cfa9f6f017402c8fb6a0e3116c22e9070a447067c2049223005a3d62a89c5fd0c0e163a740c3e31d020f7aa85c0810b76504aa30d46125d5541e2658a96a92b3a442cb54918b364d8aa23c1f705153f8608c8fe0a18701841134e4ba88e54e454280db176537769cc949098e70e147254b719d1a08e48614a3d96e228f40708c7296d7012c6ee44918922269c070893e926b2daca4a8934a9df0f041f5810a943b53bc50e80dd01b62ec2a77c9b1122603844a44d93950a13546c94a1589a22852825d1a324793fe67fc81112095533630391eea95709149ac4a49aa3613642688a48a94f181c12794909a73122c69c5495a92a28cc06f88fea92b038406d89609553366c26c8aa8a4c7033c931547f8c0e17f4301860903ba4e9411b858ea8eb0b2490354418c32184c60f542d82fe549a988c191262142a60bf90a89f2700e47c953c1834a553a9dfc3f92acd4ef61d6951ca6cb0b0ca3f52ed80ba4c9a8ffc02b23fd4a9e16192ec803b181400e412b8a8e04aa904c3f3254d3c462f88f10a0f719e4a85473787da1cda828c21d24113abe2058eae8227044c83d487b88b64142014c14f10f500560148014a69b19d49de4f9f80b23e7a91cc19b24714cf60599506a6270afc98951f9849e47e2997c2c10461480e31393bea3ff005c901401d888e47fa00ac015003933ce23e8cf29a2b341c68d84e31a2939063c28e4107c54c8e15d9494a61b02c4780516d816245b2905c04724154b160c394eea56b06748e551d589764752861c5fb269931f663e83732185466683091429e2317e430385ff1f0538e62db84271c5f0ce41ef4e0d847207fa5ecc1df17af16ec9864bd38a8e16825e5c1d1046d2ef631393e726724d8c11d937a975f01d405b4b9f873638341cc4b918b3a4aaa391c72329562f2a5c0c53d26723c442c6494783ea0782391d2b5103e2f5c3918bd311622e4402989468e4b0a34745472397b24b1440f8bd70e4a137439d878d0e462e0420a94d308d6126c5d78bbd23322e425c0c72509ba53cc5ec4ac1a8aa1cea50dc24924f1207e40f8bd890430364a66481f8e4a13749b982c7170219e499781bf25691e462e382e48e4b1c9433c8b808e4b2e0456082c10e4a2e7c2dd942d0f2206fc9e0479194364d945eb894717b21e4499e846b1e761df434385e10b7e2e0440f8821175e03b426b80dd173e38e47158e2f26460a52a16c2c127bb024433453c181024e7e9b48230a6cb2e045d784d7173e2b049a5c5bb0122503299ecb812a164ad2997c30105822b02991c2dd05b608523c8c791175d4c2e2dd8f2ca59714d4a8047918f22105429792c5837e2e0295acbaf0f23136450d472589ae2eba232c61d087a11943928790a18f166483e4e018b86171c6fe4cfb9bfe17047004cd3a18e04548374b598b6e0eb419b83e496630afc09d915a935335f424589c09317170c5ac854c891f2cc42f0447d88fa11ec669447d88fa11fc2458cf688fb2624238898a88eb11d42478cfb135211f46b94ad58a462b52958c049068d4a3612a831ea4ff171c9d694a70ad94926306867725b548ee15f813b28bd4876a0e88cca3df0a1414382391de9475e858811520a9152629a8548a3a313544f9476b84921daa8e7d5130a9547361c7842ea387141409d82ea80070fb400151b3830206b271bc11d1c6d464608e8e14a153046c991506b81b6037c52150478a6a18842f54cd5848a33520a4c1430292067c25f501f8092500c1a34e91863e478a623c019188d2eb604c8e9094332e141968b86928b28645d680dd01c225125d6c9ad01b62eb27fdd349256a15327cbc67925b51ca62e194b68e4f125439387290e021b241a8808f03593e561648c9c9f270de4413924b23893e4605e86ac9f1f0fd48e74f8d82ee01040ba4f8b808e010c0bc4f89818e05127c3c0411ff53e1602080849f070c7c1b04f81883617827bfc24b27b9152619685489efb14f42cd947494b70b140ba48ad89b2296a248c49114f2036c5d3449181ba037c5094485915a121424584911ae53dee033804f047650b27bcc3ff079e48fa4e7c9cf215136ce0338409247535ee32f866705f9121645684851b652afe21383e6890b22b42428d7a93a741a4088901c937f0aec17f446d957e274c4d8846d137d3d3680f8119023e3f7a55fcf4d157e26a27a6c483273d3a9e4cc899d09062682746c5fb0c120a122b8c34f0ae13a2e33c82c31e99388e314925b050938662dd84329c23013c70c4e07a0d6411a702c5b90ac5380e26b8c609b23030c7084c03852a4572550cc0309ae3032457c1a50a051ae655084d909aa) (ReplayFast.packedGroup 6 0xa8e30c86310eee1ba41518bf91a0a33e42568f5c97f31864318877523462f1426587e71a312f162658d1a960f1c6c67e4095812a4dca3ccc799160e295a5c6c63325f218645ff4b0997ea132c5fc4b0789b2133c67c421997c63e5461c41dd83ba0862531d3eb05151d2639f8749296d296604d80ab0385145628a90ad0232410a027c04f02f1295614a80a2937f2c242648b06926f2e342698b84845f0b14117425584aa3a42450c6050c1252520cec09d015202ac0ce81970f6622841ed92e291eb1f2ca1a48eb81060f82009c0132a9d237e009954c91b7004c90548c780264c8a45fc0132a3922ee0098ddc916f004ca5348b580264ad2456c0131b65228600992e69127004c8d2487f8026516a3dec0130f7921d600991fa90e3004c79448558026512a427c013262520fe0099048905f004c6a8421580260852411c013189110860098420902f004ca45481380263d12407c0132585202e00991ca8fff004c78447ed80263caa094c01302511f660098e68815f004c05747d1802646a2018c01300611f2e07080dd126d1f1e19689868f8b4c2c09547c189b22972179c4d905e51efe26c8a588f733af426147b3802602aca6e92e68f63004c04088e5266a4df492181788f5b136453147a3894641ea3d0c535048650f45e246e38dc649e23cec5bb28191e6626588ac8eaf01146d6422f8b760204117471b8996345a37acc4f08cf132c6294443816610ca220d17f22e612cc85242f389ae2952153c2bf08ce2cba0b6cd030886349a07bcb8908e22e1a053c20f0102029c18b83211db9029e00982bf262600c41569394814b004c9c98f49041e5532027d37502f50136015820f26e9008e0fa88ba804318c48fa92a2803f47dc08340138042013c02680130f72007c826802300260bcc052804f26ae167c88f401f80424352009c01f002603bc9aa80130eae007c07780a5054e00840268fe3037e1102052c0a502da1d5c011828d003e004c3ff86470f5a21c4409944d105e03bc06f80f9118d029607b80a510ea0a9a052c0230eae19dc3268627014a029c2ed804f0f8e22fc3e040f782da008c3ff884f0f5900863ab80230cee0082051c67905864aba011c02310fe028c01180f68a67037c94340f7a74e122c3ab84a309b21f6485a81bf054d028e01182f2812b137483d40218026008438d81e68047008c15340518b6e38ba011c0230f3203dc0118051012a208c06f88a0812b01443e580d9009e008400981e70eae19e416181bf020205d485587ed058e0b54091811d101647ac9bc40518042004c0f3801f01de4d72011c0f70eae1bd433c809100a2013c026871b004647942fa85ed0be2183c14582c705e242ac86c85a1012a1f148d387c6812b013c02681151ca5008e01185bb014e0ecc2dc87570cf203dc38d82c1014a028c028804f003e43642d0862b012a06fc08082c705aa17642cb86050a6611e491084bf09ba1e7446d88f5116a23ac30e94c48f3b4dcc45b88df0c2e46c204ac5b9009e43642d0862b0b761d5c0518095003e004c042822728fa4f1a38dc7570582024400980211dee20fa37ac0f70eae19e4048804f0026008437a871b058219a42dc880e8e37013c009802103ce434237ac04f009a17d42f6828681ef03dc37a87d10eae06fc14a87a12232461a37ac6f50f461c6c3df87c50bc61e7238dc71b0026007c0a680e9102e4d723d1c7570f2b0244a95471b8dea00840098ef70eae0244a9481ec8deb053400f80130042079c07484418f964d7207bc6f5009e013442a87950e3603dc22088b48e37007c0098519250103de23591a106ce013c02680f7088303e482a40f78eee1c6c283889300a2013c026905521f2440407b811107f211023cac7a30f661d5c3d881bf09b21e523d8c7b30eae19e4297842709ae1ec23d1c8550f8a11ac3ab867909ba14643e393731eba0b1c4df87a290ab462c027885521fd462e3e288758eae004c0268f4d003e462c70348618936483242ac8550f7211c43d9484fa74e05b443a8757012a0144026801f002603bc40982a7109e3d3406f81bf0d0a21828c5c1bf01d142de09090aa9f6742dc0ab8fb2a2cf0afc9b6473387da0d42220c4cb09e21ccc94e8e8506a2110422b5081895204b283ac1751cfa05ca839c38d0ac53b868b3907491970b1404085bb046121ae16285b927f5219e0c281ac90c33f7c80d846320412156245847f1125213e0268ff305e520ae313864c8fff126c1534757909e2154027801300421ffc43387570b3e203e0f690d08eaf1d5c15347ff8ffe218442a804f009a50c43bb87752422468c407882b05020b1c9d6886a901f508c40747ff919621543ff48cb802600842cd81ed10aa4d0242cc5c10bc1215643582a710aa216414c485da2ce41ca42cc84f014e0294028804d1162126c43085db0b8e21648c5908108c621748ce4855909e029c0528051009a216442a886711623b8443085db08b61174465485590b211c442a4ee190b2213c05380a5116221842ed85c700a2013442e918d08be421242ec59f158221726f0c1bb1bc12266024889883373b840668f73033651f2109c60b055e084a8f8c3392a3d171606a915a882f171420b85e09f4b167c8f8859f0c9217e42b04bc18a82073c2af4bb7878209b2418c8311f4a055c0a78f9c976b2ed45db8bc0a3c3)) (q (ReplayFast.packedGroup 6 0x25fc3d5814d24f2183c3ba91a30d0e18bc14b85b912f6141c4c293b90b86520c08181910bc23cb420a83ef1c4243142cd8971004225cc940c8cb0ab24cd2862d15d0a4a43124bdcb7512f613444ba4b7596ea2ad430c86310eee484412c8aee96eb49e496b86190c621dd48d1877d0e9e1ddc9088b7717064ff49dc948316fe0b2426e853d16ce4a0426b80a5275e2dd296bc6190c621ddc961d211284549e69619278a5ab23ec26c893aa5871864a228630a5770e3c2d443a7a3fe0e9a95acc5f083631aa93cd279196941ae9e7906b12e94abe99a883f053d4a7e49d893989ae24e2944c4d916ed4a1e5ba84d716ed363e69f84d31b1d29d626784cd14e94a062658b7b04b225e293cc6190c621ddc908897d04b22df242cd2c9077e216247acd3f099a361222bc32b08ad11a693c84688f971f2c47a8a0a975b2eb43ff490589b2241293cc36d08ad1ece05487b281af042434180cf01ad029694d80a49bc30b046f052638bea51fa409d0d5102547f633c91fc8047151401151ff805a47fa86ac53f21a9388e13c92628cb7196c32c823090ab0a34711409f813e2152752c6751d491cc60c58730977b16645de4f91823e3e4274ec1851d39496605894f6836306140d846ad823e1ab23ded5230f79490e2db855ea45748ac238848b12c548ae4b0847f18cd482e2fd88a08b2308dc2c8520586560ca44cc507f822241fa8fdcd9b09a2379a6b8ca77099e35c2514d1fb09b2132c51451fb9816133c5124c25981e13446124d8ba95e362a8fbc4d914592a563c594b2948b32bc26c8a4494e347dc54a84cd14e147de26784db1a9d47d60df9079018e53aa2e2c6590c163d9c2e251ef85922db28f6c13b241e11e401580c928bd24364d584d91219351626b8d44a3d7197c33082289b67083c0f0490589ae24126c6ca69182b36cc26d84cf1a6d2a7660a84d109b22a7260acd8d09aa29fa537cc1525ae29ba7f5cfeb141e135c5064feb89b2136c5cb4f2b9e562a0426b8a709e57136426d8d3e9b6729a46d9942e980b301426d8a2c9beb170c6fa4d638c1217f498a95129aab04dc0184c2ba3d630aa5fccbf91e56355269dd41929b60e5a4f0cda109162782615cd3b14f9305696b8a7e955b2ab426c8da0939b3fac4e64b9da7562e72604cc0909ae3052600cd6309ae366a550caa109a6134460044839856120c60a4d439a862a1426b8a749a87136426d8d42981b509426c84d7148128ae5158c0d09aa28928f5c4d909ae29b28e5c2c913d13d1600d80829447288c60084db1449288e26c84d714452996a8c8a651b1502260448f44a36b0b142dc88cb046201ec9e142a38c5e0a8a8d8cb85099a2e2a8d4c2951d1546960229078a34302446ab4aa389b213445514a2b89b228aa8c6c6190486037c2459288a317124c24389aaa30f06fc0ef5173858a4a0a88cc0c725c54446a5f9436a1ab0cdca8f50b5a4d208a2142c0d1050942b6021804702f52ea629e9339062651e250aca15141e13545d44d578cf246d269ecd3d1aae135c6c643918672109c71c91ed072142963299282a093466c82483891c61413606590a09c634d8c32f919b0a6238c42975049a6c6197c8cd85310a5a0df45c048bb8b7222ea821c0ad06c93d762fc86070bfe181430791ef018a041c05481a11eb93c0604c8f009c634e2c5c042ed85da38c22ecc1f70bb135162418d449f2b026c5cf4f5d8a8207ec1394f4981320212143c6070bf20a1c1428bc102613d1695d839a94df135c5374d3d89a2134c69e49cd939a120c4d54d3b89b634ea77ace8d1de93cae26b8d8a9e534a74aa84f0985be0b840574edd8a06067c2624e69822a41a2717c5910b1e10349fb4ddd845255241164db3899a29e26d6c5050a5d26a64d4847108fe26ca6a8c4011d21285626c8a149a3f14c429684f90fa133e626c84cb152533ae92d828a98ab07d42c94bf989a6134469d4b8d818a0a1a54dc2dd015d2996a8c84d9153527be4f784db16010bce179952719d50a8e1518b8d0efa3154530d463103f298426c8d00854729945c687770e8231541518bf9103e33e268bcd1f09a633c267cc7e51a3e1344680481f857606fc33c92970bc6207a67ac5c31f0131565328bf9171e2e345fd82430c264b54888877523461df434386131a4a170c3f393490bc20b1c2848c538ed63472532ca651a513126163876a97f32fe462486f525f21ddc9088a3f16e6510c6474c49992a31243798c98989b178c391410f821e4962624cbf905462e343bb92111a0a2e547ee84d709962c4406c8cf51eae346a510ca2109b22fd25fccbfb0bc62d725e2c9591711138668a84e109ce34225b4c2c5161302040bb4533891614ca532c5e3172928be62a84d318991dae33c81bf02010a8e1518c5b17fa34d46938a2f1a050a8e1518cfd0bc62e1a151ca6516d22f141518b0904921dac238861308a24b545c4476b8592184c79d87870eee137437492990246130421d876b0a6e2f764ac8722854729945848bc50492184c15184cb08a24b545c54bc594ca2c244ac8b5c96d329945848b8f248e037c4c74b0997fe2e5430c824925aa037c4cb4a65989e2f745b48c5d0c3e090c96a80df12b928be164861f1a2234c421e87e70a6e1dac3c547c18f8233f237acd0509b22992256cc4f09b228ba151cb090dea0a8c1648bc51a09) (q (ReplayFast.packedGroup 6 0x46246774c15a3e642847fc925b13a1301e3178c070b720b0411885a7281201149e14c0985aa08d2143c2870abd301e2b2862f094e03b42d38b468acb027c317856501461dac13585a70946447a2b2c62f0aca03b42dc85a709462d1ea8890368acb2d1c96b8564968f027c30791f3168e0b0c05181bf0ed611e4133826f214249748d28eaa968f18bc5a3855527892d1e6c691f30c1e18bc9df82bb0b4e4f0c2af8f4100363e1a58cc62f09462b26a88900493e3237c09c8b26813f027c550809f13e200841618679037e302494b8c06906f0cf419a884e814b135c5d1409f93e2183c56485b9013e00840488d5709d1027e41b89f115920b148528b190b720084317809f014a186431987770dd2484c06c8a5b02462d1c94c8d5c968f18cc3ba91a30efa1a1c6ac8d5d2906170c2f092b50a12380a052c2c504524e945a3409f8b724a9c16290a5210e04ec0529409219e226446f809e968f0be48684b198ca616e430791e500412b2696889f1168e20dc30c86330eee48443748021037e0b0c7ee80d902ea048c5648b1909ae3e145964b4793e200840ef8b47058630542658b2d1f0a2ca260acb3f1f0a2d0a5a3c1df037e0b0c1d34b13965213445a3483793e200845898c15173902968ff91b9027649ac702833d066a203c05287bd102e083c0d282d7106d30562dc860f23412c4e5ce89f1004206fc33c872305862ae426b9297176527c6511802114d619e44f893cf09b63054329928516254f3e4f8802114d619e430789f3058216e49b68c1493e329ac30c86330eee48447f580212886183c26b8a690ca654a44f84f858cf218bc2e18f01852a52e2571cae309b23e1256ec59b2335298e2dc860f1f2d279628485e093c30e3424e44138a56104c3f6461594c64caa10dd32f1e02086a245c61509162b7230ac9e10c2a279256ec9e10c2a3692564cac9163a4a6456e53c7891627929e2c4a319e643ba2b0c5a70ac14efe33c936ca6bb136c519515b94de350ca478f2a8ffb16dc3fe50c3803e496c98280ab0766130a0f0c87103c2004a857c42107cd414e43880129f4301948614f87a4d653640a180ab07653e164f984d713e11d263a487e49b270cdc4bd4d619f16456a60ecd61183a18846184d618c4618946e04115a15e045482947979f421e5a5cfc21507c52abe6d184d9155d1ff63fe85628b6316c45cf416d9ac205b26c1c6610a5e0e3c29649879f0a3e1c04d935c883b10744c347fd86321ff26a6cd830996135c6a64b218a6a15b2551caa31b252a1654284d9277d0a4e20a829293ef27dc26c84cf16412fb65f683de93ef27cc26589f6990713446414c6b89ae31aa398c0c30e6116469d28590a77f132c54c47c793121f1c4c753bd907e0f8a543c4cb09b22a1a9d5d3ab009d4d8e9b190bca757021c04b9220a74f02b4a0853958a6a15ac400854aa4ab49542e193d697cf2f9c66452b1803600bc0338013247d2f9e5f382c9187d49569e28da4a313462492a917706de45c292ac37506d646126b0d3951ac23662541d2b11b0e133c5414a43a4aa290a7e9cfd319793586193832b1ac14e56194832b1a814dd633a864ca6db194c334536386da42fa9aec36507254c6698c84d90996242a6fac5c11be92c9e59384c09337014c4cd51178b52129c9b142eb812e0baa83fd35d222d3fe683f90369f470dcc7d14915859224527f3cff9023604547f34fb39f66404a4cec99d06f20dec8bb517b805a0d1a83bd0c9022a41da0cec1a503393d7629e8f5c933b45ec1bb9192930f261c20d898c883b107420c899ca6c712048ae53618f3a16a2415c677105540ae87f811920a9318e8158c62a6bb0dec1bc910aa6af43e41b890fca6ab471c180505da01e044482e5117a21a0ddc88b41ef8ab207ba919d23305f9444e2e189da9a4715f47484d15a21a0db4889431f863e476c74844e189c23454a9e8d22a59b4b343f24007806e00d40035337880614b28ccd15706ee44f2247c5c3091d41868cc9061266d4d262178c7ca683170c2e08dc298c7318c89c52bd8b324aaa958c4d92a0d472605692bc98c70db48a24ba7809247249584a85950a133c6c44ae393e6136c5894a3998c6136c51c4a53805a050a509cae309962b7a507ca531426132c5074a5389b2133c5d34a1f943e13645d94a439486133c658454d94a6136465e42938e821d4c2a6946b05254ce667c8d81099e29f26bacd7509b22a22991c24b277a208a989c1390061363e46592c7266a0a7c0e8806500960c5443f884f1b6a501a47ac42727fd18d631a88f496332c6426b8b289ab3363c26b8d58a5cf27fc26c8b289ab313446ac525589b249526c5c5390b9a5402659cca5193e134c6594ca589a2135c6524b3d9b1652bc59e40f781ee121c23d8ba4a5af18bc2d35289a94a2aea93cc4d318bd2c5e26b8b16a4ab132c52350c58b864a8a7a2cf4507c12fb6a64839296eb14dc92a497b8b6e4d84a7a494f85924ee214bc90708e22422010c79f00422fb4010898100421864318877724221c8c12c8cb88043008414b894e905b036c12e4297804218dc3ba91a30efa1a1c4168b5b17e2184c9dc85c3290606442f083ef0d4e0c0c167853317c9008614b8021120213644ba429780421864318877724220a5c9399288852f290c12c8a0880432dd448d8b750c3218c43be874f27fa) (ReplayFast.packedGroup 6 0x13644fc48d38aea234a69cc6290c1a3bd41404343868634e242ac24b05aa2154a154c09845a08c40e88c089a7b0b0c1408d7b05f64e940b0822c9a7337aca464cef9bde13446d34ceba4b62c9a652c6050c1253fa637c32b172d2f365e684d11761313627b941f2a3530d63c28e4107c930566f784d31add301e4f384d91575249e49084d1124d1eee26891d0891f1eec2474b81a4e23a025a5c5c30e452d1e725949d12892cc60328061045908d611a93a505052ca61738e8c96331984a444b178f16208690886e910412b3e152802080fb01f49db433b81020b14472833b02ed2ae603e93b493a302044a0c2c526d11ede8e390d08de704dc8f4448fa80232c2214c42924310a4e2e187e7091e0a4c3c54595a81e4882241d1e31c761034548433b818e4282152c9350586250437989d10c5e151c14a911709061ddc3db80810a8e4b1c465820326e2273c0e88c1b006205e419d81232a163d5c1524483a5f218dc319861909050a963a086e90fca1c8c2ca82a5279231ba531d4032142504a379c9d114c61bcc5294a63926a077c3918c35125a2ca42998ae694a7532c5a54a318bee4f2a4a0c9d11462178c4a04a318c6e1ddc9088a310e82473a518cb9d13a324d43178a54939f00bc9e6499f8c5e34e47534821a5de20849bc410d9ee604341299456928f088c9b447b3833e1eca1a3c07f068d24d62f18a1f12174be4482d44518992326466904b0e7d22de20a94ba91432414a138906906f267c4d58327131d1f1e90287c68f630b143d841dd8a8a0772109d2e50425067632f819c814f019405347a9829a24d2126c24d116d1e8e529941a8f3f05ec06392908ac31ea47f5449189ae36920cdc7a30336027c600419b8ac2178c0cd809f17f1066e2b085e30f3e06fc33c819b0582027c24884d708f11ea604f85e318551e7e3cf87a38bc615823cfc09f18551cc678792e28ac3158405242eb81320baa31ad17d0a050bae17583008ac32e740cd8feb037e19e416092970e45124694b8d5e88f34a5c6cb40a5814a2eca209c5c7254508de1fe87308337027c0cd85e304532aec26b8ab883372c5c59240b785864db204fc19b0a7a104c70285b9292202dc04f860f04520b1460642298462011411b8228850f317c26c8a3084370b14852419b833602dc14382c50c5e086c33d87a8850f086c05b8ca515dd09ce1258ceb0565086e10d80b70f3d086e0cd80b7013e18bc14384130b720b1423c8e050a8242d414c821b04e511e60cd8413058a0a1c05b862f08f2027c24885b9053215841144491871a0a648714413816e0b7e57784d715d90a1e0cd80b7013e183c31782bf002a12442dc8f2d050e381414c90b51eba18d429290fe850f066c04f824b016e005423c84910f4616e47fb860f1e5a0afc2e988a1005620dc17082df0fa20a1c292851f08260e0487742878336027c05b801508f2124415f88a1005620dc09b82e10c5e296c51d85b9053242d4143838d21fd22862dc824b067a203c43890b51b65124615f824b092247fc91d801901de2cc223cc0b7119202dc31784a308f11e8e162813b24d60adc702820f062e226446f4635857e296c0bd813700f621c2248c9b50c6e1dd48d187770ea63534a40863489174cdc29844798b4e0a2e14c915c843708d411441f18922242a0f0c0ad243d066e60680b7813e086c0cd82c3016e14f456e859b1efa524431594f903c2077c14581f103ba1edc19a860f10461714407428b8cb20cd4315853d0586183c3db8875104641342e289d12756203c86181f505150786315859b037e412205bc19b016e027c4a382d505b60b1c2dc82c30436183c1148479040649a49c7838d2342435c4e787a305ca122a05bc9471142027c16a81f105ba0b6c163819b0436183c0df87d30fa2028c548826b04ce09bc26e9373136a47fc27b81e1015e01cc05b494783361dac450cd591aba523c69e47a9a14a13a223cc5b9058211e411445ff8c0a17fca6647a3a4aa171c2e093c6833729ac8ad819b0a7a086c2cd94f9159d10762cd915a8337086c04f860f083a066c2dc82c114c608a43d182db046a4e3c2a090728f470b0433c8301012206e40e087a88337086c20e809f22b614f456e859b0c56066c1bf90492a8e2e042c981b903823dec3dc8d8c883b19e420e82c10acb024494144799c0a150411a441d843603b48ad859b168d086e3178cf304350d0e0ca8280862f1314a6384c08437027c307841d0a7a086c16184790b7208a41188e0500f608de31590cf06860c5c189919f274a08dc2cb4479843618bc04f841d0aca502423c842f2336129c86b858118fa33ba23cc6590586028c0df876b04ce0b5416e8f77235611e491084b90f45159620e821b013e18ac307862f0aca228425390e29143086c307809f083a18ac2b2862f23e60b0c29e84a721420244450817b05f213a49b6855521dd22863159265008a3b641a18eab062609a42cb4565a3e60b0c05181bf0ed611e413390a124ba05ec0228eaa8437027c20e853d0c1e15942dc82c1045208c47028045219e0d0c10d8317233d0776126894682a718ac2ea821702a6077405688a08acb03b458c419b8c56092c16a85cf285617540cd95028ac34e94a7c9399046a09ca20ec62f180e10742d391b4883b159460382c30c5e129c21785a72326107460a85611e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11de14f80b50bd5032e246847701423a1c0658f508b2b167c9f4928088ef43bc46540cb81423a1c1dc8db48143020416280a108ee232c0f281e30ab24df499a83ff11ce06ec0da80af258e08342ca8179019600b407740cb858a020405088cb03ca078c23b855926fa4cd41ff88e7036a4b1c0dd80af041a16540bc81bf0062542c0658b268b2b16545ac931291cf2744465484f91ca4ccc5844477814202042dc8477265d0286033809301421f4c2f54477a1aa0b144fc847711ca031c5844477a58e06d40dd808121aa27e48fa81e5273216e423b80ad0bd627c47a845eb853e4df419c843688ef183c0a3938f05de213a16ccce11a0e0b642f58c8b16a60b042e98477012e02ac09981b50ed637a45848d67086a106c4bb447785b211dc8d488e6884316ec2108ab9255d25de2f58c8b05b204cca9084770e6a33ec88d48e785b217ac6458de90992375ca2c813b0c122c9a16cc5eb191619545a9847718620b1c16b82d91bfe187c4ef8df30c1e16e46fe8e010fce1e3c3438bd51556355c6f4897704064ecc47393df1a59239e1ce88e7183a3e046b349778bd6322c32a860f16a616e46ab8de911ce25dc0578d0919ee182415b813b19d9342620484c92726375a67bc5eb19162cbc6764c1d88420a7a5eacd0916a5277e6ff84771862187c16394c51bf917ae6cf8b5313be16e430782c10996375c9df85ea93bf37cc23b8dfd1b3e2f544ef8c1d0a6e233c39f87e493bf10f46e0447797aa367c23b86790bd713446f444779bfe277c67b8c8b25de1b7c1228d9f1a0e0b0c6868dd70ca6370423b843d0bd6135c6b38f331be614dc6fe4d0d8996367a4efc9df1b3d34261608d089a17194c7994d0989aa133c6f493bf1bad33de67b8d07955613646cf4cf785aa1dac6f484d515565434676c4c91bad324630e85c328dd1dfe1e6834085d71dfc175843292af255c4eb949b13b5251e048894703d131de9f693f498a315641a04bf78af608ec9304ba9a6a2435a42ecee110b92e2625d94bc960b0c2c1e28f8f20b601b22d8c49b269a109c2d84879895213ea2d2c481093a169243bc62f1b26027a431c1a51015193e313864e8f7f08341078d21042a4aba3bfc1bf23fa41ec20194dd1d424294417813b016653aa3bcc4e3054514263138e02875b14f42cc862728f24dec056823b23c64f9a151cb05075a1efc1518d0d1a26171c64885091a161de443586550eca174c628872518ee0b245fb477999220eb433b85091a161efc10d8d07099234221d6c7bf1a2634441518d0d25f21dd48d1877d0d0e171c17282c719220eb43b58d088a130a8c68994a11a1a14d468785cd10c6152a151c77f18a232443bc8d0b054619dc3068b051a2614242df930b1a1e33b496683bf29751dfe5c487791a1609149ac8d0e85470a8c3bcc8790b3234443bf87630ef233da3bfc5090b7e2ea443c85991a222e243bf904b0af618ac12f853d10ee178468991a71c8e06441f786a706064bac167477f8dbe1dfc67bd2f91a2521e65c48ba90c5614f430788791a262c142dc94f9273215740f2916519da36cc67b8013223d45965d483bb22ca34448638c90a2cb2ea4315860f12b20244628824b1d55445e315853d21aa547c19f9479298647825d4cb0517ee2ea42cc9116975316e45fb853d0a1215749cc8b89112e3444313921b1751447e2658d06978b490c04f45099922343c5c48b050a122fdc5e2927b1a152f165fb8bc5222f344444b8b888f7f1efc67b4bc58b7214f433b862727ce166484388ab0c92163c9bd80ad1e0514266488b891a26170c5e28d0b0c1e431c2dc8d1125f2391c3be86870bc2024428491e51a112f163f287490e8e080c36f85cf25d63142151cd131a220a8c12f92f90efa1a1c5e285c31a1d2f1643b82e51c8e17840c883ef0d4e0c0c5e282ce98bb2e549758c5ca1df07940f18030800f001c02a50c38c164764069887ea16f02c4a1450b580be0fcc9504bd386d21a6437e929d06122444198856717a51b8e9a386e2a14b19dc08050878b3253e210bc1df042d41ce030806707c530a68bf91650cd64602609cc2909a2304a838c5b7277539f633c8f3284ab09548f1456f8a6a15ba5e4cf2f1792415a112c0431cfa457c112851aa09715e491a4f2f87d60ef479750498df2415a7f1c6b10e02118c1fc95350ff13f861118d609faf3f5c7f14ee1a0e23b826fcd0b721ad35467488d511bf1270e4e1811f1fc13fde809811f1ff13fae0eb82269f874bc49954fc1802e45ea7c3ce8727d13e1631493749ef7427c1b8909c9eaf3f041b88fc29deb406c1b69018971b065467540e98f0603a44118b8c8bb710142ed4ca58bf63292753d0f907f244025a3cb4725bd3a0672585c7128923be032934511dd380e2cc864a9bf310342974def841e07726f6c2c5273d27e69cc803103ca204a17dc2c1295a0bec60482db13f115062dc854103c6158a5b8c6530f392ca65b88b288873137421c4deb8c3649fa142c2850c152e0619d9334834f069c5c04d998c5219d4325473ba9923fb491483de8b0f13646cc43ada8f6142439d4343875a161a17fc67706860bfa6d9c337067e208a6d1c5c71bf1161e22392250b0e12fa6afcda309a237b26aecb2b01c228026a4c4e91a9251a445bc5bb010222dc9674d4d8a6e170c95649f980f202ba3ddc7bb1646) (ReplayFast.packedGroup 6 0x55c728928a894b06140c19101278243d21fed0f90d221b2c19d82a7220a02d485880b31f5a025c1fe83f31d4e43ec28b85011d3e42321fec68b00b2554c87a93c122023f8c51d9054867702d417dd0b1012e11da153c0b31f5a00d405a90b1054e0ff4880833b25720bec02a848fa3ae046c983900885f70cec87c83fb07fa44040598fad00b202d4858868b05f61c2c0bf908c86770cec87f83fd22020a9c87b80b31f5a026c04b838323c613f43c28307095243ec1fb83c507460ea434e8ef087fb02d4858818501663eb41fe833b21fe0a9c87b939b0d1e440c1c78097091e4ae43c28eed21f5123e858848da9be11de8eb811b05f10cee15390f701663eb401a8059016a42c41bc91c50d160cec88083fd030a1c2a19dc0b31f5a02d485882a721ee00d41bc91c50d1a4adc17d908d02a201aa17dc68d256e1a2c15390f701663eb401a8059016a42c417d870b0302415403783c521f620740a694f085f7025c04c809307f60fdc87c90fb260612ec10a91e6854f02cc7d6803500b202d48588ecf1da2538c87c83fb054e43fc1b991c50d16554c38590f5030a05fc0c09101211a415486880cd012e024c3418e2304fe224c8ec84b929090a9ea7190f907f602cc7d6805907120a9c92092b705d2434217cca3b20110ba601a9103059b01bc1dd8c50854f02d485882a182fe0604148d08d046b496c82a4233a162475c08d8705201108be3628513036506ee7228e430cd1054e0df80810676552a091c01302a6077203ec48d024618b403e822f08ee0a4405084a51679048e117812300fa543423b8291010216ec05082c3037617d42f692c7119630246f693a526e206d497041bb845e048c03e950d0ca611dc14880810b760b0c9b682a70376181430385f91196476411a92c6837708bc03e829108ee16ec040812305864db415391b92a1a0ba4050848d037602b405583ab183a169461a862b059906ee117807d052211dc2dd808102460b0c9b682a7037608cc15042a785f237b2150d1b90b760beca868653036a0bbc5c68d3d164d08ce2dd82c326da194c04084bd161205e417782f925fa3a320ddd1b9052211dc11781bb0bf6182422488cb08ee0a44117937d0ca6165444941bb897e3f142814123824601f4117847705220284246862d054a2cf2091c07d045e11dc14880a1091a048c8fd82a519dd048e8dc848d00fa06ec1528c130c3e357c15084d105920a9c119812325321bb43c987e6854f123423642a1891a08bc09d846d0467123460991b9045e11dc148808100fa0b0c5848de102f20364119829f258e080c10684d1179a1b64150429f915a04a414f41bb80fa08bc23b829101421234161943b184a184c4e686310eee1dd437491a3091e17ac09d8b09045e0a4409d807d058606ec11984dd240e0b1c15a82a7041a22b22f5cc8318d908ce03e822f036a06ec23b82910b76123426084c3236e0eac25082f9015e43fc11992c6891f0a8410192c685234a24117848d14a6123c97c877523461df4343861303be0a44493853316462c4c274c5c313ca520a246c48d08ee01f433b860d045e0b0c88886530e222d145ec8291162652ac944448d845e11dc03e8b710142352459e447780fa4b4423b8aa109d2194c11782c30bd619dc9418bf9091a356223bc4e90ca608bc16185eb0cee4a0c5fc8d5910aa11dca558b9c8bd74e242f58777242218e423b92eb173918e6274822f2a1a2a8444b8b9c8bd74e2431986370c2e267c6a284d31ae512962f184a489a331c42688c84891f2cac2688b4880fb2bd4247822f196646e42dd804d058a232c4e793710bd600c47c5807d215a04d405a81c88bd708bc65988cb0b2b0744963448da4f62e72240c1e303ca414a23bc47718d6318223bc4d124f10ba64658bcb258d0a4656f84d115c908be5248a6b045e1ae453d86530f3a1eea117c22f1456225c50a422f845e1ae4174822f0d7211dc1488a6488ef18ac1178a6b14f6183c24693ed0a7a1eec9d79323002615040f181f52732278424090d685d32a8c54e948f153d0a462f18a14845f1eec53d865314d61e74524401d8b6e18a4306865311564fb429e833f1b66182c0098bc10039051e31384a28197189c32440a78f96262452b80db170d0136307804d009f02447f4404d809a23941628b09018e013c60d822e809f013c32b804d11ca0b1458480c700c6020430788cb21de0cdc5ac937d26120abc9f891ba809f195c02688e5058a2c2406380630142183c2fd85f9275e4b1c02788131c0a18e419c83370062083c2d388751e1e00845f7829121b5013e963804d11ca0b1458480c700c60204877833716b24df402793f12441013e02688e5058a2c24063806321de435431c808116b24b1c05081330f7e19ea026c081058a16e430780cb009a00bc016801b16b24abc2938655009d013606582c50b72183c02680910a4d013604085b907c6032c782907308ee101c204840b075602b447a9335036e183c16280a1009a232c2ac8553258e051c6c794070e2221ac17480a70a4a0a6443a901123064582026c0810b720f8c0658f0520e611dc1d582c521de476c531822f009a05e223bc2c50b72183c77e936d0a3e36d4877823081970284743847701020b1430780cb0cf62f647f4821b1eb23484016804f81de013a065c0a11d0e11dc2ca90d50195)) (q (ReplayFast.packedGroup 6 0x44041f780010c0e17f43048ecf1da200d4a77810b21a243ec1e490c321ed01ae05a90fd000644041f78001000a3eb402c8079216200d40d8822f20aa0ba4a76908d04f201ac87a81f90d290ba602c924484f3000416682ab02be1dc40889008845f033c97f41b180064404000818b031e0644846905521ea09e47b94079800a3eb405a90fd000644041f78001059a06a4287818500f243d47119055024e43dc0d884f10dee1b348eb81ac8363000c880809b08c6117427e90f8824f0f2494a8e4c80f3000c8808185016a43f428781a90002025c03c81ad23ae033c0834079800644040c280b521fa143c1f786c50e5e13cc3358ed92209001605a90fd000644041f780b1216200140d884a50d89001605a90fd0006440405890b10a1e0b3404d905523ae46cc36486c50d1e3f8c002910321f2177c87b8ea30af24412001c001059a049c858814b000643dc117803925520ba47d68127216201e4846814f2012000406482f90d3d01e600190f7059a02d411780050d161be417c800121fa025c0698145265201e2174c00321ee0b3405a8127045e001434586f905f242c400090fd012e0544174908d21f6034c0a284a920ad0be60a6800321ee000409390b102960b3411780392551052e0c1818121ea388c82a4003824e42c405a90fd01360be482a814b21fe000c31690f885d3055c174400388be000a0a5c12721624e2c87c814b008a0004868910303a646b217cc001019e4c12117c2fb024f000430385fd0136025c7678ed1024e007c2f7902a824f049c87b809b0132025c3ff8fad016a43f42ee83bb0782531c87d41278136026404b87ff1f5a0b3405a90fd0792387c04b80b521fa000430385fd1d9e3b4400f902b0bbe16ac88240798952415c87d4001816a43f42bb80b521fa123c87c83ed05f23eb403c90ff016242c409382cd0a26471400085a50242060caa9822e8a2702d487e82f91f5a01e487f80b12162048428981270d221b2c844878121e9123e24790f7013618b618991e30bd70e04881448f80f243fc17c8fad016242c409080b521fa144c09382cd064a123c00286930e32177c797910521f60c6c3c28e6f0af20e6a17cc07921fe025c17c85d70bbb0b3470f42f9a056047c17c45d7877602d487e83c121f60f2487b831522063b3486842e98bd640220f7cf89211901e603c82e921f2049c04d814b0bde42c20adc73712220cc42ef862116422004466414b9f5a02d487e83ed059a06a40a5848d0d921c5c0ad90f703de107ca1683bb0782139684694e921f507be05a851121f9056e0ad8e9a80f30ba409380b1091a123c87b804521a2440c1c68c5100f207ba247c0b521fa43e41f6809b01323ba42b385df0bae4412246c48f21610ba6093809b1d9e3b4488183871a463992093c0b521fa026c7678ed12202049c28590ff05d243e4881838720960d8c90591dc85d302d487e91010836025c04c809b016a43f428790b10ffe3eb401a850b21fe0fbc166826d0d324a7488190d10216139439b835521ee159c2ac838d0b45049e88081271f5a123417490fa891b02d487e83ef059a123420f8715256e09b2246c0b521fa026c1dd83c90d390cee97e9054829706a416680970d1e1232093c33b21f2440405a90fd0296049c2bbc5df2209049e88090fb016242c40c280b521fa1774093414b816242c40c280b521fa0fbc166809b1d9e18b420f85df0776440c882814b21e6554435c929d0cad052e9749545029615dc95846b981360c2434ed48721ed195e05a90fd0bbe44143ae85dd8ace1772316c0b10cad0cee05a90fd22020cec7d680b10cae177c3169105220643ec2c18f2f21ed195e85880b521fa0fbc16687130c722dbc1fe91d68c731c5c389868f1d3a000402a462d816a43f42ef9105262e440a19dc0b521fa44041f782cd0136016419d9055031e1c2c35487130dee107c1dd83c9078243dc87d91bf095213c422e84fd9e0643fa19dc0b521fa44041f7833b094b2dbc1fed25b21190cee16680b521fa1c4c20f85df22060f24882858321ed0ba601a80b521fa45a4166c0b521fa026c1b382cd21fe0dd41b790f71c5243e2166c2cd01360ba478190f685d302d41bb90fc859b02d49ab42a185424902153c5591c9102d605980b51f5a42c402c8035054e441419d82cd00aa43441b384a522060ff487c92b905d2156495b877f21f60fcc92043fd854e44140598fad06760b34881803500aa0d9c82542cd854e44140598fad0136026434692b707fa0b3488185790bad0b361b380352572440c16690d089a30d9c27e44a5830a129488090ff06f20dcc26890f687fb0a9c88280b521620ff40c281832202169684490f489a3229c87c43fd8d1a4adc05a90b101663eb41fe938d20110ff61fe90ff0d1a4adc3458701067602cc7d68035016a42c404b84d10b2a43e470f83bb0b4a34ec1c590f710f6440403585eb829a054484680c7211516960598fad0676387c1fe90ff0d221b2c05a90b1077610bc283815b0e1916563c28503870a440a268d0fb0a06134487c450387fa43fc3458701054e44140598fad00b202d485883f311aa5384aa9845b0ace43d473a910089a343ec34692b7054e44140598fad2206160c77890f687fb0cec1539105016a42c40598fad094a134480483fd070613f6825910289a31a44365868d256e) (q (ReplayFast.packedGroup 6 0x60c72f90f481d7057c8588063007a053403e850700060004075806d0d2a1a6c37c86cb035a023c0c28183220243d42069303116a1f6487d92b30ba103ae1e2810b21f5030e01e814d00fa141c00180eb08be117487c91010186057c85891b30d8e4adc03683bb078a4c0c87d40c3881a00f40a6807d0a0e000c8468187018603f41dd806d0d2a1a6c1ae86cb025a46cc2548681216103f684680c3030e00f40a683cb00da1a541ae812d095246fc25790fa81d701f401e814d000603f4383869b01d601b487c83bb078a43ec8df84a9021642340c38d9082170534981815f22023e4c85840fd829a01f4283800323be1b2c96291b3211a057c85840eb86120dac01e8507000640d443d835121fa4404047851d1cfe42c2006c7010d620d4400680fc81a7000c01a94df0d1a1a4495b86cb00da474ca1683bb09c9028600186388127000c77286930e323cbc3c290fa80e33b941de830b269e1a32037c00309f626dc880404186e6117c27a94de8007000c858807100de43f404e80032162000403790fd0a4601045e781c48083000c858806f21fa148c0208fad006a0004768814d01263e1c21b842f015a0fa420083ff080a0eec87c90fb00da0c3434a86f9074a440c959821701424d8205ad4e321f1024e037809d21f9010603790fd016a0f3c87d8093000642c40208161211a05ac80480bd029a044482a80eb01d244041fa84b30f1102d6049806f21fa10bc03790fd000642c4020816b2012047c87f809d871e440a049c003216201040b5900900de43f4291811f21fd010603790fd000642c40008093038a148c87f902b023e01048044093800642c40ca809d20a901be0008093000642c405a806f038502d600180b5216101be069809300de000c85881b902163a4ca249009002e0444083905482173b44767806f01a619e411190d081a7000c85880010126071405ac19520aa01bc04ec1110139024e04990f907da01bc20a8003216200047678ed1029a05ac0b0816f2012423405e93570222047c82a90ff032a02d40e480d301d24404085868305fe1282085c0e9032a05bc20a82f5020e36d42708395124a4342074c19501d103ae00190b1032a062c88080e9a60a034467584fa81a73b3c76880d305de43d475a90f3220643442ac905081a7000406940b580de000c858816b2012047c87f816f00023b3c76885250cd202d487b80d397c2434205ac06f000642c40b0908d02d6402408f90ff0a3244042928507016a43ec2598bc8816b3b4400190b100de3b3c0b7866902d605841ea8fe121a1010602081ca812701bc00190b10126027634b90088127024c87b80032162044408f905521fe065404e80b1870e440a04ed25b211a3b3c3418ed1194a0ddc3c28e83054643ec2069101098e12cc68d84e31791024e037800321623b3c76886972012044408f905521fe0654117837f0d06329491491dd220501e61c6910280df000c858807121a201e403790f7012643ec18a910300960e342ac81e9068a4e74963409380f205347d6806f21ee474c34c85df22064a74882838d0ab2160c2d190f90ace2d5a03cc06f21ee10542ef91052206160c9ab8079071a024c82a811120122e9c2ac90d081270e3497d80a7201101e687f902b023e402406280ea80e343fc815811f25fa4022037c3771f5a01c437e8fad00de01c61e4869904d901be1e4803d000642c494e910321a201bc804807121f24bf481583870bbe412c88240718612056a037c00321623b3c768811f022243fc82a806f21f20e1c11792ff005a03448ee836080df0c24198854726e24bfa035d2ff20a9000e00181a9024243fc246811b2012475c035806f01da06840a680ab211a440406281a9214243dc01c81091fea0a0c813862928063adc25084a31f5a4b8c55f8b05076243ea037c1a908ed01ae0d4925b23ad000e0d4848d2202046c80491d7018a18242fe80031f5a00d485090f700d63a9c1fe9101030a054401a8059264901ae0628ecf1da2041c92d809d211a054458290fb0636236c8684005818a428487b803506ce4ae41bb878521fa38ec92d90fb0f0642340a68b04800706a408d90090512475a000c093012e00042fe806f216201ac7d68005029a000c08d823320120104074400380d63eb4001910100de42c405a90fd00f243cc038821d21a101e60c2850f07de403497640718006440403790b1030a02d487e850f07de000430385fd0c1202647678213211a016c933400580d600147d6406b8006440403790b1016a43f428783ef059a175c20f8715256e01c403c900900de42c40358097029a05440f74079816a43f4001910100de42c428783ef059a00ec0ab812721ee01e494a806c80f301ac05a90fd01360eec1e0931b21f501be03c8699012e026404d87ff1f5a00d403580b521fa3b0c5db806f21ee43ec1dd931a80f301e480480970132026c3ff8fad00020b3434794df022208bc82a4079812e026404d87ff1f5a00d400085fd0c120b3405a90fd01263b3c76880c900f243440e988db060e440c0f685470ab243dc1e48ec30dfe0cc203cc04721a101ae00180010c1212a4260806b029a02d487e800322020fbc000809701a60aac0a190f5055e092c0c890f300f23eb405890b125da143c3658233036501e6000806b029a0aac87a80032202064405a90fd0006) (ReplayFast.packedGroup 6 0x6cc87c81130396055c0aa90b1211a4d5c003868b025a41547f180fb220104b606692fe822701a41ff838903610416034807911c501a60348213220101a600290090226423405e80691f5a43fc0008ecf1da204141e983d521ee04b404086ad029e1a8c858412d80d23eb408283d321ee00040968083029a054485883d51d9e3b44611851f00f904b602190d0820b041400d933a820b531c87b84b7081200148048113211a02f40348fad21fe000c0008ecf1da202140a68e150d560d740a890b1247e47fc93584a9025a061c0c4905521ea39cc0824151800a402487f8113211a02f40018e150d5e0542093c51d0869044e109910102260534994802d23a9044e08990fd21fe01a47d682132202102425d931d21ee00148048003024e415405d8e150d561c0481a954321f1049e1099101033e12ec20480670002033491c8e971e125232089c0691f5a00041ff83cf022605340b74113800201a47d683cf07fe05bc0348fad022644041e783ff21fe058485883b30a1a00148048003060e0c5418d90f721f2114c1b5845b0e4d044e25d8f7880d343fc002900900d200ec08990b102ae084c0e59101024e423425d84ff21ee114c0ae9055021e141c280415d897605ac40e4127822642c4002900902ae072c87f80bd02fe05443579191024e43dc36384ff24ee42020a8c6c902a1044e87f8003039243e41b994df02e20e740899101097646f40ae41c9873a044c88081c92a8642320e4c31b000a40240aa87730391085e402910082bb0014804815d0395084e1ce81128417103418d8f50822743fc87d8005201200dc001820b21fa0dec28583ef00aa1a2c34886930e021cac38c841f0776084c08990f710f6506487c42138a1643ec00290090006101c87c845b08a21252089d0ff041643f4285837b07de000c0029009006e01543498719083e0eec34586b102264154348872b263612a45b7908d019a084c1a090cf0f0a21fc87c809f08b6125a109d0ff21fa0dec0029009000600dc02a868b0e5e1c0428583ef0bd643e422d873306aa13c4277830f032237aa105c00104160d7c881420ba1fe00148048037000643dc1bc80550d161c0443d859521f107be27a80548397440c0e590d100061dc45b59356839743f400290090076000c87b8e4d0d321abc0e5845501c9072e0029009017602f414841c9800a402401d800329be3a641dd8b8902e305c484641b386fe1e120d8c3cd02ce2b5485841718d1a4adc0b841a9800a402484681550006000487b8e9b1f2243f487f83ff0347148c21a4171800a40240aa94f082d7550491c416787fe0014804800102ce1a44365816b029a055c7d6816f810a006c1d9416b87fe000421a80030a0e145c0d681852201059e0029009006e0ffc001800100aa0d9c2194127800a40240a7812721fd056e9458fac82a305fc0a1c0030355049e002900902fe38dc87e88271f22440487b88a709fe43e425483732151048623182348127024c87e83130bd651dc2bb410b800a402400181a30332067c82a90b1211a053c8d94093812643dc28390fd0006039c87d80fd81621e12073cee504163cba061c4bb0a09024e00290090186415405d90f721fa43fc1ba84530a0e000c77280930d1a1a44349839b24ae1cac38c80e709323cbc87d94c90b36178c4d540c38186065487b90fd0a0e000c7678ed11dca024c349839b0e323cbc87d94c90afa15cc00f40c3a1ee43f487f8375000a4024229803f0a5610340d180c30a6219840ba8505095212ec99090fa818742c487b90ff000a402422980052012000c92d8907029e423201ac03923890016076807d0a0e000c0a680051f5a05ac0b290b1211a05fc01a90f7018643f40d680d38d921a3c77240c3806a43dc0028fad02d642c40b2908d02fe05c403e814d0a0e000c0008ecf1da200e40d686c90d1e01541b38379257243fc200843307b6410201ac0051f5a05ac8588165211a05fc0a6807d006a538c2838003035a1b2c8688c2707b23b3c768821d044a43cc75392ec806b00147d6816b21620594846817f00b6053403e8507000643f401a90f907da388201ad10316d64342002c07d029a141c034800521ee030c858803521fa034c1b380fd26ae197c1898e4127e5034e00194df01a61a4488086cb10cd00d601a908d02ce001487b807d1d9e3b4408590ff071241041eb83410aaa156c872410b829a000ca7190f906e61dc201ac0c3216200d400290f700fa05342838003285a1b24363868f256e537c03683670776304207ec5310a5e4e2c9ab40c3800a43dc0a6807d02be423419d8003030e030c28e8523220243fca9886b324ee53b425484b309fe43ea061c05921fa440c061803d07da0fac87c90fb07021e12061d0fd00061a5434591d329be43ec1b3878526ad00f60c3870a800b01f406190ff000a415401e8325029a141c00180011d3643f429190b123661b24363868f256e537c03692b922060eec075c40125ed001606190ff00fa05342838003018a4c148808e9b21fa148c8588185035a1b24347800529bd030e061905501d6423403e850700060de4a6f86910d9650b497e90b081d705340af90b101d643e41b580fd07760f241e290fd21f63e4c88084bb292d03f601e80031d3103ae0af90b10186415401e814d00fa141c00180eb077601b434d86cb035a)))) (q (q (ReplayFast.packedGroup 6 0x1b0c1d48f8f064e42a2034c0052012004487b803f0016001c87d8003011e423405e814f096601a4072408f811e027482a8507000a402400890f7007e001c87d800b07ea061426e805f00063884950814d0d1e4fac02a84bf2572111c71d409d806a023c2908507000a402400890f7007e001c87d800b07ea061402f800300023b3c05d810f013a08140a68fad08c643e471d802d00360c740a480852616020a047c00721f6004487b830b000a402401f800b07ea061402f8001085e10dc1dd840125421bf495c832e806b43fc00390fb00be004487b800b07ea061401a40798802339a034c6c100510046005801120aa01a400290090176001c87d83f5030a017c001820480d3118c05a401180d20d9c008800721f6002c1fa818500be000c7678079211a440c05090ff29c6023c87c84a9061a4fac91c8e21216a141c26f929d06ae159c2d3864117b210ba050c00721f6002c1fa818500be000c2868e20811f538c87c800721f601a41b3801100160fd40c2805f00063884920850724be48241dd842e80f30014804800721f6002c1fa818500be12cc922802880d3001c87d800b000a4024001803700aa04bc345403b806e4714925870c80230014804814d02ae4cf47d6400b800e43ec880800b07e60fac87c90fd0022229c87b40118022001c87d800b07e643e41fb910509a243fc0029009006e471434886cb0d1a1bec047800108a60c2c19783bb078a3eb40a1814d28524342005c00b21ea060c00890ff000e43ec02f8005201201e47d6803b0182028487b801121fe44041b3837300d101e605090f7002244040008ecf1da2030c1b3807921fa100c613933d07b202fa061c00b21ea060c00890ff000e43ec02f8005201200dc060d28f238902fe1628e190a3610c2050c00b21ea060c00890ff000e43ec02f8034813b0f14731403586f24a3c01a400b802243fc880800721f600148048001034a0274201880b21e6002c87b803f08a60c2c1bc80350d161a3434786f90df60cbc1e28fad00c21f648829551074205fc0c084a9211a415491c80cd1e123a5a005c09d002243fc00583730169002e0029009006e440404e801121fe471434692b700163be47d6400b8d1a495c34586cf0d1e00148048037034a0004201880b21e60b1c00390fb0006018499e87d9029a441495982072aa20824005817f01c50276880800121fa02847d680610fb215da03cd0ff06ce0dd41b790f700d3396c87c4011a20201a40089357220201e400081f28023440403c80052012000c000809d006e015434692b70022100c28b843107760f640ad4011800600148049101006e0154345800721f601a487c83f300be004482a81810e150046880809d01423eb4022806100f20a8c03490f9000e43ec1f9830d00060014804803700aa1a2c38083530c4211ac02f80011d9e3b44061817f0296060c84690f5019a3dcc3ec827f220a0c642b48031039a004405f80c10ed21112061c00721f60fcc02f870a8143001480481570395027600390fb00d243e41f9830d00f243dc050809d00be0a8204ed25f000e43ec000809321fa100c21883bb10f20e8a049d25f012501e603c809d00f2028687b800721f6000c283851701ce43f204ec09d21ee001c87d800321fa3b9434586f9012721e482b4069816200040348093081a478c18e80071dba13ea034c40d0a2e31e2003c005201201a407d90b101423eb40ab81cb2ad202847d680fb2162001480481570396001c87b803f00d2000c0b383bb25723a62050c0fd079e43f407d90b10186440428783ef0776044c050841e8187030c87c80fb2162001480487852a860d9c84690a90952082a061c0fb216203f41e790fd000a402400180c3211a016c0bf814f07da144471040c38216034c0cf80c281a703f41e790fd000e43dc1b483ed01f642c41dd80052012000c88080d3030a143c0d6841f029e1c5c846929d02421cda085c0fd079e43f400390f706d20fb407d90b107760014804800308120eac88080d3030a143c0d6841f029a053c389908d1fc64fac82a40fd81f642c400390f7000a4024001800101fa43f408580ab07d2101c204840b21f244040699105030a143c0d6814d029e021484680171dca3ba40a2868b09521cbc2e384f28217057407e90fd01f642c400290090226042c87c91bf260612a4854908c821703f487e80fb2162144400180fd21fa001c87b8ee50d221b2c1f6815d01f642c40029009021605ac061908c82d7016c0bf814f1c41057607d90b101fa43f40029009000644040c2850f2166034e00390f70006034a089c00721ee0d9c1b4878521f103f607d90b102ce01a207dc069000203ec7d680fd07fe0f3c0d140fd80d243f408980fc82a312a47a841138006001c87b8ee50d1e01a40899055025a423402d81510316440420485ee82a30fb4950411387da01a40358003000e43dc772868b0d621a3c3fc91010a321404846805b030e4a82035c005201202e405d806a81f7001c07d83670f0a4ae207dc005000e402407d908d02aa43dc01f80031d320eec0d440fb80b201a40029009000604b482a80bb01f644040c781130b2a43e475388f0822701a4096905501f6440400290090176001c87b800321fa044c07ec0fd21f1044e1b483ed020b1fe423186bb0e123a12003c069000a402400181051f5a) (ReplayFast.packedGroup 6 0x4bc2f0416f859237320b3c59f02cd05ae2fc91f081cf064c0734169830606aa0b3c8b10b6105769b58fea829f17e40a7415b8a8a31520acc53d210d055e30787fc82ab199c2e2414f8be217fa014c599075a4354014922682970afc8d78d5528bd03ce16180f282934be43be86870b8e0b949f7947b09aa04ba096c12d024e28840268ac6828b4fec03e413f81da408a096cbf309ae2fd2093cc95171e04fc5fd812d1a4e215462b824500fa049c585412d9a52184c67e8b8f025a315c299898e825b04fc0968bfa8287286c151413f827e33f45c78243131e1b8c151413f99fa04fc64a82c709b2297462987791a5104fe3e0800b1a3a04fc163876b192904fe67e800b1a3a32540df82c3171e34a4903878b2422208462b945d241e1c6a096cd290c2618cc3ba91a304961f0409682c70fce3492097c19107de4702096d459160d049e694867905822e3c1468cfd131e0a8c30e9347152a3492092c6551c3a19fa090c3352549044e58a8272821f148c7c3410ba0660ddc8164105a5b2153a07ecf4f06da3cf207dc92f1586037c59540e98f5a340a073c161175903968358a0881c743341b690c881af225c4aa40d3a3fa41ec20a8438817f24ec49c80d7129224ec0698943017e136447d40d780fa24ec306867509964b5449f86531fd2245a065c5990195034e39185372752252a066c49b00f9030e458807c81834b2c400935e817f013448b40bd8da2312c18040b58f463af2058c82f1e120082050c0a7128a0d3c49e409da2e6079a049c80d0fa9023e125861480ff39b48d940799eae3dec0aa938280e32d94a5180d680df037406d8b5e80db05dc7c68069816601a2035c1a52385010615d820d05ae0ad201bc60f0b6e3e5ca1585cf05aa050409f820d006e1ef419b8342806f16dc00d833f00fe4ebc4fc90af0a7a169a01ac5c3201500a62dc88ab29a22ef40258e0880230e04914400d95ee2bf42f18ab48017141c03e4007894211b47b5400583125542001c87526290006000800d000617ac87b4003801643fc0008367000a402401b800d000e43ec001845300e2140c87e400b800202c40064001801642c401a90fd0002010410b4001806a43f4014801121ee002c858800106f239dc87f4041800a40240018dcf0546001c87d83f50082004487b830b00061a2c37c83a309ce265a020c03521fa00340008078806b001c87d801121ee000c1bb8ee501ce1a2c34685070df2024c82b953d220100a600890f7001a001c87d80030802103487e910106ee3b9407382a30d16137c8244011801a0c4ca3b800d29c615dc87e400d805200d40a6800b216200340ca90f9000a40240008ecf1da200dc0088373257243fc881852325821dec841910500823eb403583bb07ae01b4074817905de1a548808f7321ea1bbc12f931080d7002c8588029002243e41b990ff2206148c8e640418a460f648e6403f8d26373a014d3570023001c87d801121f223543848693005100d600890f9000e43ec0029009000600d49ab803703dd00d60068035007b002c36890b0806b002c85880350a4600347678ed1007900d600590b1001a065400081c4802300d4008800b216200340ca8ecf1da21a0c01ecca5000a43fc00590b1032a001c80480030002070c341925b2856483484684c5143a0a5c3398125245500d6008800b2162003400390fb000a4024001800125fe04b40688685211a440426384b303e1004600590b1001a065400390fb000a4024001814d006e004497f806b025a034484680350a32148c8809357031612cc9274011801a43e487f845b2202004400b9304802343fc00590b1001a0654008803d0d063e14679403d88ea43fa008d0f921fe116c880800b216200340ca8ecf1da20044341925b194a00d6593806e8023053400590b1001a06547678ed10a3a147c08381cb072600b47d6925918460f741a4400da1f2001c87d80052012000c01b800d03de0034002900920aa02ec00390fb21f20fcc02f800306ce4d5c0089101031e0812008c00b100a42c2006c00d20aa43e400590b108c6117c88090ff00220d9c40293568023002c8588519033200148048037000e43ec87c830d07e6000c02a868b0e021be4a709209074a170425489f522090036002900920aa02ec00390fb21f20fcc00590b1000600041dd801121fa003487b92b9020a44042018126801b415400890fd077643e40068fad000e43ec0018035008243fa01ac00b006a42c2006d055002243f41dd800721f643e41f9800b216200148048003267a05848468187006e003487f803587123ac2006c37308be0154006868a80230eec00390fb001642c41e083bd1f5a43dc022916d211a10540029009000e43ec87c83f300be000c9ab803700aa00f4345400b8016004487e850f000e43ec1fa818500be0014804800302b23882014c0052012000c6e740118016061400390fb000a4024001801121ee00fc01a802906ce0e0c04e90f88053004487b800b000e43ec002900900523eb41e2928b025e1a52014c011005243e495c80a0805300a4047803481430014804801121ee00fc0058185000e43ec001809da16a1a3c02a408f800e00047678ed11c760c7400d802d080201a482c866102d20524796808280d30f6c70c88e8805301a400390fb002243dc185800b000a402484684b30052)) (q (ReplayFast.packedGroup 6 0x57435f80191e9108be39a936f1c1a54e2112c2c91995085e08f905c80df24cc0378a2501be281208ec11d2155084e5588ab305922b1208bcff1200a045c7ec4209922a23f2092c209017e48344aa82131fba1b6c3a781251382362c4de4213841201c449e420b81b23e8a104c0530545081e5b080db144d081633b928327fa36e2092c2a300a626ea08ed0d7023a3ff2069c1bf114901c60928071040a081c2cf859d1b6e370c0698d47116e36fa069d20d1832370c30f80d2840f081403886770c1a19242fb86110c4e3fa46a382071b6e034e6df8dc3268252ec069841b1b61081e435807c840b01c433b82050c92189c59a4205824a01c42ce8b34824b01f4161812501224fea092c125037e47f433b920d058616ec2db83db20f247d4077801926aa07a46fc8922824b0b0c33b920d012201f40df907b23fa122c9fd806d08664294080c09900d501c6306856700e20a8c08081250b4616e40488d5700f904961618677241a183432485f71fd2043421781bf0fa6122c175410da02248a44ce410180e20a8c0298922818338340804071818248341b38071021a167c0f7410d80e219dc90686490bfa248c0928b3b159a332c16382c915c2515c099810d02c205947f341f3837e01f20f7cacd00122cca092d20d00e2159c09281ef21b251940f94125a41a248c2b381250da23fdca32936b03e707248784125824a05ca0f8d40304564bcc85091190abd07be7838c1a83d708c43988226839b524c38f407180e2167c1b381cd0b8e186c069807c839b03049068c1f1b7a002612186230a6a152c39f87470dc21ce436f826104ca15b42b78fdd031a1724088800880e3159c161920d039a16e403885d303d6307c6de8dc70a6a152c40093fc83d7171c842919d02323cc44dc41cd8cee19242fb80f283932cec2e68b36824b3dcc7eb40c181822efc33b86490bfa48345b085670b8e332c16382c916da54e4a2b94590e6a04cc8918e5920f62ed489040c1835648345b0856701821cd49b78e0d177e54e48f78cca818306ac9068b610ace07242cf8bb9018219540928ed516da0b245df40c1957a19dc3068fe9173203042e38bbe8397135c5d240c1a41a2d84060832d174907262d182a3012203cc2aa81b11fda41fa0d6c053017d06ae0d5882b241a19dc00081ad03fa07241618c4683934dac7ff41c5a6e2306a0e1c1ad000106ce2fb9284836334541bc8373221106b670682fc835701f405186770c9a17dc415920d0c1a00047068d7b23ca54420a4c0dd017d04f6051807c816b01f423580b50c5e26bc4d486130b86034c3e140b5816a04f40a0ca871ae104f605a847f263102d623e80b50c2e11c403e813d1a86369431987770282366c2f18a1e82831d4c71c93ed073a4b24556413d816a11c403e8653121605040a48c2b0b8606ac97c813d1c8e1df4537845b0e9e14e47d441ab804254ac571413d8a7a183c3158e4709ba4a6c09e802b002e093c009414988e205041b381490356226c0978a7c83570d9c9f68a7f0dd604ba0a4c5cd0a72185c97c8e470efa116ca1f414186ce365c795889f15020eec9f681491b3902d61b380b51aea05040d58a8d09b235e20d5c44f14ee22540974141951e13646be40b588d601f405a814122b64a942dc8ae28283109c2db93ed17d904f620e813d0a7a456a05ac07d08d60ce42b08f2b1a8615642a985c3016a04f43f084db110904f645d8ae2816b0ce42b085590ab6112418b8141027a391c26e87b9016a4fd42958f5514b106a69a990d682bf057c07641a38fca1c8a0ccc58126d5062e86a89ce81cf039c0b08a5882ff01f44b7800f02fe22c44b4818b0b3e3cc44b3418b801e05fc4ad8861129a22c44b4849b0cea183432485f7017e090c9ad89192a52259a0bfc00f0cea18340d1818b033216dc0bf80b712b5066605f81a312ce0624007c96d001e063c4b3400f83321dd48d187770ea6258c4b7896d001e25ac2e194830b6616bc27584ed28e1003e1ce800f033224640d4896b0b72183c3ba91a30eee1d4c4b1896f12da1e9ca418c91293e13744b28969097e52442fd8609089212020d4c96d017e0e740cc877523461ddc4b1896f0c2625aca418c910b5a137427584ed12ca3cdc25f82470e99003e0cc877523461df434387770ea6258c4b6896f0f4a05644b59483218a105c64884ed0d4e1aa436983a903520e8c007831103d652d20d4c7a503321df4343815912d6105c4b78775234625b44b1948309da1a9c36985c30eee1d4c2d785b30a7607aa0d1c95f09ae25820ccc96f25f225b20c7c5e3017d062e4b284cb12c106260c2860d0cea4c2c9a5895b295626020c2c159030a153c1958920830b05643a387410dbe1d849758919126206142e1892c830b19d430692a3123e1f1447c84d91241060639f87390add05fe4b084d911fd05c62f1812682b305644c94029805253420acc91d02e225c433b82c102fe06040ac828d218e174c790928282b305640c0c5c3132d05660ac8181132d05664a8897102fe05c43c6874327fa05644c8418192a225c40bf85b902e205bc924895c82b300a40ac417f817e05c409387e50e8e1b7c975895d10aa508c4a8417182e226544cb92f90b861df43ba82e50d0e468c16384e9131a1dac4b84171932a1ebc4818997025f4be42e1877d09aa0b9472384db0d0e) (q (ReplayFast.packedGroup 6 0x237479287590dda4e4442582d511ee20e430f93b2822f201c03e86790436013446184cd111d04063b5807c81d71b649c840d38f9a136440c40cb85b62a6a060c0bf25de05fa05ed30104610286018881729f9022e7f98158810b48c418240839c5638b4334406d839e5522004c07d0012021433b81bf0916483416191fd20f6020c30680911aae10cc03681010601021604180091142014c1794071905e0aca004c8b10106002433b920d0c1a01c40428531091614b420a842d09ba02f4065808b03d24dc493782c126760c0416381a5105e3a844a38c1b29b22d1c7eb843b017e05fc12280d312ad022e0458677010a00249068071116203040508ba881a741149ac89dc814319dc90680d30141030633b80850a6210b44588083241a03ac060950903f903ae0458677001248340388ba881a7030462381fc819719dc04280912a56167c05e8531085a48340d580711162020c306822b24ca032c7838c1b26d6156c7eb907924920bb40bf91071f660822065c0830cee0214298842d012254ac2cf80bd116208ac93286490bf2483403880cb03e203b2065c0831fae41e445040bd811602f42cf8335072d02f633b8009241a01c404588b1005e07f44e78ba8814319dc29684dd0a621054906807120f2002408b9000811719dc0428531085a024490681ab1162020c30680cb017a03ac04589cf21b1022e33b80850a62538c06580912a56489c7d24085916206ac33b920d0c1a0bdc042859f0c9217dc941808b019602f491390d8811719dc0d58085010606fc17b859f0c9217dc9418a310bf60bc4906800900e222c41cc851d10ba04741cb8d3b066a12fc2e9859f010608ac2ad90f124aa19ac6a94085838206fc0d582f7241a22c4041809101164fec0fe8019010a05742de408ba41a002433b807101162ea405081e8811706ac04581bf11620024906860d069a024405e80cb139e3ff4037894525be18940c088cc819722c433b80ca811706fc9068677001201c44588783188e1db40fe8ba921b2022ca9f8f548197022c1b284251ea902f60ff80ad2239028690681ab05ee0bc40e681b91162020c4e78e6101220e4ca0687d1043e174c11f4083819606ac04180bf241a19dc03e80711fae0bc44e1934b014206a405e88b1045e084a065c0ed241a19dc03e80712696028404180bf037e145205ec053156d020e9a5920d0cee002403e80710142020c06580d311624d344528427038202f4a648e6f00360ccc47540d381a6032c041807d0142483433b800900e202f607680bd2001047607695111fc9034e065807d0cee1e140698f550a62103472b81c11c523d12069c0cb010601f4050920d0cee01c47f68e3b0c4e1e0c32486a50352061448640cb8cee483403e80710142020c06981bf20f647f420a84dd0a2a06144ab4083a41a19dc03e80710c1a16dc0488d57010501c63688070810706ac03e80a101da16dc33b889d0c7a059c00480cb0e76483430680911cfa4e0417b8ba90a623f5ca3281fd26de4cfc21580190056076c0ab84b901062b240ac8d95089a11bc2e1820b1fdd028630681e91e0e16dc0488d57035606bc9068109014215642db81670cee032c39d936b1cfa0bdc7eb81b102b102860b385b70cee032c39d920d26d6183432485f70112355c88a90131fee028208bce4b29e6251205ed2df00de49ec423408b881a39bc2ce876e811303b460d804f1e0d01c6a6b852c8013002433b86270c92167490682a300e2022402989550486095c36d87450a9e0cac4d24089801219dc31386490b3a0a8c2cc8053137101c600486770c4e19242ce81ad054500269068071017a00249b8810926d61db40448217017a04941b3920d048d02269068071017a0024092836726e204249b5876d201e3f6c08c8246801301c4076920d035601c409280bd02d6022c17b80091422022406e8ba4811308cc55e4009a41a06ac0388089017a04940b5808b022e0bdc0048a89182e036c93986db0e9e2ccc0ae8e27040900261b3811d0012289a08ec53501b649f208bca8b1776036c59a815d1ff9022e90681ab00e2049404480bd02d604740458a8b1776036c08b408b811606cc0e58b98836748340d58071024a022405e816b023a0d9c08b820701b60024544416b86ce091a08ed2531ee62d9408486d10056005c01681fd118e20c451a8a27151e0b2486940bd824a19dc2cf86490bf202f42e994f921e2072459a40bda41a02f49b58071024a167c0769511202502f633b81250b3e06cc324408b824a19dc045859f02d61922045c08b269607a2045d20d024a02240458367048e02f45b286d1023902f69068125011208d4045c36702ba2cd40f78abc811304940388677241a0224045873503fa4dac0ff80190132021437880828113167c3248f4b0bf247c404485b929f231cc7ca9428811704941b38071241a022c3b681e926e2273c02181ed0212074c0ea80bd216e098205ec1ab241a042409283670c1a2dc422582471fee18f4048860a811701c404580bd046b01c407681a9017e24244d280e11ff902f690681090d06005c04b934b0105022e0388677241a08d408480bd002e0b040454235824a0d9c038920d046a4c346fc8246846b04941b38071241a08d486b9353048d09867eb8247817e25544dd8009137108d63c1898684673ff439a81fd03fe) (ReplayFast.packedGroup 6 0xe6c19e88ef0006203c0688f671e9a015a031c065021e16fc29e80d30b36056c2c99149016a45740028395082a4e12002c59b0712156c8ab8005229e102c63b400587da166c1b3856729c21c0c383929d256e477c05c824b049a498c13b8063224a44bc00290a28173166c78e853d0c1e18ac7bb80b9101e01845db8fc681733c7412f80b901a203547b3906d2146408c0c392be821f166c03280798b12440a032c53d0b364fb41b385470c5645842c7916f06b60d64032915707e202d48ae837f29aa44f42ea83b300724d14387914e80cb0e0c05a915c806318ac29e824b0caa183ca7f40258356043c2d4862b26ee06bc2ba824b013e16dc018806300ca009400a82b9208e09f4030806313ee1f8c7f98796806316a40d7809f12f60cfc2ba88770caa092c315950f0c1606ac2c081f50062004c06a82851ece0b84163809f067e16dc0fb81f5049602d40a5945f0c6e19843bb87750ea6468c03e821500f2069c3ab852e80f308545cf8079073a27fca368a02821f1604a87862b26ee092c32a8f0724ea3a3c7088ef520c2318c48d811b021e4d8a0d7c62b26ee2bf20d5c62b26ee2baa0d4c62b0b2617642c6418594320ca463741818a12197ca68416b8c8e41820b3cd8109b22a4a0b2c165152d054e34481531505059626c8d8682c30334004411782ca377c0b381611a36362408b8dd50b3e01f41c889b482cf05946ef8161019a346a08ec11d02ca377c31481611a36167c9d0807c82cb2f1c5a185e31baa36244da804d09b22a6208ec11d1ba9058602989ca826b0afc9fd4125a68e1b74390871d08d104766c48117822e377c2f18bc6822f2f1c08e811700fa1154458921d1bb1047668d832b022f183466a8c8100fa2a144da86750f89040618d83230b2d034e838809e80bf36040698c69048a017a069cd8101a6178c6c340d381a6302c42a8cb081a73604121805fa6b2361202ece3d0232386a02bc07d007700ec02e8057119624ba02ec98301a6040406c805d143a020483c405d817e017c3a386df00b2040450e89a1020203644c181bf241e0172080c0bf0202507402f41019306034c4d8810109b2244a080c2c1037e213a02fc05f13b2278c4d093431361034e0f4805f930624bc16085b900be024473e405f8c1e260c33c936d1065017626689c880b34bac0bf403b8076268202bc91309b226c201dc4d7136100de01d80370c6600ec3098617117100de08080370eee015c02c803b054a236402b805b812254ac03e4059858200ec152875300be01742d988e10aca19e446b84d31122013426a87ea80af1fc43bb921128461fba01bc7770ea6040401b8f2500b6015ca86805880af1ddc01b87531e4a1ba402b405b820200dc06985e30075015e0928722806f1ddc08b80370eee045c39140378eee0474307872d11e604d415d937f100600dc46893bf00b500de01d862f00ae134c264888d006e230209ac6e9024b4e4442441178dd2045c4149391109a0b5445484d909961fac8b388c4823b236447081178076017c02e8f2325f1040602f805d02021ddc3a9886d0b662192080c03b0c66185c42d40eb816a18da02dc05b00be230425a88b2807700ec08087d709b2215a01dc03b020221a201dc03b00f9023632a860b05664c2406a844a80b3227c26588c0807718340a68101011a016c02f805d0a0e19d407582c501223fa49fd805904420474849816502c2405485c8125022e449c1b3803a823b0b1404893fb0442183433a8fe910d6016c02e9419026a5264a33923f292e0edc08e80ab0a5200b40b08107093642448478167207d04d6306867501223fa4a0c82c527f60884435805b00ba47fc09a84bb298e13e4083903f2122017402d908f02ce22c424d85d3212e426422f925509ae220a0b3c05b00ba539484a83690f5e21bc08c887d212d04d633a80910c1a3fa408e816102ce04d208ec6750a5a14bc24d94e480b3183433a80911fd221ac02c805d023a3e7c7dc94191f6e05ac25d8fbd24b63e6c231885a82d73ee4a0c8fb70cea016402e949928ce525c7da8fbb0a520da424d887d10dd047602c805f023a0b1404893fb043e3eaa08ec2c501224fec10f805b00b204747ce4167a92e506c22384c0824b19d40488124823b024430686751fd2047409d9499292e04d60928528823b047409a84bd09763ce492d860d0cea02447f48eaf274a21ac0b39421024b126c0924167a8320164a4383b3064650547d881671f32016422e84631f9e3f347e88fcb093649548c1866b065623820b3c88309ae225208ed3f1280e4882075c67500be016402e80eb1cf64b947078eff25ba4944911852e81d7040407541178cea0584a69848b088503ae08b82bf0ff6204407587aa822f4fec40a81170ff61e6c075c0df01d61fca08bc6750c1a1fec26b88531e661f1442f410180fa19e4080860d0012126c08e81670ff61fbc3cd80df099603ac3f984d70fee1f1408b416781220496306886b1fd20494439889f1136220479283292815049602f805d09ae21bc444834b11190476080811d0122059c3ce84d70249059e26c87c8824b13643ed411d820220643da87fb0fbe036c07588410caa136c3ce8880822f0b0c0df8091022e21148f688bc822f06fc16186791e6620ec8f688868203228c08084d90fd10406476882502020b1c02f805d022e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac3bb874101a5002e59a800b0f2a36c2069c7e51b7d022e04580c319762bbc0698cb701aa004c65a40d596ee030c2f18cba8187034c65b80c300fa044c3068aef0cea03549858c0c81ab035465a8675022632f4647860d15de2f5c65c8d4d193d044e5bb8c3d048a01f406a8cb526b232e206ac0d3196e166408940d381a632d406a8cbb023a01f4089c975011618a49d08112823b25d42cf811380a6323a07bc5e100470fbc01140d5997a523c65c40d39e6232f2049c5e128a21d82045c08b191e024c65b80311976183406a8cb50a6a01f433a80d3197a171c9568c9f26162bba06ac0d5193e024c65b808b191e32f420987630e862f9431185c70ae232ba06acaef0b6e00c465d809101a60af40a240d3812632dc65e8be5044a30f2018cbe516ee090c0498cb70c5e00c2049c093004232ea049c07d197a19d40498cb50c1a32e45f2861f0116323c29b85c3255a327c57785bb26163f4c14940a58c12222a049c07d011f16643138ea4811b19d403e408b804232ec045859f197a2f946578625011a01f445893a1196e17f42fc8ccb23e20b1c7e9808f0f1e19b42738cb128b23032047c74f27fa32e2046ccbd0b8632e2045ccb501162b3c65d408b8116030c65b408b996a2f94a548b76806332eca1886d70eed00960c181690d96018a001c0130062000c88b862b0126022c3178299004900c6009862b0126022c16f40258c5e0094018408b82264dda009c62b0a7a052c0498fa70c1e092c0528013057a16e405a86550116013403e8e7d01ee2a1404682c701a60502046cfa7057a1954125860b011a4cac158808f01aa4bd470883e481ef013412586550c1e182c0ab80d5265a0b1c0a08a8501a71e1c17284e701a6136452340d38b863612052c1e31bdd022e315853d0126092c7d3814b0c1e000c052809f03c6004c045820301a603ac3bb87532422095c2f389b5296a2d8a069c62b0a7a052c049860f0496027c0f1865500063aac2dc860b0c5e034ca1580d5063e3e5c08e40d38c5614f40a580930c1e092c32a80031d5616e43058f41057a18bc0698581023a0a6407b411d893a4d22069c09f25ea18ac29e814b01263e9c307824b03c6004c15e8d8d04e618ac12580130caa182c1568179280640ba045c62b0a7a024c1258fa70c1e19540a5809f03c6004c0018eab0b72182c15e80eb0efa1a1c31785cf056e0ac4a9980d5058e0c7c116822302fa45b433d808b01ee09ac06940f7a0c2410463140d3a34e165c2df92a31959022e163862b0116469c0aa408b84d609f4045409381d61ddc052809324224baa049c0d30b6e024c026860f00fa284c3298d5715b1034e06980a501d61ddc90892eb18be18bc12e80df001d034e05280eb0eee484404f92eb0a7a183c31584d7099a095c4218c690482194c3058447089243bc56f4093814a03ac3bb921101264bac14384d726b9024e05280eb0eee4844975862b0a7a034c0a582570482183c07b81e304ba024c0098a3681ef034c29e814b014a03ac3bb921125d6183c51b80eb0eee4844975862b0ea6095c12e85e70482024c00981dd0dce080ca5a8a3c81a70294075877724224bac12b825d0482034c51b80930b6e14f42b1833f0006183c31586530245034e05280eb0eee4844975800304ba095c2f391170b6e1df434387530ab21b9c51e90ed0b861054a3985ae800703dc29e80d30006166c9f680a50c56047432a824b1eee044c9138f07089604843b3813b1819048605280f70a7a034c001862b27da166c08e8113057e3032089c24b05aa0aec089411d81d61ddc90892eb024248ac08e4121a5d630f426b8c3a823b03ac3bb921125d618bc78382571836003c2f293d10c5e4bac007825d0f5201f451982c3037e358492d8fe681ef0294075877724224bac9f680f71f4e20f207bc0b50b3616e4048853d0242034c0f1814b014a03ac3bb921125d6000c30788751176237c817827501aa024431782992856003c7fc952b0941029603e811d058e06042cd80f7014a04740c0859b01ee0b1c0c3804d0e464ee450f4187823a0b1c0c0859b01ee1c8c9dc8ac48303047429e862b0c5e2f140c080f7030e062ca3c826b094645720c3c11d030203dc16380a58e464ee40524181823a0b1c29e862b27da000c135858f0b7e0b940524155936a350c7ea8012823b04741148155023a2e6a0aac11d0ca654ac943411d823a0554026853d0296183c3158187264606040094187903613643e741818ca654ac315862f03ea0a641414155823a194c2db860f157613644f38d571569047607587752346283c026811d0e46520c3b58af309ce2bc208ec11d1765052e0f293af013d0476265811c825f06fc5c04037806e04ba087c037090902e601b81f880f300dc9494065806e1aa2031c037264d008e01b86a6800b104445740038b364fb429e860f0c563c74031802302b6000c0c08add29223df4a7c83351012203c4118f6702aa408c6ae8ac28007166c0118003000a101429e81a8800b14f42cd80230b2645240ad8003073200141ca40238b3601e4001c0630b364fb429e862b0b1e45bc01181f72832000c1c1837d106a53542ea934516a9000e2cd915706b214f42c793ed283201941bf800280cb166c8a793ed0a7a53542ae913d0baa197c1de93450a1235aa001c53d0b36163c78e860f106a) (ReplayFast.packedGroup 6 0x47c2ef8579070e3db202ac0071d5900e6003860f0c1a168477740078c1e183400385a124d23b1430786650cc6073c05e4007800e00142c085891ec2177c7ba4007800a001c7a18f4f0af6177c7a94007800a00e42bd9515003a0e540038ec48073159c002860f0be217b4306858d0b520d9c01c80550bbe3cfc4888703256e3b0c70b806d1d8d01563068f651e6a043c789829504d609c4793818d1ccd00e60038ebf0bbe3b1a003c04b05a1001600380050c1e183495d8ec4800f001c2b3800500ba020c1b38ec51d763b041c580391d720c2402a868b0e020d4c1fd8ec70af63ab202ac60d00aa3ab408c8eb3052a09c4727408380ba001400e8ebb06e63b0202ec0051d8a183c30683850b51001e00380051d89001e307860d0b41001605380b70c1e199432e8663000a0e14003805d0375001e05b8005070a0e0c7b5811f2a0a114c307860d1356063c02b4005816e0d9c04186650cba198c0028397017206ec0038e711dde183c3328663039e09c40eb80bd9bba07a205cc60f00bb3bec77740079e9e04446e7868b1fc63dbc28b8006800b02dc1b380830c1e17c42f686650cba18341c7926f26e216842b380b901ea0a5414c8c1b04be017405e80850602165c16d82dd000a347c72c40bd8bda17d417894470251017607a89d5017a01747b88e3e817b04447b88f471ed102e630781c50c1a020c05c8e1b052a09c471240b98c1a183c0419371016e0e3c332865d053202e492692ff060102e63068e6b1cba114c08f80b5136102de00e950f01fa183c20089cf23c5020e0418f0b014f012c30786650cc607a44e78ef706920f6405e40838c1e183478d85a90b420e141c785671e1a3c5c00086650cba198c5fb80a71e3e020c1fd811f1dd100e601c8eb8814f011c16840078c1a001a046c5c11b4500a66fa8df0803b02e403e80e90c1a00748d0808d005204d467f4029803a02e40ac812d016e029c97780290546091436a86e10286288486380c3024d050e30e82c92401030e09680b7014e4bbc53086da816f01f405c801d01d218347cb84ad00fa02e400e867501d218340a680f3016e119c0a1401d80fa03a405c80c3003a28fc0798c38828701f407480b914ae03cc627401d90a204b41228143017200a40aa81570546323c30e84cb09ae324c646801d024e096c64c4157828604b405c8599024e52ac64c415582b204b4122829b04322f8c15186e3191d030e05c84d90185050e0468c96826b136452f4029811a34bc09a80e9017200a4682812d0286037c0ac4143824e050c0964135825a023409a8d2f00fa02e40ac86750a12049c68280df028749f429b8d32826b02e41468c9c825b2e1c5b980b900fa03a430684d92342282a07fc5670385023604680ff017219dc074860d025a045c05b86f4825b132c68240ff811a3272079c65502690236079822501d202e40468adb24922baa079c08d158e2bac58180e9017203cc2e385670172194c3b289bf0e4a2baa046c0e90172183404680ff058a4f7207fc07d01d202e430687990ca6479407680a70b8e159c05c85d301fe40f4323902481ff171c2b385d308e640e2046c08d017103a607f80e915d503fe2dd80e9191a03a405c84d7018503a607480ff0b7633c426b8d0081ff2c34074c15701d2170c5ca8b110b720552074c15701d204b4a558b95156e2d742dd824901fd04b60ac815701d2199c32f8659024e04b49418b1102de0b243c686e50285055e0ab81690cce197c32c9283162105a60ab80e9024e2e5493d8bfe82af055c09386670cbe19649418ab702ae03a409692c301d2055c096861f024e16dc333865f0cb24a0c2e1878b0cde2b6c1638301230e27ba0abc5c301d2055ca5d92cd158e16ec1df8bf282af055c2dd927b156d055e07f8243170a135c5c340ff8c3e49ec5c2815701fe137410883bd1ff5055e2e181851eb503fe5c2839d073e2e2c25f843b030a2dd2074c0e90b72049c05c85bb10aa0a3417980a31a2e28bca55893681d32c4405c907d051a197c07485090b6e155469585d3160244fc1e583c3078e3f248a880ff22b103a658880b9051a199c32f812705460bf4163861d298a2c3205cc0e90172049c07587770e82068c0748171017302e4074807d02ae05a464e80eb0eee48440df867904ba317406c8d7f241e26d20b4c0b901d201f40ab92f90eee48440b4895904ba095c06c85e702d619e416181bf252e05d462c813b16c505ae97c877d0d0e1ddc3a98c990b8643b42d783bf191905a605c80e900fa183c2db804d15d619e416181bf016e4a5c68c84cb1a0102e6074807d0dea207c97c877d0d0e141c2e182e51c8e43b41f780b90e26549c20f41578e46055c50580371729055e55b860f0b720b1402691b1277e2dca074c0e91935052e3aa878d28661ca2074c0e900fa2e4c0a58c5b1a622c3c3ca8155848a4d64093414b89622ff40a58d350c3e0b1c32a8679161e45cc09394c51a61052e74584b10529051620483b8825f128c145412382d63eba090c2c30f3e53aa08ec4050769044e00185a681ab18bc60140d3a53e283406e8b968017330c6df80d31776370c12b93590db636dc343800b1b6235dc26c84d721da2a2c6a38b35082a04ba005c00b0cee135426984c91516351c6d582c31a15034e5dd800b0486091460c885518e9002e16c800b1b6e)) (q (ReplayFast.packedGroup 6 0x2fc24d818925bd05ae03e817119822de40b78ca115e205f433a803902d505f666381711982332497c87770e821f94662417195e205bc650804d148905be26b808a82d7332461f895925d6331c36d874519aa022c03e832b119a0074458800a800b00148d04089800a02220b4c0052519059e002894682cb00146a84159800a09520abc005050905560028ca4829700149164143800a4efa0a0c005261104de0028f82826b00146b14133800a0bb2096c0051aad007e002801e825700143e24129800a2f62093c00517ad04960028e90824300147cb4117800a1612088c0050d79043e00294fa81fb00147f440f9800a39e207ac00523f103c60028f6681af001479640d5800a4102061c00523c902f60028222816f001429340b1800a182a02fc7a91466037c503405b84d24d9a029c05b0c5e008414a80910162014c05c805500be03542538679016e199c919910280bf18bc02f805b003a0a5405880530172015404880210aae156405b84a718c6066487f40b7800a13646ab889711f9014e00e81ad003a014c44b895281630074249847b01ae02fa02dc05f00b601f40028021013e16dc8d0405b80be016c058802109b201f43ca89e88163017c00e805b016201f4002809f090e00842db87951f2e1364501894f13d5016e02f802100b601f43ca8aca80b702d402f80b1004202dc02d8b2c816f001404f85b7129e01f43ca8f9715bd02c6010805b25cd017e010801d017202c4152805f185e276c8c68d9a80bf0a9449482a52316030c3bb9211016e017c01984cb00fa0a941618679037e11e202fc2a501861ddc90880b7029a1dd437091a30dd212a403e8507037e02f460782432076017c06c920f18d902f606f80bc816f4b7c05b8fdd23ed030e79d953a817b0a9481d8ad2816301f405e81bf0cf20b0405c80b125f21ddc90880c301e24a5c06c82a51fba30b2078c0050caa013c0df8679058205ec111819a818702f4058804f037e19e406180d922ea1dac16391c926e61374219852e818702c497c8777242202e415292471fba2f7a027c0050cf2013a058c0bd01720a9461786190c661ddc0df87d30cf20b043b582c71042322406180330276378462680b08187132c6cd40bd800a02e405e82c1018616ec9df84cf0065030e1528897180902f61528897145902e60d6801c816f2eac7ee8c0e810718a43254033817200cc04180b700ab014c00e403380fa02f40028055001200cc23580b70cee030c00e811701e21f146bf8bc3184236046d489c52982090ca0b80df01f204947ee40f1858606fc33b83050ed600140df91c902420244176819d07b636b2074d0610039030e019805501720a3433b82c3060a02e40f98032817b02dc4cd801c817302dc00e805312f102de02a816100fa015405b859f09360e4465140b780aa01f424d800916f622c466780b701723e14a548be88173015403e849b001232fc05b8055093600245bd88b1199e14d408b861d00660a3c2e38ac10a964e54579873f0e7a118416288cf017102de02a81611999020e26b89a680ab020c668811700aa020c01080eb0eea468c3be86870eee484412f861329061f9c87680b725d606441678303004502e66668cd11882170c125814a816f2dec041c05501060a9408b8613006602dc00e80b901861c8c05e92d30b9e48bc06c820d064a0ca43d88d4e8187511407540bd817a1c8a05bc055010602dc05cc0eb0eee1d043f28b3e816f02dc05c8055010603ac3bb8741022e1f9405ec95918fd02de02a8083054a03ac3bb8753022e00cc7d385cf05aa50ac101820f041a04dc09987290842353c3b584d31b95020e0418055022e02dc01982c300fa19e40df9297167d02de02a81170172256405b40b980aa045c97c87752346184c01987230fce312403e40b780aa045c2dc803300fa00141618679037e355c94b95168107015408b80330586020c33c81bf252e3742041c08318f600cc0ef8dc900aa045c30986330efa1dd434391a300aa184c0198dd119ea1f9c87694831a96029e163841509ba363a041cbc3022e256402a405f8c3e0b24a3a8143253219bc11b826280ab1a2401980551ba601345a04055822e00cc02a8b4080bb0afc0da93f880ab22dc6ed40478832007201fc32b003900ce521803313ed00e6002930a806701f43ca8167000a01f401c8a8301d61ddc3a080330b7602448f2403980fa00e4430801d00a64c6201cc03902ca27dc02d893502cd00e60048161003a11ac50781410072017c514931901be10f412c86dd19f21c7422b4039800a01f408b8a0f007229e460589a7048649cc36a86e109b6050c69b8c690b6e3e5a01cc005022e283c33b8a2900724c6412c82430b6e1b5496d86e1028628da01cca691a6e136c53c40338fca29c2018c25f126a33045258b7d242a00c2003c8b7025500160198039000e001475686630cca183c0f48ddd003208b44e793710ace18347718eef00023b2c2d4803f038a0a64712811f023604447738e951ca60e341c382f1260a3b5c76d8ed31dd60fb448881911e5100fe1b38eef0ace00fc76b8ee50d161c044888edb0af2177c779403f8c1e2dac7198e611db63b7c0408b5701e21c2401f8e24806701540e88ef7008e012c019860f25ea00e400380050c1a3b8c7058ed71c4a3bbc76183c906ee16a45e98e1f1db6) (q (ReplayFast.packedGroup 6 0xc57e4095800633a2046c0031add018e0018da680a7000c574405180062f6a01bc00314a100d60018ac28063000c557804f00062d52014d3e1015d009e0018c330b8630da011c4c1006500866da803280270234014400f8caa092c058400d81b2132c0d1400583ae07f47068026800701f4018862f000629540104003801a004c2db800306723a240188429084e0144011800f15fe1dac54884090195000e029862f001a000c00985a70b6e02d40188005025d00c600780231406136459640238026003c006804d0f2a1532009c00d0026000c009800f004603ac3be86870eee1d4c248885909ae3682009c013001a194c010952b001e00c405a916b0c621ddc908942315ad00c6009800d0ca60084a95800f1589004e0078033002600c4010803b14e900c6006800f00060664011c0eb0eee1d4c9088d6d174635a4975949f18ca080c2e78cac802700cc00784cd1639003e007801325ce00340078013180e4be43bb9211291e00c4001805300460d9c01b89f2806327f4416892a8047004c00784d900c627da009c00d0f2a003400780210006022c26c8030801f0254006803b0042003c20a80b5000600d497c877d0d0e4f642f0400f801a008c04a803b0042004c053800d012a00ec0108013016a174c051800d012a18bc01d82990ba60084011809f03ca0b1497c8777242202448b98525001e250406c80ef018a031c97a816d019247a401980c109964954669400f801a02448b982c5013e4be43ba91a30c2618bc8bc8a5b25ea496c7f9929f12b2003c12583a7056236bc4e340a7a5f21dd48d18e4729064fbc92a84d71ac9028e317829915a102560538023001a027c97c87752346044457d80a30ed60b1c7548095242e0b943c884dd0b7e2d449d18a908223003497c87752346184ca4787e7058e1dac010800315f1029e01192f90eea468c3be86870c26007405387e7218a312457640a7801a027c391895915ce059c2554023829a003402680230b6e1d4433c82c3037e048494b8bdd15cd018e5718023801a194c97c8775234616dc01180211cfa04b415d89ff0c261f9c8e589ea8047008c213800d06724fb471c94c9072a003401185b706722afc03180430ca6029c31781e70532073c00040a78b6e0ce455f93ed1cfa04b415d8dc5014e46546c14063804600342db8339084e4fb42e986530ac6018c73e812d057619e40538e4709ba14bc17b90e6814f2d2c740924713d5018e00685d30c5e0a647ae90e71ffe49545a580df1235008e006862f022600342db86530c5e02d40978e7d025a54bc0114031949e523c5264023801a18bc00184a30b4e174c8ce8e81206d0036011800d022200c426c89fa806304445924023801a0444554800d00460444552811109b2365a011c023057a0a6c03e92f90eea468c3be86870c260034317948321da170c3f383ef0322018c167825f006219e47804063a61e018a011c00d00fa008c00e92f90efa1a1c08890c5014e29b452580910185029e088800d00fa136426780330ca6022c0618c2a80470d9c01182c1014d008e011811114720d9c97c8777242204449758037142d008e1b385bb0046050c053c111006e292a011c11126710036006802300fa0b0c0df803b0cf24a5c0888b4c8047003408880a70076008c6f340a782222d3a011c11124d90036317800d00460604075877523461df434381110c26029c66c418182223372011c1111802184c01080eb0eea468c3be868704be044466c8b7d21da1f9ca41819100460c0c4be82cf0a6632d20b3c13b02cd029e3f390ed014e520a0b6c04d23fd059e15f8f8b1c2505562dd83e3068e0f7a0a9c2cb16cd044648280ea817b18040aa409d897e00ca027c07d00771e543b580bd00760214051804f0fa6054c0cd8111080602720a9c1bf0cf20b0c0b34111817a044427b803b010a054a04ec42d013904460df8baf0ed61f4c065803b010a295205ec03b010a1dac05187d3152210b4212809d81960a52042c49b001100ee048876b010a00240df82c3003a013c1a0809d0cf2059c01d80a3051a18fc3238075022247241d390d903024d52042c2c30076028c0df8679052a021404880bd0b52436201dc679037e0b0c83c91f501de006401d808526a900ee05182c30076002433c81bf02ce191c86c403b809e0b0c0df867902ce066c1a087d302ee1ecc8fa803b0b5205b40839076833b067466d943b14aa336c2588c871bf637dc16181bf17a2170c0d384dd1b7618743b5866d058e2c5a0d3ca910ed610540df82c3058e20843b090ec8347483c019419d8b0e2a9a0ccc4cd0065063e32a807d018716ec06141838aea15fc05841718246056626b89a28247126c02a410ba27644d4259909a813b19d429783670cea05c409191991f5e18fc3c28e57081a0c74a01810b1fce02fc04e809102ca05640c1818f0fba41aa0c7c1a5055638d204ec36702e2048c8cc8faf1cae500c7f380bf003600bc732834d0c7e1374235867520fa063c048816504d238bc2df8199136602744e789db065643a204ec675013a38c20ccc16b08ca022a0c7c3671f5e395ca01906b021505c61b39305005a05c2091c64706ce048c7328e570b32062e2c08187939e43420c1c2bf165e500c6f2817483035214087417d98fa0e4c00e404b8682012c7e085bb277905c672b812282df) (ReplayFast.packedGroup 6 0x1ec95592bd172204f40768fff1c92015c2bc8055204a444c4eb4053800601ec95e8b91027a019c93e85e70a6e03b40828fff033200fc0f480531a7d027e291807c813704f4021813e812b001c019408da1be007486e4087807e3352033c00302c202e2029d34b000501460e0901a809301248f0404f80aa0824814404da45200d2014c78523c6009c0168028806f00dc8bb801d2309009e22081bb004d00de0dd81c122e1001e003810a806b07248a44031a1d600748744007803a019a001c003006a0144001c0370006013c0264003800e00c402680532956028c00184d7024216dc075407b808601f203bc43d0c3a19f2026c037011601dc018809f009a000c45b809480ef135c0644075837a45d2039cddd039e47aa038c3410f0a538c189815480cf451c84e84b32281018e0dd81c12265015e02b901880bb1d843af875323460302020d129003a44aa014c19329cd009e85391970966463a010d0690232454a00ad137003a450a003c007013e001c0ef85f314a9001e00a813b099a132c031803100e2000c00380ee802b009c32a807100060afc00a85bb01022da405b817907ce0f8c19290a1073a04e4101803128163c6200ac07700e2000c00a809900460e7430482b70062080c29b8f190eaa1cf42a54015804e00ec00a82bf004205dc01481b7037a069c0208f09014a06ba014c2bf056a0acc10686090fda069c0114021804e00ec00a82bf00f601d401081a700ba068c014405d804e00ec00a807b0042069c03a82bf034a01047848073117d00860108023033a0282020c39d004e00ec00a80710082000c15f81a7267642240d2803128323c244318323015e14dc445809b047217f4046859702224f8c1e38f5a8083021c013c2bf018e009c2dd81290cf62cc402e402780e2000c0188537018e04ec05380d7285617a407d82c7008202640d784dd0876182433882b704064ec40288243004d010607d82c7018e04ec06b80411bc250ac01880a7073a019ca0c8ec9272e20bc0b681ab0812034c01085fb0c0a0284998859681f7035c01880c70276029c15f82b30c1206bc01180d3073a1374a27816c81af031c09d82bf0cf6035c07d82b5056608843048177035e051401140fb818e04ec05382bf0caa0b1c04d8221055205dc09a819701f64f5404c40fb80620e749cb816d0c56050474383b281370b1c018813b057e47a430485fd0c0e092c0d78023073a506404d8b39272e08e42cb816c818f029c0388003018e22dc01840d380820afca1581af00465064764933b081200bc2a194530c69029e053816680bb020402e813b16d201046f0829f015e06b404c40a78252063c33d407180e2013403b409b857e47a415a81a51ebd01c6038801500620afc32a813b01364a0c26e867b0346069c28f8f8d02ee01d4057820d027247a415a80a10c1217f48448239035e0e74080816d289e0252038c2bf0caa00ec053813b013650ac941952500e210240d78609033a055c15990ef01420bd403d81ea80e3026c01d813b00823784a9282bf015e01c441783b900ba1824303825304a20ad47c6821d035e20fc70240a78076029a05ac1cb2299029e02680c6813704ec15f80990042008c0338605064216e405090ef1132158a04cc13b0065021e093865501020b142dd813b02f22da428f80b70046413499a4077899a132c0774073833a06ba037d13f003a452a035c0cb106d015e00e901a8087015c02180912a22010c0898e4b018654ac96f884700d6262c02380d319aa017c42a927b00dd01ae01f81850196066406d8a6680bf017c0bf4057810a044c021c09101b2010c01d8679037e0b0c83c852f016641ec096830507b6021c8af801900ae0a34323935521b1010e06c81bf058605d433c80430132026c9b2830500e60a340354073858606fc33c8305052a00ec06c81bf058605d433c907900864d941828091025a01dc039809b033e1f4c2f9826f04ce443c05880b50b16029a05ac8710b79010e06c876b0086015e01d80fa80870b0c0df8679060a021402b81bf0fa61f6401d90790cf20a34323863f012204b402190d91c1a043c11c80b50c0a05949ed404383d2010c2db808680af06fc16181750012015c92d8fd683974554259909e839307048ab41478946051c32540c78992133406341c386ce0d4200ec36d003907061b8801c83770ddc00e41b9891200720dac37b003906ce1a7801c836312a49104033898600ca0d7c4c5006506b61d5803283570ebc01941a789ee00ca0d1c4f9006504ee09d8032833b111c0194157889200ca0a1c653006501c615d807082730afc09c4135857a3f0a097c24f02ad032e2a387c6816b180c09a4051806e00c4028812f000602d426b88b7019504be09780cb09ae02d2097c04d006d048601b807d09960b0c0a18032818352d47b187e6806f04bc329812100fa067426c8037018603020cec0a30186022a0cdcb7f19ae3114a558cde83330ca400e4181a17e191c86540e381c60072086c10d003904e612986f2814f04e401940318062029a001c0030339015e001805681f7000c07d416d80060b620b3c003182904be0018a828243000c539411380062872088c00319f503be0018d4081d7000c58d40cb80062e82064c0031955031e0018d5a8183000c50040b580062ec2053c00319c9028e0018b2a813f)))) (q (q (ReplayFast.packedGroup 6 0x4040488011027244a400e912b225e38ec09481688027004429185170202024428394e300263fcc0819063225a405c89590bb0176118c03f86b68003040400881390002006415390db004301540814019802204e409681470099000600a8011027204b40318001028e00bc8814001802204e400a8063012204a40b483610b020002009c011027204b4608802101124392008c061002201f409e8019018e07a41c281950142004c0de807321a2010c2e98e0d08b606b2030c07d0022018428e819b29ae381c00c806680c30064050806100e606cc0d540618032069400880a11fda451c8a2812d018217ec0cd801308ba139c0d790668023028400a801100fa04f40638061008501ce00c81a480c304b426e85288087006405a801900262b040d5401980320002008c41500210066039819b03ae00640918199018201b48f5401980e6066c03081fd1c1a4dac0179465299e006402190df037a004c05390db0b8e059a053d13102f241ba039c19b03ae057409181990182197c33080728027004c050c12302c20302009c0a1002604f403e40138002043411c819b03fa02440ec936b24d200c405382b123d605740df80c7002505e622f81788027533c9b5810d047208ec87190e721b6413c009817901ae11643d041bf8b4615048b990e3036a4cf400a410d8002066c0ff4011802204320ded0ff26d6438a0d7cf73004500be0fe81ff005e410a008c1af038200440da9144835f06d40dd9138835b452c335912a8337065403e4161825a01f2072c16100f90126a018c1101120122004c00901c905be004819a800705bc00141ab80122be20a9c00902a505c60b8800281e703cc001408f8006002404741a7801207820d2c00915e1068e00486a081cf002407341898312000a0cfc009165106663278002832f366400141959f0a000a0c7c5090005061669c8002830300249d3417980122f9a0bbc00920d505d60048a5882db00246f1416b90d6000a0b3c00917d505960048ea50005040e004810282c3534c001415fa742000a0abc0092809055600483d0828b480c0014141a82a000a09fd3fb000504f632880028273126c00141358c92000a099c643000504b633a8002825318ec00141278c52000a091c627000504860048cd8823f0024526411b801230ea08cc0090fe904560048a408227002465441118012329a087c0091495042e00489ec820b0024173410180120b8a07fc009038d03ee004897281e300244be40ef80122402075c0091309038e0048b7e81b700245be40d780122e0a06ac00912fd034e0048cd681a3166400140cd8b3a000a064c00916b5031e2cf8002818b191c00140c38c96000a060c64d000502de0048ab4816b002457b40a780122fc2051c00919b902860048ce281371914001408b80122d9a042c0091885020e0048ad880f70024622404f80120a3a023d457099604ea01ac00902d5005600a804700f900868508085203d005678a804f0106274c010807b0f0a0054850901f006a0216001863b0aa203c203dc07b2182020c4e98021010a14640af80b5006502160278083093e0082041c07b2182065492d92fd020e1b4480e80d1023e454c00186291e2a093c058807b2182013c24f8d990a32008c05a8785002a15447e0404f809e430403dc11b1cd240740628c1b21c1013e001800900f6065492d92fd020e407408f91530936071c2da80030012407408f91530936013c0428b1901050216001802b0b3a07ec87e407b800641a408c80cd22a5013e00480852182013c2da807a810b046c7348b65203901ee87e937b21c1013e00181230006454c7c2811f203a2d9408c9068808f000c33a8067009e4074023864d1f0a189c870936b21f9019e004891a809f000c07694030cea3c548b980fd25e644dc035849b116214a4737817c808f000c24d80091e2a246c87e8067015a455c870804f008d019e78a90fd22ae43840278c5101d216041b1404f8006002405f867501fa41aa023d31f18a20052021c02f102e083c158403b800611ac07186470302007485e403180122bfa014ce290f0a478c18e80290139002e045800980fa000c0058047007603b4042804f00620d0402180090c8e40b4029c05500d5011e0018085009e00c41a080430016002432381e900a601ac87440318006013c042803100ce266402389210006010c004800b0c8e0244160803b0b7203b406a903280cf026c001404f8006021404880c300aa2484018c07b09ae1364027800300fa0214004800b0c8e019c0f4900701da500c80f84830061026e042805480cf000c03e800b01220a34033879d007629b4511927b1e55014e00180090016191c146900701da2d940df8114809f01f426c84d7012254ac02785b7000601f40428055123d013e00180090016191c0488085051a04cc9fd9249025a54bc02a804f02fd002e03d80030142028c03e8003001604f407680530012021404d80a5203606cc26c890e8147000c005813d01da014c00480a3135a01f4042809b0366406c052c01104f640640dd901c8147000c050c16100a9002e001805300ce0294053800b1afa02dc16080a110aa319c97786d52346028a05bc0a5163d029e052813d00ce269406d8a76814b000c0b0813d09b2015448440a3800619dca5893ac8143000c029867701fe002a029c0530006) (ReplayFast.packedGroup 6 0x3da00ac003018e0152007c4d70225000e00d80150006002c03e809102d6003a00dc01500cd000e03e80030036005405f80f100ce04b416285bb031228c40af4003802a000c005401b8016136407780158022049c03e815f00a9001e12f8010800303140004005800200540038005019a0344062834102fa160400d801d036a442a00ec0010036001406280cd000e034400a834102fa1604886401b800a0334068801500a5001e00280d1019a00541a08053076a0ffc08e8805000e002c000804f019a031400d801d037202fc66a817f0996026200ec00100aa03ac886826b22c5006e06680d100aa03c200ac005000e00540098066802b000400281330013024407e4007800a004c007800a800b002404f807d002a0024091815f0a32001c3c2801b00e21ad40028193003a002c0b8801f0002048c0af878502ca0274302819d28f251dc135815f00a630a200fc09103624dc408b90d8803b0024091815f0a32001c3c28015003601c4002809102ca092c0928175004204ea00dc0010012048c0af80150136006c02481e900160094803401b8012048c0af80070f0a146400a8091000a064c07383e100363af40b185bd027d006e0af8165049604940ba85bd01e5001e00081230012057c00a809b000e007c00d80490122059402d814b003a002c012c0b70047037c03340218996002a00fc0010246057c004809b000e012400a809102ca016c0a5801d01f201141a0815b2a2200e42c88226803b400c0e09030803754b41a080fd0102012c32d401580fa005400480010136048c0af8033003302448b9401780b202fa00ac53d0012048c07f81a302ea05940af8519005206a2004c1230011004e06680548023013c000400f89b203ba004c1610269001e000817d018a00da001c4d701f50006009801901b2000403e8197002204e404880070b46005c001801b001202ac007857b003e439c00e84230bbe005200dc8d30001000e008813924b64bfc08381a100660364000801102724cb452d805f00aa004496f813900050026003801901b201f40088139003602a404b8021004600240ab816d14b63fcc96f805f000702fc00180cb19a9002600b800700320364000807d002204e414080091c9201b4074923708663fcc4a080028013000403e8197002204e400385a3050215ec00b90e7209e007486d88cb0011008e06c80671fe606dca8840218002049c7bf401b802e004403e81390002065c00385a300320364096801b2872007c00e8039016a04aca88401d802204e41a0808c8037005c008807d027200040cb80070b46024400c80d9024e067c058801b03ee15ec13b801d003f004409c8001032e168c0fb926f1c9201b40749237042a3fcc0358020803b439c86d904f003a3e8408c401d8032036403e80af00121fb403a8ff300cd002600c80bb031a000412f8e4b0b9601e400580dd0011006e0008141050208f40824017802201f409c8001032e001c2d180910b0215cc2bc800f030e0512007c001024e009400780ab034e009a003c0010122004c03e8011027204b4093818f000e005c1b181370156092c00f801c802f01f4096818f0002024400c8197002e156400d91731d02174c873401b800201f40cb80170ab204b40c780190ba6439c92a806701be2d2c018401780fa04b40c7809100320364008813901d248dc00b8ff3003605ac033401b802201f400c80d9027203a491b80171fe605dc05f401780fa004409c80e9246e145c009801901b2496c0838095015253942ed8173005d001e096818f0002065c00881390c0a3c440a7853f0aa2496c98280070045004e00c80d9000201f40cb8011027204b400b802d0122006c0c783610056053c0098551006a496c00a8e810a2e48dc0b98095079e41d2015c02b0002049c07a8131025d00d6016801100fa04e4096801b031e0d8400081970aa2174c037401ba6e24344000801102723f049b881970b461604046401980fa00d400c81c5000201f400880350272065c2d1801b002201f401a80190272407c0464019802204e40008019032d00d601a800100fa065c0088139025a063c048917301da029402b85591ffd00d603e8011027200ce02a8066805f3a040374027803e0a02012c0bd00010086000825f20ca40647df82d32179007600080ad034e0612003d25b020e001c0558150800b009c01940018002528c3418109015200ac0678091000a00740c18200803b00f400040138b461544031400582c2000434181090186048c054802b0402440a000c07d002204b409c800101da004c0c78147000a00667ff89cf054e015c80c8e3b03760052002c0010009004e008800101da04e40029023014a0044000800501da04e47ef901b00a2005428b8013204100160bb80090292002a000c011027204b40008019003a051c0029102803b03cc0088139025a15541a08039025602d200cc011027204b400c80e9003a004409c80e9081e004400a81390376417a00ed1e306c6023c0c5814680371604868401980020afc0798011029a04e428b8523003600640208181003a055470c8e550eb61eda00ec1810022148c15f80f3027205ec0599386803738ec200801b280601a40bd4019802204e401d80550032451c012803509d603aa00cc01d22760fe4012401388c600d2000c011029a04e400080130042)) (q (ReplayFast.packedGroup 4 0x153c3a386df000a033403d812b27ca047a002c001002200342a787470dbe006c002800f04ba03644728176801f058400880010a9e1d1c36f8cd5001a002c12e80e1010604ac085400d8022002c007803f0002004c04380050032046c26c81150a9e1d1c36f800d04b9004e00d800f8006002c00480cd001d0046078800901a6004c001400982c2002c00b80090022005400080f101be028c30d801d01fa135c088401d801619540a18085024210fc9778539119e1b5200cc4d70015005e0b080110032005600a800900161364087401580161364003805501dd0046008801500cd004605a80098016000400e80df00124f4c0b0946102fe04ac0ac400980120004011801c8013058400f80090002007406f8011002e1b6c07d87450a91004600f85c70022092c46482c7008d007e000801d01c2037c077401da43a000200dc5a30005001e06380028003007406b800701c600140018001019a1c8c00580db007e262c20a80e4800f036c00185670a8e168c06b80070b8e022ca2a923d02a6006c391401d8006031c05c401b8b8e186ca2a93ad158214d4005809307de019438494510e9615ac4668749259a1cfc14e830d00ee070a003c0d701c6171c30d80b705360af400380c9049602fc00a80db0a6a2b04a2a93ad03220b3c391830300ba) (q (ReplayFast.packedGroup 1 0x60b08003002200340058009000200fc0668005025605ba002c0030022002c000803f019a002426c811e80030584000801100060034005800919aa) (ReplayFast.packedGroup 0 0x4003800100060344004805501a9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34686 : (runProg 6 (evenMask 217) (s34686,get4 s34686 0) p34686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h24 h28 h30 h46 h52 h56 h64 h68 h76 h84 h90 h106 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u24 (R u7 (R u4 Z340 4) 7) 24)
  have u19 := (R u24 (R u20 (R u4 Z976 4) 20) 24)
  have u18 := (R u24 (R u20 (R u4 Z982 4) 20) 24)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s34686 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4235 u22 22),(R Z7088 u18 18),(R u1 Z4 1)⟩,⟨Z969,(R Z4935 u22 22),Z969,Z969⟩,⟨(R u71 Z2010 71),(R Z5454 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2959 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z293,(R Z4515 u106 106),Z7289,Z293⟩,⟨Z1388,(R (R Z5017 u106 106) u117 117),Z1388,Z1388⟩,⟨Z2253,(R Z5565 u127 127),Z2253,Z2253⟩,⟨Z3320,Z6260,Z3320,Z3320⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4738 u32 32) u76 76),(R (R Z7594 u19 19) u28 28),(R Z519 u3 3)⟩,⟨(R Z1656 u88 88),(R Z5247 u22 22),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2451 u127 127),(R (R Z5668 u106 106) u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3642,Z6476,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4834 u32 32) u76 76) u117 117),(R Z7817 u52 52),(R u7 Z710 7)⟩,⟨Z1847,(R (R (R Z5348 u32 32) u90 90) u117 117),Z1847,Z1847⟩,⟨Z2649,(R Z5762 u106 106),Z2649,Z2649⟩,⟨Z3866,(R Z6888 u19 19),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4300 u90 90) u117 117),(R Z7134 u28 28),(R u65 Z26 65)⟩,⟨Z1112,Z4954,Z1112,Z1112⟩,⟨Z2057,Z5482,Z2057,Z2057⟩,⟨(R u57 Z3032 57),Z6112,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4582 u106 106),(R Z7358 u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5040,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z5599 u32 32) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3384,Z6324,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4774 u22 22) u76 76) u106 106),(R (R Z7630 u19 19) u52 52),(R u4 Z564 4)⟩,⟨(R u65 Z1703 65),(R (R Z5269 u22 22) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2497,Z5691,Z2497,Z2497⟩,⟨Z3718,(R Z6568 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u71 Z748 71),(R Z4857 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1888,(R Z5371 u90 90),Z1888,Z1888⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5782 u106 106) u127 127),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z3990 u76 76),(R Z6922 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4383 u106 106),Z7181,(R u65 Z66 65)⟩,⟨Z1235,(R Z4980 u32 32),Z1235,Z1235⟩,⟨(R u57 Z2091 57),(R Z5513 u32 32),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3114,Z6160,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z396 1),(R Z4635 u117 117),(R Z7448 u28 28),(R u1 Z396 1)⟩,⟨(R u126 Z1541 126),(R (R (R Z5204 u22 22) u90 90) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2344 u110 110),(R (R Z5619 u32 32) u107 107),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3445,(R Z6386 u18 18),Z3445,Z3445⟩⟩,⟨⟨Z644,(R (R Z4792 u76 76) u90 90),(R Z7748 u28 28),Z644⟩,⟨(R Z1759 u106 106),(R Z5290 u22 22),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2542 121),(R Z5715 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3776,Z6632,Z3776,Z3776⟩⟩,⟨⟨Z804,(R (R (R Z4875 u76 76) u107 107) u127 127),Z804,Z804⟩,⟨Z1928,(R Z5390 u90 90),Z1928,Z1928⟩,⟨(R u56 Z2826 56),(R Z5809 u107 107),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z4030 u76 76),(R Z6994 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4450 u32 32),(R (R Z7225 u19 19) u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1363 u19 19) u28 28),(R Z4998 u117 117),(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,⟨Z2200,Z5535,Z2200,Z2200⟩,⟨(R u126 Z3203 126),Z6206,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z459,(R Z4691 u127 127),(R (R Z7526 u18 18) u28 28),Z459⟩,⟨Z1591,(R (R Z5226 u22 22) u107 107),Z1591,Z1591⟩,⟨Z2404,(R Z5645 u32 32),Z2404,Z2404⟩,⟨Z3572,(R Z6428 u19 19),Z3572,Z3572⟩⟩,⟨⟨Z680,(R (R Z4816 u76 76) u106 106),(R (R Z7768 u28 28) u52 52),Z680⟩,⟨(R Z1815 u107 107),(R (R Z5318 u90 90) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2610,Z5741,Z2610,Z2610⟩,⟨Z3827,(R Z6682 u52 52),Z3827,Z3827⟩⟩,⟨⟨Z859,(R (R Z4897 u76 76) u127 127),Z859,Z859⟩,⟨(R Z1972 u110 110),(R Z5430 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z5838,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4084 u106 106),Z7044,(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4248 u22 22),(R (R Z7097 u19 19) u28 28),(R u1 Z14 1)⟩,⟨(R (R Z1047 u22 22) u23 23),(R (R Z4939 u32 32) u90 90),(R (R Z1047 u22 22) u23 23),(R (R Z1047 u22 22) u23 23)⟩,⟨(R u71 Z2018 71),(R Z5463 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z6044,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z297,Z4531,(R Z7297 u28 28),Z297⟩,⟨Z1392,(R Z5023 u107 107),Z1392,Z1392⟩,⟨Z2257,(R Z5576 u127 127),Z2257,Z2257⟩,⟨Z3341,Z6276,Z3341,Z3341⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4742 u76 76) u107 107),(R Z7605 u19 19),(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1663 1),(R Z5251 u22 22),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2456 46),(R Z5673 u107 107),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3651,(R Z6536 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4839 u76 76) u106 106),(R Z7828 u52 52),(R u7 Z719 7)⟩,⟨Z1855,(R (R Z5354 u90 90) u107 107),Z1855,Z1855⟩,⟨Z2658,(R (R Z5767 u106 106) u127 127),Z2658,Z2658⟩,⟨Z3881,Z6893,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4311 u90 90) u127 127),(R Z7143 u52 52),(R u65 Z30 65)⟩,⟨(R Z1124 u88 88),Z4958,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2069,Z5492,Z2069,Z2069⟩,⟨(R u121 Z3048 121),Z6124,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4587 u106 106) u127 127),Z7394,(R u71 Z330 71)⟩,⟨Z1484,(R Z5046 u127 127),Z1484,Z1484⟩,⟨Z2295,(R Z5603 u32 32),Z2295,Z2295⟩,⟨Z3390,(R Z6344 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z618,(R (R Z4778 u22 22) u76 76),(R Z7733 u28 28),Z618⟩,⟨Z1724,(R (R (R Z5273 u22 22) u106 106) u117 117),Z1724,Z1724⟩,⟨(R Z2501 u110 110),(R Z5697 u127 127),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3727,Z6584,Z3727,Z3727⟩⟩,⟨⟨Z758,(R (R Z4861 u76 76) u106 106),Z758,Z758⟩,⟨Z1897,(R (R Z5375 u90 90) u106 106),Z1897,Z1897⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5790 u107 107),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R (R Z3998 u32 32) u76 76),Z6939,(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4407 u117 117),Z7198,(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),(R Z4984 u32 32),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R Z5519 u32 32),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3118,Z6168,Z3118,Z3118⟩⟩,⟨⟨(R u65 Z421 65),Z4652,(R Z7466 u52 52),(R u65 Z421 65)⟩,⟨Z1566,(R Z5211 u22 22),Z1566,Z1566⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R (R Z5624 u32 32) u107 107) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3471,(R Z6400 u18 18),Z3471,Z3471⟩⟩,⟨⟨Z650,(R (R Z4797 u76 76) u90 90),(R (R Z7752 u28 28) u52 52),Z650⟩,⟨(R Z1763 u106 106),(R Z5296 u22 22),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5725,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3784,Z6640,Z3784,Z3784⟩⟩,⟨⟨(R Z809 u76 76),(R Z4881 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1937,(R Z5397 u90 90),Z1937,Z1937⟩,⟨(R u56 Z2831 56),Z5817,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R Z4055 u22 22),(R Z7000 u28 28),(R Z4055 u22 22),(R Z4055 u22 22)⟩⟩⟩,⟨⟨⟨Z247,(R Z4463 u32 32),(R Z7252 u28 28),Z247⟩,⟨Z1369,Z5004,Z1369,Z1369⟩,⟨Z2213,(R Z5543 u106 106),Z2213,Z2213⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6216,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4707 u127 127),(R (R Z7544 u18 18) u52 52),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1604 u127 127),(R Z5233 u22 22),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2415,(R (R Z5652 u32 32) u127 127),Z2415,Z2415⟩,⟨Z3591,(R Z6436 u19 19),Z3591,Z3591⟩⟩,⟨⟨Z686,(R Z4821 u76 76),Z7779,Z686⟩,⟨Z1819,(R Z5328 u90 90),Z1819,Z1819⟩,⟨Z2625,(R Z5746 u127 127),Z2625,Z2625⟩,⟨Z3833,Z6690,Z3833,Z3833⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4922 u22 22),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1977,(R Z5435 u32 32),Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z5845,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4115,(R Z7054 u18 18),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4263 u32 32) u90 90),(R Z7104 u19 19),(R (R u1 Z18 1) u3 3)⟩,⟨Z1060,(R (R Z4943 u90 90) u107 107),Z1060,Z1060⟩,⟨(R u71 Z2023 71),(R (R Z5469 u106 106) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z6068,Z3018,Z3018⟩⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23),(R Z4551 u127 127),Z7336,(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5029,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2261,(R (R Z5589 u32 32) u107 107),Z2261,Z2261⟩,⟨Z3355,Z6292,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4747 u76 76) u117 117),(R Z7613 u19 19),(R u4 Z548 4)⟩,⟨(R u1 Z1678 1),(R (R Z5257 u22 22) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u46 Z2469 46),(R Z5678 u107 107),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3670,(R Z6548 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z725 7),(R Z4844 u76 76),Z7839,(R u7 Z725 7)⟩,⟨Z1865,(R (R Z5359 u90 90) u117 117),Z1865,Z1865⟩,⟨Z2662,(R Z5772 u106 106),Z2662,Z2662⟩,⟨Z3885,Z6897,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4332 u106 106),(R Z7156 u52 52),(R u65 Z34 65)⟩,⟨(R Z1128 u88 88),Z4968,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2078,Z5501,Z2078,Z2078⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6136,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4603 u107 107),(R (R Z7413 u19 19) u28 28),(R u71 Z362 71)⟩,⟨Z1495,(R (R Z5193 u22 22) u90 90),Z1495,Z1495⟩,⟨Z2306,(R (R Z5609 u32 32) u106 106),Z2306,Z2306⟩,⟨Z3422,(R Z6356 u18 18),Z3422,Z3422⟩⟩,⟨⟨Z626,(R (R (R Z4783 u22 22) u76 76) u127 127),(R Z7740 u28 28),Z626⟩,⟨Z1735,(R (R Z5278 u22 22) u107 107),Z1735,Z1735⟩,⟨(R Z2506 u110 110),(R Z5703 u117 117),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3752,Z6602,Z3752,Z3752⟩⟩,⟨⟨(R (R Z782 u8 8) u32 32),(R (R Z4866 u76 76) u106 106),(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨Z1919,(R (R Z5380 u90 90) u106 106),Z1919,Z1919⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5797 u107 107),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4006 u76 76),(R Z6968 u19 19),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4424 u32 32),(R Z7211 u18 18),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1279 121),(R Z4989 u32 32),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2149 46),(R Z5523 u107 107),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3123,(R Z6180 u18 18),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z428 65),(R Z4659 u117 117),(R (R (R Z7491 u18 18) u19 19) u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1577 u23 23) u32 32),(R Z5215 u22 22),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5628 u32 32) u117 117),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3519,(R (R Z6412 u19 19) u28 28),Z3519,Z3519⟩⟩,⟨⟨Z654,(R Z4801 u76 76),(R Z7758 u28 28),Z654⟩,⟨(R Z1787 u3 3),(R (R Z5303 u22 22) u117 117),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2589,Z5730,Z2589,Z2589⟩,⟨Z3801,(R Z6648 u52 52),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4885 u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1956,(R Z5406 u90 90),Z1956,Z1956⟩,⟨(R Z2851 u23 23),(R Z5824 u117 117),(R Z2851 u23 23),(R Z2851 u23 23)⟩,⟨Z4062,Z7021,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u22 22),(R Z4474 u106 106),Z7258,(R (R Z271 u8 8) u22 22)⟩,⟨Z1375,(R Z5008 u117 117),Z1375,Z1375⟩,⟨Z2245,(R Z5549 u106 106),Z2245,Z2245⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6226 u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4718 u117 117) u127 127),(R (R Z7566 u18 18) u52 52),(R (R Z491 u90 90) u106 106)⟩,⟨Z1638,(R (R (R Z5238 u22 22) u32 32) u107 107),Z1638,Z1638⟩,⟨Z2423,(R Z5659 u117 117),Z2423,Z2423⟩,⟨Z3609,(R (R Z6444 u19 19) u52 52),Z3609,Z3609⟩⟩,⟨⟨Z695,(R (R Z4826 u32 32) u76 76),(R Z7801 u52 52),Z695⟩,⟨(R u4 Z1825 4),(R (R Z5339 u90 90) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2638 u19 19) u52 52),(R (R Z5753 u106 106) u107 107),(R (R Z2638 u19 19) u52 52),(R (R Z2638 u19 19) u52 52)⟩,⟨Z3841,(R Z6704 u52 52),Z3841,Z3841⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4926 u22 22),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R (R Z5442 u32 32) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z5853 u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4195 u22 22),(R Z7068 u18 18),(R Z4195 u22 22),(R Z4195 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4275 u90 90) u106 106),(R Z7129 u28 28),(R u65 Z22 65)⟩,⟨(R Z1074 u117 117),(R Z4947 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u56 Z2042 56),(R Z5476 u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3022 57),Z6100,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4562 u106 106),Z7342,(R u71 Z321 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5035 u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2268,(R (R Z5594 u32 32) u117 117),Z2268,Z2268⟩,⟨Z3375,Z6304,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4770 u22 22) u76 76),(R (R Z7625 u19 19) u52 52),(R u4 Z555 4)⟩,⟨(R u65 Z1695 65),(R (R Z5264 u22 22) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,(R Z5683 u117 117),Z2487,Z2487⟩,⟨Z3696,(R Z6560 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4849 u76 76) u106 106),Z7847,(R u71 Z740 71)⟩,⟨(R Z1869 u68 68),(R (R Z5364 u90 90) u107 107),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2694,(R Z5777 u106 106),Z2694,Z2694⟩,⟨(R (R Z3982 u22 22) u76 76),(R Z6904 u19 19),(R (R Z3982 u22 22) u76 76),(R (R Z3982 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4363,Z7169,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u71 Z1172 71),Z4973,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u120 120),(R Z5509 u32 32),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3102,Z6150,Z3102,Z3102⟩⟩,⟨⟨Z387,(R (R Z4619 u107 107) u127 127),Z7428,Z387⟩,⟨Z1499,(R (R Z5197 u22 22) u90 90),Z1499,Z1499⟩,⟨Z2334,(R (R (R Z5613 u32 32) u106 106) u117 117),Z2334,Z2334⟩,⟨Z3428,(R Z6370 u18 18),Z3428,Z3428⟩⟩,⟨⟨Z632,(R (R Z4788 u76 76) u90 90),(R Z7744 u28 28),Z632⟩,⟨Z1750,(R (R Z5283 u22 22) u107 107),Z1750,Z1750⟩,⟨(R u57 Z2518 57),(R Z5710 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3757,Z6616,Z3757,Z3757⟩⟩,⟨⟨Z794,(R (R Z4870 u76 76) u107 107),Z794,Z794⟩,⟨(R Z1923 u117 117),(R (R Z5384 u90 90) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2816 126),(R (R Z5803 u107 107) u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4014 u76 76) u107 107),Z6976,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4434 u32 32) u107 107),(R Z7220 u19 19),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4993 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2193,(R Z5528 u117 117),Z2193,Z2193⟩,⟨(R u126 Z3197 126),(R Z6196 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z440,(R Z4679 u117 117),(R (R (R Z7499 u18 18) u19 19) u52 52),Z440⟩,⟨Z1582,(R (R Z5222 u22 22) u32 32),Z1582,Z1582⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5639 u32 32) u117 117),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3566,(R Z6420 u19 19),Z3566,Z3566⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4809 u76 76) u117 117),(R Z7762 u28 28),(R u46 Z665 46)⟩,⟨Z1794,(R (R Z5312 u22 22) u127 127),Z1794,Z1794⟩,⟨Z2602,(R Z5734 u117 117),Z2602,Z2602⟩,⟨Z3809,Z6660,Z3809,Z3809⟩⟩,⟨⟨(R u65 Z851 65),(R Z4892 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1963,Z1963⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z5831 u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4074,(R Z7039 u18 18),Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z289,(R Z4480 u107 107),Z7275,Z289⟩,⟨Z1379,(R Z5013 u106 106),Z1379,Z1379⟩,⟨Z2249,(R (R Z5558 u107 107) u127 127),Z2249,Z2249⟩,⟨(R u126 Z3306 126),(R Z6240 u18 18),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z503,(R (R Z4734 u22 22) u76 76),(R (R Z7590 u19 19) u28 28),Z503⟩,⟨Z1651,(R (R Z5242 u22 22) u32 32),Z1651,Z1651⟩,⟨Z2431,(R Z5664 u106 106),Z2431,Z2431⟩,⟨Z3620,Z6460,Z3620,Z3620⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4830 u32 32) u76 76),Z7812,(R Z703 u110 110)⟩,⟨(R u4 Z1833 4),(R (R (R Z5343 u32 32) u90 90) u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2645,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2645,Z2645⟩,⟨Z3860,Z6884,Z3860,Z3860⟩⟩,⟨⟨(R Z964 u84 84),(R Z4930 u22 22),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1995 7),Z5446,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4214 u22 22) u106 106),(R Z7080 u52 52),(R (R Z4214 u22 22) u106 106),(R (R Z4214 u22 22) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4239 u22 22) u117 117),(R Z7090 u18 18),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z4936 u22 22) u127 127),Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z5457,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),Z6030,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,(R Z4519 u107 107),(R Z7290 u52 52),Z294⟩,⟨Z1389,(R Z5019 u106 106),Z1389,Z1389⟩,⟨Z2254,Z5566,Z2254,Z2254⟩,⟨Z3322,Z6264,Z3322,Z3322⟩⟩,⟨⟨Z531,(R Z4739 u76 76),(R (R (R Z7595 u19 19) u28 28) u52 52),Z531⟩,⟨(R Z1657 u88 88),(R (R Z5248 u22 22) u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5670 u106 106),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3644,Z6484,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4836 u32 32) u76 76),Z7823,(R u7 Z713 7)⟩,⟨Z1849,(R (R (R Z5351 u32 32) u90 90) u127 127),Z1849,Z1849⟩,⟨Z2651,(R Z5763 u106 106),Z2651,Z2651⟩,⟨Z3868,Z6889,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4306 u90 90),(R (R Z7135 u28 28) u52 52),(R u65 Z27 65)⟩,⟨Z1119,Z4955,Z1119,Z1119⟩,⟨Z2058,(R Z5484 u117 117),Z2058,Z2058⟩,⟨(R u57 Z3033 57),(R Z6116 u18 18),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4583 u106 106),(R (R Z7360 u28 28) u52 52),(R u71 Z327 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5041 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5600 u32 32),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3385,Z6328,Z3385,Z3385⟩⟩,⟨⟨Z599,(R (R (R Z4775 u22 22) u76 76) u107 107),(R (R Z7632 u19 19) u52 52),Z599⟩,⟨(R u65 Z1704 65),(R (R Z5270 u22 22) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2498,(R Z5692 u127 127),Z2498,Z2498⟩,⟨Z3719,Z6576,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4858 u76 76) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1893,(R (R Z5372 u90 90) u127 127),Z1893,Z1893⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z5784 u106 106) u117 117),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨(R Z3994 u76 76),Z6925,(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4384 u106 106),(R Z7188 u18 18),(R u65 Z67 65)⟩,⟨(R u57 Z1239 57),(R (R Z4981 u32 32) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),(R Z5515 u32 32),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3115,(R Z6162 u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z398 1),Z4643,(R Z7449 u28 28),(R u1 Z398 1)⟩,⟨(R u126 Z1542 126),(R (R Z5206 u22 22) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2345 u110 110),(R (R Z5620 u32 32) u107 107),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3449,(R Z6392 u18 18),Z3449,Z3449⟩⟩,⟨⟨Z646,(R (R Z4793 u76 76) u90 90),(R Z7749 u28 28),Z646⟩,⟨(R Z1760 u106 106),(R (R Z5291 u22 22) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2547 121),(R (R Z5716 u106 106) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3778,Z6634,Z3778,Z3778⟩⟩,⟨⟨(R Z805 u76 76),(R Z4876 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u46 Z1929 46),(R Z5391 u90 90),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u56 Z2827 56),(R (R Z5810 u107 107) u127 127),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨(R (R Z4034 u76 76) u117 117),(R Z6996 u28 28),(R (R Z4034 u76 76) u117 117),(R (R Z4034 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4451 u32 32),(R Z7248 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1364 u28 28),Z5000,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2207,Z5536,Z2207,Z2207⟩,⟨(R u126 Z3204 126),Z6208,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z461,(R Z4695 u117 117),(R (R Z7527 u18 18) u28 28),Z461⟩,⟨(R Z1601 u127 127),(R Z5227 u22 22),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2407,(R (R Z5646 u32 32) u127 127),Z2407,Z2407⟩,⟨Z3574,(R Z6430 u19 19),Z3574,Z3574⟩⟩,⟨⟨Z681,(R (R Z4817 u76 76) u107 107),Z7772,Z681⟩,⟨(R Z1816 u107 107),(R Z5319 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2611,(R Z5742 u127 127),Z2611,Z2611⟩,⟨Z3828,(R Z6684 u52 52),Z3828,Z3828⟩⟩,⟨⟨Z897,(R (R Z4899 u76 76) u117 117),Z897,Z897⟩,⟨(R Z1974 u110 110),(R Z5431 u32 32),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2939 57),(R Z5839 u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4088 u107 107),Z7049,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4258 u90 90),(R Z7100 u19 19),(R u1 Z15 1)⟩,⟨(R Z1049 u23 23),(R Z4940 u90 90),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u71 Z2019 71),(R Z5465 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),(R Z6050 u19 19),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z298,Z4535,Z7300,Z298⟩,⟨Z1393,(R Z5024 u107 107),Z1393,Z1393⟩,⟨Z2258,Z5579,Z2258,Z2258⟩,⟨Z3351,Z6280,Z3351,Z3351⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4743 u76 76),(R Z7607 u19 19),(R (R Z544 u76 76) u107 107)⟩,⟨(R u1 Z1666 1),(R Z5252 u22 22),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,(R Z5674 u107 107),Z2459,Z2459⟩,⟨Z3661,(R Z6538 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4840 u76 76) u107 107),Z7829,(R u7 Z720 7)⟩,⟨Z1856,(R Z5355 u90 90),Z1856,Z1856⟩,⟨Z2659,(R Z5768 u106 106),Z2659,Z2659⟩,⟨Z3882,Z6894,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4318 u32 32),Z7147,(R u65 Z31 65)⟩,⟨(R Z1125 u88 88),Z4959,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2071,(R Z5493 u127 127),Z2071,Z2071⟩,⟨(R u121 Z3059 121),(R Z6130 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4590 u107 107),(R (R Z7398 u18 18) u19 19),(R u71 Z331 71)⟩,⟨Z1485,Z5049,Z1485,Z1485⟩,⟨(R u46 Z2297 46),(R Z5606 u32 32),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3412,Z6348,Z3412,Z3412⟩⟩,⟨⟨Z620,(R (R Z4779 u22 22) u76 76),(R Z7734 u28 28),Z620⟩,⟨Z1726,(R (R Z5275 u22 22) u106 106),Z1726,Z1726⟩,⟨(R Z2502 u110 110),(R Z5698 u117 117),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3729,Z6592,Z3729,Z3729⟩⟩,⟨⟨(R (R Z779 u8 8) u32 32),(R (R Z4862 u76 76) u106 106),(R (R Z779 u8 8) u32 32),(R (R Z779 u8 8) u32 32)⟩,⟨Z1899,(R (R Z5376 u90 90) u106 106),Z1899,Z1899⟩,⟨Z2735,(R Z5791 u107 107),Z2735,Z2735⟩,⟨(R (R Z3999 u32 32) u76 76),(R Z6953 u18 18),(R (R Z3999 u32 32) u76 76),(R (R Z3999 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4415,(R Z7200 u52 52),(R u65 Z71 65)⟩,⟨(R u121 Z1274 121),(R Z4985 u32 32),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5520 u32 32) u127 127),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3119,Z6172,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z422 65),Z4654,Z7470,(R u65 Z422 65)⟩,⟨Z1569,(R (R Z5212 u22 22) u106 106),Z1569,Z1569⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5625 u32 32),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3472,(R Z6402 u19 19),Z3472,Z3472⟩⟩,⟨⟨Z651,(R (R (R Z4798 u76 76) u90 90) u127 127),(R Z7753 u28 28),Z651⟩,⟨(R Z1764 u106 106),(R (R Z5297 u22 22) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),Z5726,(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3786,Z6642,Z3786,Z3786⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4882 u76 76) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u46 Z1942 46),(R (R Z5399 u90 90) u117 117),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u56 Z2833 56),(R Z5819 u117 117),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨(R Z4058 u90 90),Z7002,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R (R Z4466 u32 32) u127 127),(R Z7253 u28 28),(R (R Z268 u8 8) u22 22)⟩,⟨Z1372,Z5005,Z1372,Z1372⟩,⟨Z2242,(R Z5544 u106 106),Z2242,Z2242⟩,⟨Z3231,Z6218,Z3231,Z3231⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4714 u117 117),(R (R Z7550 u18 18) u52 52),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1605 u127 127),(R (R Z5235 u22 22) u32 32),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2418,(R Z5653 u106 106),Z2418,Z2418⟩,⟨Z3593,(R Z6438 u19 19),Z3593,Z3593⟩⟩,⟨⟨Z689,(R (R Z4822 u76 76) u117 117),Z7791,Z689⟩,⟨Z1820,(R (R Z5330 u90 90) u106 106),Z1820,Z1820⟩,⟨(R Z2634 u52 52),(R Z5748 u117 117),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3835,(R Z6694 u52 52),Z3835,Z3835⟩⟩,⟨⟨(R Z913 u84 84),(R Z4923 u22 22),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5438 u32 32),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5846 u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4119 u127 127),(R Z7058 u28 28),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4266 u90 90),(R (R Z7105 u19 19) u52 52),(R u65 Z19 65)⟩,⟨Z1070,(R Z4944 u90 90),Z1070,Z1070⟩,⟨Z2024,(R Z5471 u106 106),Z2024,Z2024⟩,⟨(R u57 Z3019 57),Z6076,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4554 u106 106) u107 107),Z7337,(R u71 Z318 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5030,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2262,(R Z5590 u32 32),Z2262,Z2262⟩,⟨Z3359,(R Z6296 u18 18),Z3359,Z3359⟩⟩,⟨⟨Z550,(R Z4749 u76 76),(R Z7614 u19 19),Z550⟩,⟨(R u65 Z1689 65),(R (R Z5258 u22 22) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R (R Z5679 u107 107) u127 127),Z2472,Z2472⟩,⟨Z3689,(R Z6550 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4845 u76 76) u117 117),(R Z7844 u52 52),(R u71 Z733 71)⟩,⟨(R Z1866 u68 68),(R Z5361 u90 90),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2663,(R (R Z5773 u106 106) u127 127),Z2663,Z2663⟩,⟨Z3886,Z6898,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z35,Z4342,(R Z7165 u52 52),Z35⟩,⟨(R u71 Z1167 71),(R Z4969 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u120 120),(R Z5504 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6142,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4607 u107 107) u117 117),(R Z7416 u19 19),(R u71 Z364 71)⟩,⟨Z1496,(R (R Z5194 u22 22) u90 90),Z1496,Z1496⟩,⟨Z2310,(R (R Z5610 u32 32) u106 106),Z2310,Z2310⟩,⟨Z3424,(R (R Z6362 u18 18) u28 28),Z3424,Z3424⟩⟩,⟨⟨Z628,(R (R Z4784 u76 76) u90 90),(R Z7741 u28 28),Z628⟩,⟨Z1739,(R (R Z5279 u22 22) u107 107),Z1739,Z1739⟩,⟨Z2507,(R (R Z5704 u117 117) u127 127),Z2507,Z2507⟩,⟨Z3753,Z6604,Z3753,Z3753⟩⟩,⟨⟨(R (R Z783 u8 8) u32 32),(R (R (R Z4867 u76 76) u106 106) u127 127),(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨(R Z1920 u117 117),(R (R (R Z5381 u90 90) u106 106) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5800 u107 107),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4010 u76 76) u106 106),(R (R Z6969 u19 19) u52 52),(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),(R Z4427 u32 32),(R (R Z7213 u18 18) u52 52),(R u20 (R u4 Z161 4) 20)⟩,⟨(R u121 Z1280 121),(R (R Z4990 u32 32) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z5524,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6182 u19 19),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4666,(R (R Z7492 u18 18) u19 19),(R u65 Z430 65)⟩,⟨(R (R Z1578 u23 23) u32 32),(R Z5216 u22 22),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5630 u32 32),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3524,(R Z6414 u19 19),Z3524,Z3524⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4803 u76 76) u106 106),(R Z7759 u28 28),(R u46 Z656 46)⟩,⟨(R Z1788 u3 3),(R Z5305 u22 22),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2596,(R Z5731 u127 127),Z2596,Z2596⟩,⟨Z3803,Z6650,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z845 65),(R Z4887 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,(R (R Z5408 u90 90) u117 117),Z1957,Z1957⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z5826,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4064,Z7033,Z4064,Z4064⟩⟩⟩,⟨⟨⟨Z284,(R Z4475 u106 106),Z7261,Z284⟩,⟨Z1376,Z5010,Z1376,Z1376⟩,⟨Z2246,(R (R Z5550 u106 106) u127 127),Z2246,Z2246⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6228 u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4719 u117 117) u127 127),(R (R Z7568 u19 19) u28 28),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1639,(R (R Z5239 u22 22) u32 32),Z1639,Z1639⟩,⟨Z2425,Z5661,Z2425,Z2425⟩,⟨Z3610,(R Z6446 u19 19),Z3610,Z3610⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4827 u32 32) u76 76),(R Z7806 u52 52),(R Z700 u110 110)⟩,⟨(R u4 Z1827 4),(R (R Z5340 u32 32) u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2642,(R (R Z5754 u106 106) u107 107),Z2642,Z2642⟩,⟨Z3854,Z6708,Z3854,Z3854⟩⟩,⟨⟨Z956,(R (R Z4927 u22 22) u106 106),Z956,Z956⟩,⟨(R u7 Z1990 7),Z5443,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z5855,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4199 u22 22),(R Z7072 u28 28),(R Z4199 u22 22),(R Z4199 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4276 u90 90) u106 106),(R Z7130 u28 28),(R u65 Z23 65)⟩,⟨(R Z1075 u117 117),(R (R Z4948 u90 90) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u56 Z2044 56),(R (R Z5477 u107 107) u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3029 57),Z6102,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4567 u106 106),(R Z7354 u28 28),(R u71 Z322 71)⟩,⟨Z1447,Z5036,Z1447,Z1447⟩,⟨Z2285,(R Z5596 u32 32),Z2285,Z2285⟩,⟨Z3376,(R Z6312 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4771 u22 22) u32 32) u76 76),(R Z7626 u19 19),(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),(R Z5266 u22 22),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2488,(R Z5686 u127 127),Z2488,Z2488⟩,⟨Z3708,(R (R Z6562 u28 28) u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z742 71),(R Z4851 u76 76),(R Z7849 u52 52),(R u71 Z742 71)⟩,⟨(R Z1870 u68 68),(R Z5365 u90 90),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2695,(R (R Z5778 u106 106) u127 127),Z2695,Z2695⟩,⟨(R (R Z3983 u22 22) u76 76),Z6905,(R (R Z3983 u22 22) u76 76),(R (R Z3983 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4379,(R Z7170 u52 52),(R u1 Z40 1)⟩,⟨(R u71 Z1174 71),(R Z4975 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5510 u32 32),Z2083,Z2083⟩,⟨Z3105,Z6152,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z389 1),Z4622,(R Z7444 u28 28),(R u1 Z389 1)⟩,⟨(R u126 Z1530 126),(R (R (R Z5198 u22 22) u90 90) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,(R (R Z5615 u32 32) u106 106),Z2336,Z2336⟩,⟨Z3430,(R Z6374 u18 18),Z3430,Z3430⟩⟩,⟨⟨Z635,(R (R (R Z4789 u76 76) u90 90) u106 106),(R Z7745 u28 28),Z635⟩,⟨Z1751,(R (R (R Z5284 u22 22) u107 107) u127 127),Z1751,Z1751⟩,⟨(R u57 Z2525 57),(R Z5711 u106 106),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3759,Z6620,Z3759,Z3759⟩⟩,⟨⟨Z798,(R (R Z4871 u76 76) u107 107),Z798,Z798⟩,⟨Z1924,(R (R Z5385 u90 90) u107 107),Z1924,Z1924⟩,⟨(R u126 Z2818 126),(R Z5805 u107 107),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4018 u76 76),Z6977,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4435 u32 32) u107 107),(R Z7222 u19 19),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1312 u18 18) u28 28) u58 58),Z4994,(R (R (R Z1312 u18 18) u28 28) u58 58),(R (R (R Z1312 u18 18) u28 28) u58 58)⟩,⟨Z2194,Z5530,Z2194,Z2194⟩,⟨(R u126 Z3199 126),Z6200,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z452,Z4686,(R (R Z7522 u18 18) u28 28),Z452⟩,⟨Z1584,(R Z5223 u22 22),Z1584,Z1584⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5641 u32 32),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3568,(R Z6422 u19 19),Z3568,Z3568⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4813 u32 32) u76 76),(R Z7763 u28 28),(R u46 Z667 46)⟩,⟨Z1797,(R (R Z5314 u32 32) u90 90),Z1797,Z1797⟩,⟨Z2605,Z5736,Z2605,Z2605⟩,⟨Z3823,Z6664,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4893 u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1966,(R (R Z5417 u90 90) u127 127),Z1966,Z1966⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z5833 u117 117),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4079,(R Z7040 u19 19),Z4079,Z4079⟩⟩⟩,⟨⟨⟨Z290,Z4486,Z7277,Z290⟩,⟨Z1381,(R Z5014 u106 106),Z1381,Z1381⟩,⟨Z2250,Z5560,Z2250,Z2250⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6244 u19 19),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4735 u76 76) u90 90),(R (R Z7591 u19 19) u28 28),(R Z514 u3 3)⟩,⟨(R Z1653 u88 88),(R (R (R Z5243 u22 22) u32 32) u117 117),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5665 u106 106),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3633,Z6464,Z3633,Z3633⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4831 u32 32) u76 76),(R Z7813 u52 52),(R Z704 u110 110)⟩,⟨(R u4 Z1836 4),(R (R Z5344 u32 32) u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2646,(R (R Z5759 u106 106) u107 107),Z2646,Z2646⟩,⟨Z3861,Z6885,Z3861,Z3861⟩⟩,⟨⟨(R Z966 u84 84),(R Z4931 u22 22),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),Z5448,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),(R Z5862 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4215 u22 22) u106 106),Z7081,(R (R Z4215 u22 22) u106 106),(R (R Z4215 u22 22) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4240 u22 22) u117 117),(R Z7091 u18 18),(R u1 Z7 1)⟩,⟨(R (R Z1044 u22 22) u23 23),(R Z4937 u90 90),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨(R u71 Z2013 71),Z5458,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),Z6032,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z295,(R Z4520 u107 107),(R Z7292 u52 52),Z295⟩,⟨Z1390,(R (R Z5020 u106 106) u127 127),Z1390,Z1390⟩,⟨Z2255,Z5570,Z2255,Z2255⟩,⟨Z3328,Z6268,Z3328,Z3328⟩⟩,⟨⟨(R Z540 u76 76),(R Z4740 u76 76),(R (R Z7596 u19 19) u28 28),(R Z540 u76 76)⟩,⟨(R Z1658 u88 88),(R (R Z5249 u22 22) u107 107),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z5671 u106 106) u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3645,(R Z6488 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4837 u32 32) u76 76) u127 127),(R Z7825 u52 52),(R u7 Z714 7)⟩,⟨Z1850,(R Z5352 u90 90),Z1850,Z1850⟩,⟨Z2655,(R (R Z5764 u106 106) u117 117),Z2655,Z2655⟩,⟨Z3875,(R Z6891 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4307 u90 90),(R Z7136 u28 28),(R u65 Z28 65)⟩,⟨Z1121,(R Z4956 u106 106),Z1121,Z1121⟩,⟨Z2061,Z5488,Z2061,Z2061⟩,⟨(R u57 Z3034 57),(R Z6118 u19 19),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4584 u106 106),(R Z7375 u52 52),(R u71 Z328 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5043 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5601 u32 32),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3386,Z6336,Z3386,Z3386⟩⟩,⟨⟨Z609,(R (R Z4776 u22 22) u76 76),(R (R Z7650 u28 28) u52 52),Z609⟩,⟨Z1712,(R (R Z5271 u22 22) u106 106),Z1712,Z1712⟩,⟨Z2499,(R Z5694 u117 117),Z2499,Z2499⟩,⟨Z3722,Z6580,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1894,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1894,Z1894⟩,⟨(R Z2716 u84 84),(R (R (R Z5785 u106 106) u117 117) u127 127),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R Z3995 u76 76),(R Z6932 u18 18),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4399,(R Z7189 u19 19),(R u65 Z68 65)⟩,⟨(R u57 Z1242 57),(R (R Z4982 u32 32) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),(R Z5516 u32 32),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3116,(R Z6164 u52 52),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z415 65),(R Z4647 u127 127),(R (R Z7451 u28 28) u52 52),(R u65 Z415 65)⟩,⟨(R u126 Z1546 126),(R (R (R Z5207 u22 22) u90 90) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2346 u110 110),(R (R (R Z5621 u32 32) u107 107) u117 117),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3469,(R (R Z6394 u18 18) u52 52),Z3469,Z3469⟩⟩,⟨⟨Z647,(R (R Z4794 u76 76) u90 90),(R Z7750 u28 28),Z647⟩,⟨Z1761,(R Z5292 u22 22),Z1761,Z1761⟩,⟨(R u121 Z2548 121),(R Z5718 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3780,Z6636,Z3780,Z3780⟩⟩,⟨⟨(R Z806 u76 76),(R Z4877 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1931,(R (R Z5393 u90 90) u117 117),Z1931,Z1931⟩,⟨(R u56 Z2828 56),(R (R Z5812 u107 107) u117 117),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨(R Z4042 u76 76),(R Z6997 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4455 u32 32) u117 117),(R Z7249 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1365 u19 19) u28 28),(R Z5001 u127 127),(R (R Z1365 u19 19) u28 28),(R (R Z1365 u19 19) u28 28)⟩,⟨Z2210,(R Z5541 u127 127),Z2210,Z2210⟩,⟨(R u126 Z3206 126),Z6212,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z462,Z4703,(R (R (R Z7529 u18 18) u28 28) u52 52),Z462⟩,⟨(R Z1602 u127 127),(R Z5228 u22 22),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2408,(R (R Z5648 u32 32) u117 117),Z2408,Z2408⟩,⟨Z3575,(R Z6432 u19 19),Z3575,Z3575⟩⟩,⟨⟨Z683,(R Z4818 u76 76),(R Z7774 u52 52),Z683⟩,⟨(R Z1817 u107 107),(R (R Z5323 u90 90) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2612,(R Z5743 u117 117),Z2612,Z2612⟩,⟨Z3829,Z6686,Z3829,Z3829⟩⟩,⟨⟨Z909,(R (R (R Z4900 u76 76) u117 117) u127 127),Z909,Z909⟩,⟨(R Z1975 u110 110),(R (R Z5433 u32 32) u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2941 57),Z5841,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4092,Z7050,Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4260 u90 90),(R Z7102 u19 19),(R u1 Z16 1)⟩,⟨Z1051,(R Z4941 u90 90),Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R Z5466 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6052 u19 19),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4539 u117 117),(R (R Z7322 u19 19) u28 28),(R u7 Z308 7)⟩,⟨Z1427,(R (R Z5025 u107 107) u117 117),Z1427,Z1427⟩,⟨Z2259,(R Z5587 u32 32),Z2259,Z2259⟩,⟨Z3352,Z6284,Z3352,Z3352⟩⟩,⟨⟨(R Z545 u107 107),(R Z4745 u76 76),(R Z7608 u19 19),(R Z545 u107 107)⟩,⟨(R u1 Z1672 1),(R (R Z5254 u22 22) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,(R Z5675 u107 107),Z2461,Z2461⟩,⟨Z3663,(R Z6542 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z722 7),(R Z4842 u76 76),(R Z7832 u52 52),(R u7 Z722 7)⟩,⟨Z1858,(R Z5356 u90 90),Z1858,Z1858⟩,⟨Z2660,(R Z5769 u106 106),Z2660,Z2660⟩,⟨Z3883,Z6895,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4319 u32 32),(R Z7150 u52 52),(R u65 Z32 65)⟩,⟨(R Z1126 u88 88),Z4960,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2074,(R Z5495 u117 117),Z2074,Z2074⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6132 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4594 u107 107),(R Z7407 u18 18),(R u71 Z332 71)⟩,⟨Z1487,(R Z5050 u127 127),Z1487,Z1487⟩,⟨(R u46 Z2299 46),(R (R Z5607 u32 32) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3413,(R (R Z6350 u18 18) u19 19),Z3413,Z3413⟩⟩,⟨⟨Z621,(R (R (R Z4780 u22 22) u76 76) u117 117),(R Z7738 u28 28),Z621⟩,⟨Z1729,(R (R (R Z5276 u22 22) u106 106) u127 127),Z1729,Z1729⟩,⟨(R Z2503 u110 110),Z5700,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3735,(R Z6596 u52 52),Z3735,Z3735⟩⟩,⟨⟨(R Z780 u8 8),(R (R Z4863 u76 76) u106 106),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1902,(R (R Z5377 u90 90) u106 106),Z1902,Z1902⟩,⟨Z2738,(R (R Z5795 u107 107) u127 127),Z2738,Z2738⟩,⟨(R Z4002 u76 76),(R (R Z6961 u19 19) u28 28),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4419 u127 127),(R (R Z7202 u18 18) u19 19),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1276 121),(R Z4986 u32 32),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2141 46),Z5521,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3120,Z6176,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z424 65),Z4655,(R Z7472 u52 52),(R u65 Z424 65)⟩,⟨Z1572,(R (R Z5213 u22 22) u107 107),Z1572,Z1572⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5626 u32 32),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3475,(R Z6404 u19 19),Z3475,Z3475⟩⟩,⟨⟨Z652,(R Z4799 u76 76),(R Z7754 u28 28),Z652⟩,⟨Z1765,(R (R Z5299 u22 22) u117 117),Z1765,Z1765⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z5727,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3787,Z6644,Z3787,Z3787⟩⟩,⟨⟨Z811,(R Z4883 u76 76),Z811,Z811⟩,⟨Z1951,(R Z5401 u90 90),Z1951,Z1951⟩,⟨Z2836,Z5821,Z2836,Z2836⟩,⟨(R Z4059 u90 90),Z7009,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4467 u32 32) u127 127),(R (R Z7255 u28 28) u52 52),(R Z269 u8 8)⟩,⟨Z1373,Z5006,Z1373,Z1373⟩,⟨Z2243,(R Z5545 u106 106),Z2243,Z2243⟩,⟨(R (R Z3232 u61 61) u64 64),Z6220,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4715 u117 117),(R Z7561 u18 18),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1633,(R (R Z5236 u22 22) u32 32),Z1633,Z1633⟩,⟨Z2420,(R Z5654 u107 107),Z2420,Z2420⟩,⟨Z3596,(R Z6440 u19 19),Z3596,Z3596⟩⟩,⟨⟨Z690,(R Z4824 u76 76),Z7798,Z690⟩,⟨(R u4 Z1822 4),(R (R Z5331 u90 90) u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2635 u19 19) u52 52),(R (R Z5749 u117 117) u127 127),(R (R Z2635 u19 19) u52 52),(R (R Z2635 u19 19) u52 52)⟩,⟨Z3837,Z6698,Z3837,Z3837⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4924 u22 22) u32 32),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z5439 u32 32) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R Z5848 u117 117),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4190 u22 22) u90 90),Z7061,(R (R Z4190 u22 22) u90 90),(R (R Z4190 u22 22) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4271 u90 90),Z7112,(R u65 Z20 65)⟩,⟨(R Z1072 u117 117),(R Z4945 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2030,(R (R Z5472 u106 106) u127 127),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z6092,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4555 u106 106) u107 107),Z7338,(R u71 Z319 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5032 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2264,(R Z5592 u32 32),Z2264,Z2264⟩,⟨Z3372,(R Z6298 u19 19),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4750 u76 76) u127 127),(R (R Z7616 u19 19) u52 52),(R u4 Z551 4)⟩,⟨(R u65 Z1692 65),(R Z5261 u22 22),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2479 u64 64),Z5680,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3690,(R Z6552 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z736 71),(R Z4847 u76 76),Z7845,(R u71 Z736 71)⟩,⟨(R Z1867 u68 68),(R (R Z5362 u90 90) u127 127),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2664,(R Z5774 u106 106),Z2664,Z2664⟩,⟨(R Z3974 u76 76),(R Z6899 u52 52),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4354 u117 117),Z7167,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u71 Z1169 71),(R Z4970 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u120 120),(R (R Z5505 u117 117) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6144,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4614 u107 107),(R Z7419 u19 19),(R u71 Z369 71)⟩,⟨Z1497,(R (R (R Z5195 u22 22) u32 32) u90 90),Z1497,Z1497⟩,⟨(R Z2321 u61 61),(R (R Z5611 u32 32) u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3425,(R (R Z6364 u18 18) u28 28),Z3425,Z3425⟩⟩,⟨⟨Z629,(R (R Z4785 u76 76) u90 90),(R Z7742 u28 28),Z629⟩,⟨Z1741,(R (R Z5280 u22 22) u107 107),Z1741,Z1741⟩,⟨(R u57 Z2509 57),(R Z5707 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3754,Z6610,Z3754,Z3754⟩⟩,⟨⟨Z787,(R (R Z4868 u76 76) u107 107),Z787,Z787⟩,⟨(R Z1921 u117 117),(R (R Z5382 u90 90) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5801 u107 107) u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4011 u76 76) u106 106),Z6974,(R (R Z4011 u76 76) u106 106),(R (R Z4011 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u8 8),(R (R Z4430 u32 32) u106 106),(R (R Z7217 u19 19) u28 28),(R (R u4 (R Z163 u3 3) 4) u8 8)⟩,⟨(R Z1282 u90 90),Z4991,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 Z2154 46),Z5525,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6184 u19 19),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4670 u127 127),(R (R Z7494 u18 18) u19 19),(R u65 Z431 65)⟩,⟨Z1580,(R (R Z5218 u22 22) u117 117),Z1580,Z1580⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5631 u32 32) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3563,(R Z6416 u19 19),Z3563,Z3563⟩⟩,⟨⟨Z657,(R (R Z4804 u76 76) u107 107),(R Z7760 u28 28),Z657⟩,⟨(R Z1790 u3 3),(R (R Z5308 u22 22) u117 117),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2598,Z5732,Z2598,Z2598⟩,⟨Z3805,Z6652,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4888 u76 76) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1960,(R Z5410 u90 90),Z1960,Z1960⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z5827 u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4068,Z7037,Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z287,(R Z4478 u107 107),Z7262,Z287⟩,⟨Z1377,(R Z5011 u127 127),Z1377,Z1377⟩,⟨Z2247,(R Z5554 u107 107),Z2247,Z2247⟩,⟨(R u126 Z3302 126),Z6232,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z493,(R Z4730 u127 127),(R (R Z7588 u19 19) u28 28),Z493⟩,⟨Z1642,(R (R Z5240 u22 22) u32 32),Z1642,Z1642⟩,⟨Z2427,(R Z5662 u127 127),Z2427,Z2427⟩,⟨Z3611,(R Z6448 u19 19),Z3611,Z3611⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4828 u32 32) u76 76) u106 106),Z7808,(R Z701 u110 110)⟩,⟨Z1829,(R (R Z5341 u32 32) u90 90),Z1829,Z1829⟩,⟨Z2643,(R (R Z5755 u106 106) u107 107),Z2643,Z2643⟩,⟨Z3858,(R Z6710 u52 52),Z3858,Z3858⟩⟩,⟨⟨Z958,(R (R Z4928 u22 22) u107 107),Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z5444 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R Z5856 u127 127),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4204 u22 22) u32 32),Z7075,(R (R Z4204 u22 22) u32 32),(R (R Z4204 u22 22) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4278 u90 90) u107 107),(R Z7132 u28 28),(R u65 Z24 65)⟩,⟨Z1108,(R Z4950 u90 90),Z1108,Z1108⟩,⟨(R u56 Z2047 56),(R Z5479 u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3030 57),Z6104,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4571 u106 106),(R Z7355 u28 28),(R u71 Z324 71)⟩,⟨Z1458,Z5037,Z1458,Z1458⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z5597 u32 32) u127 127),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3380,Z6316,Z3380,Z3380⟩⟩,⟨⟨Z559,(R (R Z4772 u22 22) u76 76),(R Z7627 u19 19),Z559⟩,⟨(R u65 Z1700 65),(R (R Z5267 u22 22) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,Z5687,Z2489,Z2489⟩,⟨Z3713,(R (R Z6564 u28 28) u52 52),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z745 71),(R Z4852 u76 76),(R Z7851 u52 52),(R u71 Z745 71)⟩,⟨Z1871,(R Z5366 u90 90),Z1871,Z1871⟩,⟨Z2700,(R (R Z5779 u106 106) u117 117),Z2700,Z2700⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z6918 u18 18),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4380,(R Z7172 u52 52),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),(R Z4978 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R (R Z5511 u32 32) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3106,Z6154,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z392 1),Z4627,(R Z7445 u28 28),(R u1 Z392 1)⟩,⟨(R u126 Z1535 126),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2339,(R (R (R Z5616 u32 32) u106 106) u127 127),Z2339,Z2339⟩,⟨Z3441,(R Z6380 u18 18),Z3441,Z3441⟩⟩,⟨⟨Z638,(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R Z7746 u28 28) u52 52),Z638⟩,⟨Z1754,(R Z5285 u22 22),Z1754,Z1754⟩,⟨(R u121 Z2535 121),(R Z5712 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3763,(R Z6622 u52 52),Z3763,Z3763⟩⟩,⟨⟨Z799,(R (R (R Z4872 u76 76) u107 107) u117 117),Z799,Z799⟩,⟨Z1925,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1925,Z1925⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z5806 u107 107) u127 127),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z4022 u76 76),Z6979,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4446 u32 32),(R Z7223 u19 19),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),Z4996,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58)⟩,⟨Z2196,(R Z5531 u127 127),Z2196,Z2196⟩,⟨(R u126 Z3200 126),Z6202,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z453,Z4687,(R (R Z7523 u18 18) u28 28),Z453⟩,⟨Z1585,(R Z5224 u22 22),Z1585,Z1585⟩,⟨Z2401,(R (R Z5642 u32 32) u127 127),Z2401,Z2401⟩,⟨Z3569,(R Z6424 u19 19),Z3569,Z3569⟩⟩,⟨⟨(R u46 Z670 46),(R Z4814 u76 76),(R (R Z7764 u28 28) u52 52),(R u46 Z670 46)⟩,⟨(R Z1813 u107 107),(R Z5315 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2607,(R Z5737 u127 127),Z2607,Z2607⟩,⟨Z3824,Z6672,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4894 u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1969,Z5419,Z1969,Z1969⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z5834 u117 117) u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4082 u106 106),Z7041,(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨Z291,Z4491,Z7287,Z291⟩,⟨Z1384,(R Z5015 u106 106),Z1384,Z1384⟩,⟨Z2251,Z5561,Z2251,Z2251⟩,⟨Z3317,Z6248,Z3317,Z3317⟩⟩,⟨⟨(R Z515 u3 3),(R Z4736 u76 76),(R (R Z7592 u19 19) u28 28),(R Z515 u3 3)⟩,⟨(R Z1654 u88 88),(R (R Z5245 u22 22) u32 32),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2449 u107 107),(R Z5666 u106 106),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3635,Z6468,Z3635,Z3635⟩⟩,⟨⟨Z705,(R (R Z4832 u32 32) u76 76),Z7814,Z705⟩,⟨Z1845,(R (R Z5346 u32 32) u90 90),Z1845,Z1845⟩,⟨Z2647,(R (R (R Z5760 u106 106) u107 107) u127 127),Z2647,Z2647⟩,⟨Z3862,Z6886,Z3862,Z3862⟩⟩,⟨⟨(R Z967 u84 84),(R Z4932 u22 22),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1997 7),Z5452,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R Z5864 u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4218 u22 22) u107 107),(R (R Z7082 u18 18) u19 19),(R (R Z4218 u22 22) u107 107),(R (R Z4218 u22 22) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4247 u22 22),(R (R Z7093 u18 18) u52 52),(R u1 Z12 1)⟩,⟨(R (R Z1046 u22 22) u23 23),(R Z4938 u90 90),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R u71 Z2016 71),(R Z5460 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z6040,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,Z4523,(R Z7293 u18 18),Z296⟩,⟨Z1391,(R Z5021 u107 107),Z1391,Z1391⟩,⟨Z2256,Z5575,Z2256,Z2256⟩,⟨Z3335,Z6272,Z3335,Z3335⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4741 u76 76) u106 106),(R (R Z7603 u19 19) u52 52),(R (R Z541 u76 76) u107 107)⟩,⟨Z1659,(R Z5250 u22 22),Z1659,Z1659⟩,⟨Z2454,(R Z5672 u107 107),Z2454,Z2454⟩,⟨Z3647,Z6492,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z716 7),(R Z4838 u76 76),Z7827,(R u7 Z716 7)⟩,⟨Z1852,(R (R Z5353 u90 90) u106 106),Z1852,Z1852⟩,⟨Z2656,(R Z5766 u106 106),Z2656,Z2656⟩,⟨Z3880,Z6892,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4310 u90 90) u127 127),Z7141,(R u65 Z29 65)⟩,⟨(R Z1123 u88 88),(R Z4957 u107 107),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2067,(R Z5490 u117 117),Z2067,Z2067⟩,⟨(R u121 Z3046 121),(R Z6120 u19 19),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4586 u106 106) u127 127),(R Z7390 u52 52),(R u71 Z329 71)⟩,⟨Z1476,Z5045,Z1476,Z1476⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5602 u32 32),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3388,Z6340,Z3388,Z3388⟩⟩,⟨⟨Z615,(R (R Z4777 u22 22) u76 76),Z7674,Z615⟩,⟨Z1723,(R (R Z5272 u22 22) u106 106),Z1723,Z1723⟩,⟨Z2500,Z5696,Z2500,Z2500⟩,⟨Z3725,Z6582,Z3725,Z3725⟩⟩,⟨⟨Z754,(R (R Z4860 u76 76) u106 106),Z754,Z754⟩,⟨Z1895,(R (R Z5374 u90 90) u106 106),Z1895,Z1895⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z5788 u106 106) u127 127),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z3996 u76 76),(R Z6936 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4406 u117 117),(R Z7192 u28 28),(R u65 Z69 65)⟩,⟨(R u57 Z1244 57),(R Z4983 u32 32),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),(R (R Z5517 u32 32) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3117,Z6166,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z418 65),Z4650,(R Z7452 u28 28),(R u65 Z418 65)⟩,⟨Z1553,(R Z5210 u22 22),Z1553,Z1553⟩,⟨Z2347,(R (R Z5623 u32 32) u107 107),Z2347,Z2347⟩,⟨Z3470,(R Z6398 u18 18),Z3470,Z3470⟩⟩,⟨⟨Z649,(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7751 u28 28),Z649⟩,⟨(R Z1762 u106 106),(R (R Z5294 u22 22) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,(R Z5720 u107 107),Z2560,Z2560⟩,⟨Z3783,Z6638,Z3783,Z3783⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4879 u76 76) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u46 Z1935 46),(R (R Z5396 u90 90) u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u56 Z2830 56),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R (R Z4046 u76 76) u127 127),(R (R Z6999 u28 28) u52 52),(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4462 u32 32),(R Z7250 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1368,(R Z5002 u106 106),Z1368,Z1368⟩,⟨Z2212,(R (R Z5542 u106 106) u107 107),Z2212,Z2212⟩,⟨(R u126 Z3208 126),Z6214,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z464,Z4704,(R (R Z7530 u18 18) u28 28),Z464⟩,⟨(R Z1603 u127 127),(R (R Z5231 u22 22) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2413,(R (R (R Z5649 u32 32) u117 117) u127 127),Z2413,Z2413⟩,⟨Z3589,(R Z6434 u19 19),Z3589,Z3589⟩⟩,⟨⟨Z684,(R Z4820 u76 76),Z7778,Z684⟩,⟨Z1818,(R (R Z5327 u32 32) u90 90),Z1818,Z1818⟩,⟨Z2613,Z5745,Z2613,Z2613⟩,⟨Z3830,Z6688,Z3830,Z3830⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4921 u22 22) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1976 u110 110),(R (R Z5434 u32 32) u107 107),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2946 57),(R Z5842 u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4103,(R Z7051 u52 52),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4262 u32 32) u90 90),(R Z7103 u19 19),(R u1 Z17 1)⟩,⟨Z1054,(R (R Z4942 u90 90) u106 106),Z1054,Z1054⟩,⟨(R u71 Z2022 71),(R Z5467 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6056,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4547,Z7335,(R u7 Z315 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5028 u107 107) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2260,(R (R Z5588 u32 32) u106 106),Z2260,Z2260⟩,⟨Z3353,(R Z6288 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z547,(R Z4746 u76 76),(R Z7609 u19 19),Z547⟩,⟨(R u1 Z1675 1),(R Z5256 u22 22),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2463,(R (R Z5676 u107 107) u117 117),Z2463,Z2463⟩,⟨Z3665,(R Z6544 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z723 7),(R Z4843 u76 76),(R Z7835 u52 52),(R u7 Z723 7)⟩,⟨Z1861,(R Z5357 u90 90),Z1861,Z1861⟩,⟨Z2661,(R (R Z5770 u106 106) u117 117),Z2661,Z2661⟩,⟨Z3884,Z6896,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4322,Z7155,(R u65 Z33 65)⟩,⟨Z1127,Z4967,Z1127,Z1127⟩,⟨(R Z2077 u120 120),(R Z5498 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3071,Z6134,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z333 71),(R Z4595 u107 107),(R (R Z7409 u18 18) u52 52),(R u71 Z333 71)⟩,⟨Z1490,(R Z5052 u117 117),Z1490,Z1490⟩,⟨(R u46 Z2304 46),(R (R (R Z5608 u32 32) u106 106) u107 107),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3415,(R (R Z6352 u18 18) u19 19),Z3415,Z3415⟩⟩,⟨⟨Z625,(R (R Z4782 u22 22) u76 76),(R (R Z7739 u28 28) u52 52),Z625⟩,⟨Z1734,(R (R Z5277 u22 22) u107 107),Z1734,Z1734⟩,⟨(R Z2504 u110 110),(R Z5701 u127 127),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3750,Z6600,Z3750,Z3750⟩⟩,⟨⟨(R Z781 u32 32),(R (R (R Z4864 u76 76) u106 106) u117 117),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1908,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1908,Z1908⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5796 u107 107),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4003 u76 76),(R Z6964 u19 19),(R Z4003 u76 76),(R Z4003 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4422 u32 32),(R (R Z7205 u18 18) u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z4987 u32 32) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2147 46),(R Z5522 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3121,(R Z6178 u18 18),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z427 65),(R Z4658 u117 117),(R Z7484 u52 52),(R u65 Z427 65)⟩,⟨(R (R Z1574 u23 23) u32 32),(R Z5214 u22 22),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5627 u32 32),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3517,(R (R Z6410 u19 19) u28 28),Z3517,Z3517⟩⟩,⟨⟨Z653,(R (R Z4800 u32 32) u76 76),(R (R Z7757 u28 28) u52 52),Z653⟩,⟨Z1773,(R (R Z5302 u22 22) u127 127),Z1773,Z1773⟩,⟨(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R Z5728 u117 117),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3789,(R Z6646 u52 52),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z840 65),(R Z4884 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,(R (R Z5402 u90 90) u127 127),Z1954,Z1954⟩,⟨Z2839,(R Z5822 u127 127),Z2839,Z2839⟩,⟨(R Z4060 u90 90),Z7018,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),Z4471,(R Z7256 u28 28),(R (R Z270 u8 8) u22 22)⟩,⟨Z1374,Z5007,Z1374,Z1374⟩,⟨Z2244,(R (R Z5547 u106 106) u117 117),Z2244,Z2244⟩,⟨(R (R Z3233 u61 61) u64 64),Z6224,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4716 u117 117),(R (R Z7562 u18 18) u52 52),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1635,(R (R (R Z5237 u22 22) u32 32) u106 106),Z1635,Z1635⟩,⟨Z2422,Z5656,Z2422,Z2422⟩,⟨Z3606,(R (R Z6442 u19 19) u52 52),Z3606,Z3606⟩⟩,⟨⟨Z692,(R (R Z4825 u76 76) u127 127),Z7799,Z692⟩,⟨Z1823,(R (R Z5336 u90 90) u117 117),Z1823,Z1823⟩,⟨(R (R Z2637 u19 19) u52 52),(R Z5752 u127 127),(R (R Z2637 u19 19) u52 52),(R (R Z2637 u19 19) u52 52)⟩,⟨Z3840,(R Z6702 u52 52),Z3840,Z3840⟩⟩,⟨⟨(R Z915 u90 90),(R Z4925 u22 22),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1986 7),(R Z5441 u32 32),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),(R Z5852 u127 127),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4191 u22 22) u90 90),Z7067,(R (R Z4191 u22 22) u90 90),(R (R Z4191 u22 22) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4274 u90 90) u106 106),(R Z7128 u28 28),(R u65 Z21 65)⟩,⟨(R Z1073 u117 117),(R Z4946 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u56 Z2036 56),(R Z5475 u107 107),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3021 57),Z6098,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4556 u106 106) u107 107),Z7339,(R u71 Z320 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5034,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2267,(R Z5593 u32 32),Z2267,Z2267⟩,⟨Z3373,(R Z6300 u19 19),Z3373,Z3373⟩⟩,⟨⟨Z553,(R (R (R Z4768 u22 22) u76 76) u90 90),(R Z7623 u19 19),Z553⟩,⟨(R u65 Z1694 65),(R Z5262 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,Z5681,Z2485,Z2485⟩,⟨Z3691,(R Z6554 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4848 u76 76) u127 127),(R Z7846 u52 52),(R u71 Z739 71)⟩,⟨(R Z1868 u68 68),(R (R Z5363 u90 90) u106 106),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2665,(R (R Z5775 u106 106) u117 117),Z2665,Z2665⟩,⟨(R Z3976 u76 76),Z6900,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4356 u117 117),(R Z7168 u52 52),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u71 Z1171 71),Z4971,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u120 120),(R Z5508 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6148,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R Z4618 u107 107) u127 127),(R (R Z7421 u19 19) u52 52),(R (R Z386 u68 68) u88 88)⟩,⟨Z1498,(R (R Z5196 u22 22) u90 90),Z1498,Z1498⟩,⟨Z2332,(R (R Z5612 u32 32) u106 106),Z2332,Z2332⟩,⟨Z3427,(R Z6368 u18 18),Z3427,Z3427⟩⟩,⟨⟨Z631,(R (R Z4787 u76 76) u90 90),(R Z7743 u28 28),Z631⟩,⟨Z1744,(R (R (R Z5281 u22 22) u107 107) u117 117),Z1744,Z1744⟩,⟨(R u57 Z2512 57),(R Z5709 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3756,Z6614,Z3756,Z3756⟩⟩,⟨⟨Z788,(R (R Z4869 u76 76) u107 107),Z788,Z788⟩,⟨(R Z1922 u117 117),(R (R Z5383 u90 90) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z2815 126),(R Z5802 u107 107),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4012 u76 76) u106 106),Z6975,(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4431 u32 32) u106 106),(R Z7219 u19 19),Z194⟩,⟨(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R Z4992 u106 106),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58)⟩,⟨(R Z2160 u58 58),Z5526,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3195 126),Z6188,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z436,(R Z4671 u127 127),(R (R Z7497 u18 18) u19 19),Z436⟩,⟨Z1581,(R (R Z5221 u22 22) u127 127),Z1581,Z1581⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5638 u32 32),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3564,(R Z6418 u19 19),Z3564,Z3564⟩⟩,⟨⟨Z663,(R Z4807 u76 76),(R (R Z7761 u28 28) u52 52),Z663⟩,⟨(R Z1791 u3 3),(R (R (R Z5309 u22 22) u117 117) u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2599,Z5733,Z2599,Z2599⟩,⟨Z3806,Z6656,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4890 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1962,(R (R Z5413 u90 90) u117 117),Z1962,Z1962⟩,⟨(R (R Z2874 u117 117) u120 120),Z5830,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4071 u32 32),Z7038,(R Z4071 u32 32),(R Z4071 u32 32)⟩⟩⟩,⟨⟨⟨Z288,(R Z4479 u107 107),(R Z7270 u52 52),Z288⟩,⟨Z1378,(R (R Z5012 u106 106) u107 107),Z1378,Z1378⟩,⟨Z2248,(R (R Z5555 u107 107) u117 117),Z2248,Z2248⟩,⟨(R u126 Z3303 126),Z6236,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z499,(R Z4731 u127 127),(R (R Z7589 u19 19) u28 28),Z499⟩,⟨Z1644,(R (R Z5241 u22 22) u32 32),Z1644,Z1644⟩,⟨Z2429,(R (R Z5663 u106 106) u107 107),Z2429,Z2429⟩,⟨Z3613,(R Z6456 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4829 u32 32) u76 76) u107 107),(R Z7810 u52 52),(R Z702 u110 110)⟩,⟨(R u4 Z1831 4),(R (R (R Z5342 u32 32) u90 90) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2644,(R (R Z5756 u106 106) u107 107),Z2644,Z2644⟩,⟨Z3859,(R Z6712 u52 52),Z3859,Z3859⟩⟩,⟨⟨Z961,(R Z4929 u22 22),Z961,Z961⟩,⟨(R u7 Z1993 7),(R Z5445 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),(R Z5858 u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4211 u22 22),Z7078,(R Z4211 u22 22),(R Z4211 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4298 u90 90) u117 117),(R Z7133 u28 28),(R u65 Z25 65)⟩,⟨Z1109,(R (R Z4951 u90 90) u127 127),Z1109,Z1109⟩,⟨(R Z2052 u8 8),(R (R Z5480 u107 107) u127 127),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z3031 57),Z6108,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4575 u106 106) u117 117),(R Z7357 u28 28),(R u71 Z325 71)⟩,⟨Z1461,(R Z5038 u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z5598 u32 32) u106 106),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3382,Z6320,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4773 u22 22) u76 76),(R (R Z7628 u19 19) u52 52),(R u4 Z561 4)⟩,⟨(R u65 Z1701 65),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2490,(R Z5689 u117 117),Z2490,Z2490⟩,⟨Z3716,(R Z6566 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z746 71),(R Z4853 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,(R (R Z5369 u90 90) u117 117),Z1879,Z1879⟩,⟨Z2706,(R Z5781 u106 106),Z2706,Z2706⟩,⟨(R (R Z3988 u76 76) u90 90),Z6920,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4382 u106 106),Z7176,(R u1 Z44 1)⟩,⟨(R Z1177 u88 88),(R Z4979 u32 32),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u57 Z2089 57),(R (R Z5512 u32 32) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3107,Z6158,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z395 1),Z4631,(R Z7446 u28 28),(R u1 Z395 1)⟩,⟨(R u126 Z1536 126),(R (R Z5201 u22 22) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2342 u110 110),(R (R Z5617 u32 32) u107 107),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3443,(R Z6382 u18 18),Z3443,Z3443⟩⟩,⟨⟨Z641,(R (R Z4791 u76 76) u90 90),(R Z7747 u28 28),Z641⟩,⟨Z1757,(R (R Z5288 u22 22) u117 117),Z1757,Z1757⟩,⟨(R u121 Z2541 121),(R (R Z5713 u106 106) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3775,Z6626,Z3775,Z3775⟩⟩,⟨⟨Z800,(R (R Z4874 u76 76) u107 107),Z800,Z800⟩,⟨(R u46 Z1926 46),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2825,(R (R Z5807 u107 107) u117 117),Z2825,Z2825⟩,⟨(R Z4026 u76 76),(R Z6993 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4447 u32 32),(R Z7224 u19 19),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,Z4997,Z1341,Z1341⟩,⟨Z2198,(R Z5532 u106 106),Z2198,Z2198⟩,⟨(R u126 Z3201 126),Z6204,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z456,(R Z4690 u127 127),(R (R Z7524 u18 18) u28 28),Z456⟩,⟨Z1590,(R (R Z5225 u22 22) u106 106),Z1590,Z1590⟩,⟨Z2402,(R (R Z5643 u32 32) u117 117),Z2402,Z2402⟩,⟨Z3570,(R Z6426 u19 19),Z3570,Z3570⟩⟩,⟨⟨Z679,(R Z4815 u76 76),(R Z7765 u28 28),Z679⟩,⟨Z1814,(R (R Z5317 u90 90) u106 106),Z1814,Z1814⟩,⟨Z2608,(R Z5739 u117 117),Z2608,Z2608⟩,⟨Z3826,Z6680,Z3826,Z3826⟩⟩,⟨⟨(R u65 Z856 65),(R Z4896 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1971 u110 110),Z5425,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u56 (R u24 Z2888 24) 56),(R Z5837 u127 127),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,⟨(R Z4083 u106 106),(R Z7043 u28 28),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨Z292,Z4506,(R Z7288 u52 52),Z292⟩,⟨Z1386,(R Z5016 u106 106),Z1386,Z1386⟩,⟨Z2252,(R Z5562 u117 117),Z2252,Z2252⟩,⟨Z3318,(R Z6256 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z518 u3 3),(R Z4737 u76 76),(R (R Z7593 u19 19) u28 28),(R Z518 u3 3)⟩,⟨Z1655,(R (R (R Z5246 u22 22) u32 32) u127 127),Z1655,Z1655⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5667 u106 106),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3641,Z6472,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4833 u32 32) u76 76),(R Z7815 u52 52),(R u7 Z707 7)⟩,⟨Z1846,(R (R Z5347 u32 32) u90 90),Z1846,Z1846⟩,⟨Z2648,(R Z5761 u106 106),Z2648,Z2648⟩,⟨Z3864,(R Z6887 u18 18),Z3864,Z3864⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4933 u22 22) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2007 71),(R Z5453 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2958 121),(R Z5868 u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4230 u22 22),(R (R Z7085 u18 18) u28 28),(R Z4230 u22 22),(R Z4230 u22 22)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34686 ok34686)
