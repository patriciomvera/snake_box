import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s35569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 999913478834339920) (lf 57349)) (node (lf 56628540153895) (lf 102265050841140) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 1035940071326974004) (lf 14027399365) (lf 14027399365)) (node (lf 15638249672) (lf 134702926594110) (lf 15638249672) (lf 15638249672))) (node (node (lf 9887797121270329483274) (lf 123155772080135) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3154468903) (lf 1035951070067343456) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 1117015860944044086) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 828759097855049740) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 900825483422728199) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909034) (lf 13422362664) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332287332425) (lf 1008911878103760960) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 1044916484390453268) (lf 3326223) (lf 3326223))) (node (node (lf 103364630315148) (lf 1008889885857579032) (lf 103364630315148) (lf 103364630315148)) (node (lf 14161633475) (lf 9150485875051465343020) (lf 14161633475) (lf 14161633475)) (node (lf 140752589668560) (lf 126458065109076) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440955) (lf 8191291207615796346916) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3309935) (lf 936853182003937342) (lf 1204363)) (node (lf 10920940892388331929636) (lf 119857237147702) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14698504387) (lf 123153758814260) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 1103509466014089296) (lf 7315693645) (lf 7315693645))) (node (node (lf 385035) (lf 94561490010123) (lf 385035) (lf 385035)) (node (lf 8781505959783715651750) (lf 918828887084204072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085524113) (lf 105565599039546) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153058410180968632) (lf 891789697939456012) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 954846693886673028) (lf 1008922871206674443) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107357) (lf 123152013983784) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 116561655005256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 7231979443291280621590) (lf 3326235) (lf 3326235))) (node (node (lf 14966579351) (lf 864774699795087384) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 1008900881242652716) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 123153758847072) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342661) (lf 7231979452087373643814) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1351813) (lf 3219847) (lf 1044943972181147718) (lf 1351813)) (node (lf 12550791339) (lf 1116994972639232058) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323595) (lf 102263037575222) (lf 130306155323595) (lf 130306155323595)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931))) (node (node (lf 927837191354318986) (lf 112155286732811) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105564995944592) (lf 136347495333928) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569923) (lf 119859250413626) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 7231862348601457147924) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972893719) (lf 1138788) (lf 5972893719) (lf 5972893719)) (node (lf 105565935583406) (lf 981879282806980652) (lf 105565935583406) (lf 105565935583406)) (node (lf 6241869909) (lf 1117002667207360584) (lf 6241869909) (lf 6241869909)) (node (lf 3522857) (lf 6272640667264605274138) (lf 3522857) (lf 3522857))) (node (node (lf 2885984291) (lf 8265123213309972791320) (lf 2885984291) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 112155286749236) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608643239) (lf 765688910721662988) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211601) (lf 936842186887659562) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13422952580) (lf 864774695634010119) (lf 13422952580) (lf 13422952580)) (node (lf 103915728511141) (lf 1035940074951065676) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 981896874993221686) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 7453178237092054122508) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 119852807667723) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461588500) (lf 102261292744744) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 134154714497172) (lf 7822338327135587500096) (lf 134154714497172) (lf 134154714497172)) (node (lf 3350935) (lf 792714904183635988) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 85772108546072) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595545776) (lf 7822257251347178405932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025195679) (lf 13691027532) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260721) (lf 765702102512386084) (lf 3260721) (lf 3260721))) (node (node (lf 29140078338083) (lf 105563585773608) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933703852103) (lf 954868679756480564) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266164902) (lf 1103509462121775126) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391835) (lf 891817192172601406) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548871) (lf 3506533) (lf 127555697705048) (lf 548871)) (node (lf 88859811120685952419553286) (lf 116558702215220) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1008922871206674484) (lf 1663051) (lf 1663051)) (node (lf 16040960227) (lf 16443179096) (lf 16040960227) (lf 16040960227))) (node (node (lf 112711552868493) (lf 1277963) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 126454307012708) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 8456536118) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 8560081960708442816524) (lf 2039929) (lf 2039929))) (node (node (lf 10182981059645284720658) (lf 12886040640) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 103916399583387) (lf 112156897542184) (lf 103916399583387) (lf 103916399583387)) (node (lf 48933972287513) (lf 126456722931776) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277077) (lf 6272631657866327261206) (lf 3277077) (lf 3277077))) (node (node (lf 516127) (lf 954846689523843096) (lf 516127) (lf 516127)) (node (lf 42336097181763) (lf 918828888695078956) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859683) (lf 1117009264277127252) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 765703202024013862) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3391859) (lf 1044939574134636606) (lf 1597587)) (node (lf 1400875) (lf 1278006) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 8456536116) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941677) (lf 1103509466953613406) (lf 1941677) (lf 1941677))) (node (node (lf 647215) (lf 864785690750451723) (lf 647215) (lf 647215)) (node (lf 35737416605713) (lf 94564711235624) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322190992) (lf 109963645616186) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007725) (lf 8560289126291302236172) (lf 1007725) (lf 1007725))) (node (node (lf 30238650343447) (lf 1008926169741606919) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 819240) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 119860189937736) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277089) (lf 7674728322658879438870) (lf 3277089) (lf 3277089))) (node (node (lf 6510092319) (lf 109961363914776) (lf 6510092319) (lf 6510092319)) (node (lf 117111747289221) (lf 1008900882987483180) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678058756990325784612) (lf 15033417824) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260743) (lf 936839987864404006) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 8781695128555888640080) (lf 13221601413)) (node (lf 26941055131685) (lf 954868684588482624) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 1008911876090232886) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007667) (lf 8559955859918876213260) (lf 1007667) (lf 1007667))) (node (node (lf 5435957261) (lf 6711312391) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 109955995058216) (lf 3557187619) (lf 3557187619)) (node (lf 51132995625029) (lf 9150593969139103825978) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093884496544365527102) (lf 8560027921910960783380) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416393367) (lf 1032203) (lf 12416393367) (lf 12416393367)) (node (lf 105015844126878) (lf 11543150636) (lf 105015844126878) (lf 105015844126878)) (node (lf 6241820749) (lf 8486457149184428113996) (lf 6241820749) (lf 6241820749)) (node (lf 3260715) (lf 101165405241370) (lf 3260715) (lf 3260715))) (node (node (lf 11476967587) (lf 123155503644696) (lf 11476967587) (lf 11476967587)) (node (lf 13490512067) (lf 136347495350324) (lf 13490512067) (lf 13490512067)) (node (lf 135805324288199) (lf 1103472078591655956) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342673) (lf 882806693846089776) (lf 3342673) (lf 3342673)))) (node (node (node (lf 106507) (lf 94568470110252) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 981901277469032532) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 112158642372662) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 8781343810401557757964) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 1138742) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 918839882200645672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967005335) (lf 8486421113790339317824) (lf 14967005335) (lf 14967005335)) (node (lf 3383707) (lf 7674701299961603538964) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 7379472332187444281368) (lf 120409073868947) (lf 120409073868947)) (node (lf 1153027620096901296) (lf 102266124582956) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 14967070879) (lf 136353133035596) (lf 14967070879) (lf 14967070879)) (node (lf 3391797) (lf 7010555471708161441828) (lf 3391797) (lf 3391797))) (node (node (lf 55528088969221) (lf 10469802024) (lf 55528088969221) (lf 55528088969221)) (node (lf 57729796874309) (lf 918844280247222324) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 101166076616740) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539291) (lf 936856486981271620) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 7305793463174249873470) (lf 286739)) (node (lf 126455515504802) (lf 126454307012660) (lf 126455515504802) (lf 126455515504802)) (node (lf 12175256455500754599946) (lf 1117009263874179124) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040681643) (lf 134702925807678) (lf 16040681643) (lf 16040681643))) (node (node (lf 112711552966797) (lf 102258474024971) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 16644276344) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502259728) (lf 16643981366) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988130267224) (lf 1044936278015803404) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 117108525670547) (lf 954873077803057159) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816351084699) (lf 1008922871206674472) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769369) (lf 7822338331533634011208) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 747680007421476886) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 83571339870232) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 8265096202707324796972) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 1008926171754922074) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 882806693175001126) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 891820484265033796) (lf 1409392645)) (node (lf 10994466657705893576714) (lf 900822190525055034) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928551710733) (lf 1032244) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291503) (lf 6051198665889813790732) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433745) (lf 94564711235591) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681342992) (lf 94566456066088) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 112162668904506) (lf 6107603027) (lf 6107603027)) (node (lf 1711434936395595868) (lf 675621313871790100) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10256632915856673923078) (lf 14630871130) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823350956079) (lf 126452293746728) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245001371) (lf 1008916276150272072) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 891795195497594902) (lf 3162407) (lf 3162407))) (node (node (lf 6510092305) (lf 112160387203096) (lf 6510092305) (lf 6510092305)) (node (lf 954873085387358340) (lf 94566456524844) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029942616135) (lf 16643981412) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490121) (lf 7010555475006696325162) (lf 3490121) (lf 3490121)))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1116998271174115392) (lf 26941055082509) (lf 26941055082509)) (node (lf 936861435992506508) (lf 105561572507702) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 111830139851395718072385586) (lf 6493929530858903093260) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187981) (lf 8456142859) (lf 1187981) (lf 1187981)) (node (lf 3691405331) (lf 123151745204264) (lf 3691405331) (lf 3691405331)) (node (lf 51133264076821) (lf 136351925076026) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248821441) (lf 7674593213570546450452) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738740763) (lf 85772107939864) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691421881) (lf 864785690750533676) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701903) (lf 8486484170782192386124) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391789) (lf 8560226083593100328986) (lf 3391789) (lf 3391789))) (node (node (lf 12013854883) (lf 1116976278525476888) (lf 12013854883) (lf 12013854883)) (node (lf 15503794375) (lf 954865381221548084) (lf 15503794375) (lf 15503794375)) (node (lf 127008828350631) (lf 134702523645972) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473749) (lf 8560145030894435418160) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1155211) (lf 10470121526) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486540) (lf 14228357204) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448519) (lf 14227767350) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 8560027917512914272268) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 918836583665713163) (lf 10403111059) (lf 10403111059)) (node (lf 12886417560) (lf 105559827677224) (lf 12886417560) (lf 12886417560)) (node (lf 16577716375) (lf 8265096213702441074752) (lf 16577716375) (lf 16577716375)) (node (lf 3260685) (lf 7674728321559367811092) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539877081226) (lf 8264916047727113371672) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033746499) (lf 864785693166534700) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 9150566961834990714964) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522869) (lf 855785095276511268) (lf 3522869) (lf 3522869))) (node (node (lf 88255274378863047984037892) (lf 94568469397548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101532535098593321030) (lf 109957874253876) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66527500738633) (lf 1103509463061299236) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244383) (lf 1071964475802632260) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 8781532989073698357310) (lf 1138821)) (node (lf 26940786663461) (lf 102265050841142) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221763) (lf 123152013983796) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857723052202) (lf 134703462678598) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 7527046286980775231620) (lf 327687) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 94561624227880) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573321) (lf 7527136375461634375738) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956185273) (lf 8560145011103226118156) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525670533) (lf 981896874993221643) (lf 117108525670533) (lf 117108525670533)) (node (lf 846779546229620890) (lf 116556688949288) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1794139) (lf 112163608428616) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 792716003695263766) (lf 3162395) (lf 3162395))) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 9150539918246993887276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430972003) (lf 136354072559706) (lf 59930430972003) (lf 59930430972003)) (node (lf 3178821) (lf 101166210547750) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 1044942872669519940) (lf 4630683653)) (node (lf 11611234467) (lf 1008908581582143546) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947084) (lf 1008908577555300406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 828743704692031500) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695883) (lf 94566456066059) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 116553870114856) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 954865382295502906) (lf 14295916691) (lf 14295916691)) (node (lf 2007277) (lf 6125057704176870785044) (lf 2007277) (lf 2007277))) (node (node (lf 86871620378770) (lf 123153758814219) (lf 86871620378770) (lf 86871620378770)) (node (lf 96114251522628260181950494) (lf 837764092583641132) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122060489179290) (lf 109959619313736) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309863) (lf 1044917583902081046) (lf 3309863) (lf 3309863))) (node (node (lf 10625756967207314849808) (lf 954846690597830680) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 56629748359235) (lf 1116987274044571692) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798886) (lf 16644030584) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 936849888971980842) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13490135173) (lf 3473791) (lf 13490135173) (lf 13490135173)) (node (lf 97318390292645) (lf 109961632792648) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 13422362678) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 8559964867118130970636) (lf 2007219) (lf 2007219))) (node (node (lf 1712273) (lf 112155286749191) (lf 1712273) (lf 1712273)) (node (lf 29140480991253) (lf 8456159272) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974708232082422267924) (lf 8265042170506912530496) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3227907) (lf 828759098391920660) (lf 3227907) (lf 3227907))) (node (node (lf 87421711769747) (lf 85772108333080) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197744817) (lf 11543167020) (lf 141300197744817) (lf 141300197744817)) (node (lf 12913288357932668928030) (lf 1008918473428697164) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522861) (lf 8560036937906308562980) (lf 3522861) (lf 3522861))) (node (node (lf 8338730055520019054755) (lf 136349643374616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1035930175722176564) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 1103509461987557396) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227993) (lf 936845485422542896) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1155085) (lf 112160655638539) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 14631010394) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 119853479051318) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7010528436916257636364) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 102261292744715) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261784) (lf 954873077803057192) (lf 136352328261784) (lf 136352328261784)) (node (lf 135254830104726) (lf 8265123235300205346880) (lf 135254830104726) (lf 135254830104726)) (node (lf 3211535) (lf 936830092259754004) (lf 3211535) (lf 3211535))) (node (node (lf 86321998758028) (lf 9150359763266782461976) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235326147) (lf 7822320301741961707564) (lf 15235326147) (lf 15235326147)) (node (lf 6510321745) (lf 9150593983432754987092) (lf 6510321745) (lf 6510321745)) (node (lf 3473719) (lf 1044936279626416164) (lf 3473719) (lf 3473719))) (node (node (lf 11074289796) (lf 94568469790764) (lf 11074289796) (lf 11074289796)) (node (lf 128107132035271) (lf 954875276826345524) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282128667113555558440) (lf 101166210834470) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408225) (lf 1071965575314260038) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 1044949475108126800) (lf 155653)) (node (lf 56628540203047) (lf 105563585773620) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 13690830900) (lf 15638012101) (lf 15638012101)) (node (lf 136355080093896) (lf 134703329247300) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112709673787525) (lf 123155772432480) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243499) (lf 15033663584) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 123153758814262) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 7010555458514021908492) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122309) (lf 1008911876090232843) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957909018) (lf 954875276826345512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526963769429) (lf 1035933474257403968) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178773) (lf 8560289130689348747284) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 10200973336) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 900814491930394668) (lf 15235375299) (lf 15235375299)) (node (lf 15101313232) (lf 1035944470984310868) (lf 15101313232) (lf 15101313232)) (node (lf 3506491) (lf 8560226089090658467876) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3342703) (lf 8191291221909447508030) (lf 1335435)) (node (lf 1333122667058085924) (lf 123155772080182) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 8043708269824413548682) (lf 126450683117620) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 1044949471014486096) (lf 7315693613) (lf 7315693613))) (node (node (lf 647179) (lf 94567328546860) (lf 647179) (lf 647179)) (node (lf 1450033) (lf 954857684640038952) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 9150449853951027707962) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1040507) (lf 8781559983183671934988) (lf 1040507) (lf 1040507))) (node (node (lf 954848892909928580) (lf 116554944118791) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559213) (lf 15033172008) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608357357961290) (lf 9150539933640156676168) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178785) (lf 7674701301061115166742) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 7822320290746845429784) (lf 14966841503) (lf 14966841503)) (node (lf 117111747322053) (lf 8486511174787770613804) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930162274341) (lf 126458870415456) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162439) (lf 8560145025396877279270) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1613957) (lf 3375485) (lf 8191291228506517274698) (lf 1613957)) (node (lf 12550758563) (lf 102265051398202) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 900825483422728246) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 7674512144379207122956) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 116553870114823) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 8456142888) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 981886981804605498) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529118) (lf 7305649324896429572116) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972893717) (lf 15435874315) (lf 5972893717) (lf 5972893717)) (node (lf 105565935583390) (lf 1008900880973856812) (lf 105565935583390) (lf 105565935583390)) (node (lf 6241869901) (lf 8043735291414593568844) (lf 6241869901) (lf 6241869901)) (node (lf 3162411) (lf 828753601236353050) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 981868288362102808) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 116553870131252) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726957799) (lf 909804098797781004) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244369) (lf 8191291210914331230250) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13423018116) (lf 1008889885857349639) (lf 13423018116) (lf 13423018116)) (node (lf 97318390243469) (lf 13691486284) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 112156897542198) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 7674539165976971395084) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 123151745204235) (lf 5570207763) (lf 5570207763)) (node (lf 34638307581975) (lf 12482723880) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 8043699256020504772672) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3449251) (lf 936849887495585812) (lf 3449251) (lf 3449251))) (node (node (lf 120409073885339) (lf 774702701744554008) (lf 120409073885339) (lf 120409073885339)) (node (lf 1153027620231151800) (lf 8043618180232095678508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321423) (lf 112158642569292) (lf 15101321423) (lf 15101321423)) (node (lf 3309873) (lf 8191120070829955956772) (lf 3309873) (lf 3309873))) (node (node (lf 29140078370853) (lf 112160655638568) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874311) (lf 981890277923356724) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870067985174806694) (lf 738675009538785306) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 936853188446388286) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155659) (lf 3539301) (lf 130854232637528) (lf 155659)) (node (lf 88859811120685952352403462) (lf 119857237147700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 116554944118836) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906463915) (lf 12349038680) (lf 15906463915) (lf 15906463915))) (node (node (lf 95118293049477) (lf 1278091) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 1278052) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 15435874358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13872496543863466164312) (lf 855785093665898508) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83418980840614172431630340) (lf 1116998270033264704) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911276715) (lf 13690830888) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426865689) (lf 136352327729216) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326229) (lf 6493992586751244533782) (lf 3326229) (lf 3326229))) (node (node (lf 778271) (lf 1008889885857595416) (lf 778271) (lf 778271)) (node (lf 46734143692867) (lf 112161729380396) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913040483) (lf 1008926170010091610) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 828759099599880230) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3424627) (lf 8560289153779092930622) (lf 1597603)) (node (lf 25841543503907) (lf 136349911810102) (lf 25841543503907) (lf 25841543503907)) (node (lf 44535388921869) (lf 15435874356) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 1103512766159634536) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723245044590002182) (lf 954857684640038923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416572945) (lf 1035922479140667432) (lf 35737416572945) (lf 35737416572945)) (node (lf 1008921229322158224) (lf 900822188511789114) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007709) (lf 6051207677487115059220) (lf 1007709) (lf 1007709))) (node (node (lf 84022336846697872777953286) (lf 1008926169741606923) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 136347495727144) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825607806998102042) (lf 1008916274405441608) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326241) (lf 882787996242837526) (lf 3326241) (lf 3326241))) (node (node (lf 4362280977) (lf 9150485864056349065240) (lf 4362280977) (lf 4362280977)) (node (lf 954875284611965122) (lf 1035922479141126188) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 107598678076771388835266596) (lf 1117015861346893920) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293511) (lf 8191291208715307974694) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 1044957166320730200) (lf 11074183301)) (node (lf 26941055131661) (lf 981890282352754752) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 105559827677238) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 8781316788803793485836) (lf 811091) (lf 811091))) (node (node (lf 401425) (lf 6711312395) (lf 401425) (lf 401425)) (node (lf 3557187603) (lf 112155286749224) (lf 3557187603) (lf 3557187603)) (node (lf 51132995624981) (lf 1008908579568877626) (lf 51132995624981) (lf 51132995624981)) (node (lf 115457101795695841518534718) (lf 828753600833699860) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416393365) (lf 1138814) (lf 12416393365) (lf 12416393365)) (node (lf 1581121) (lf 1116987273641361452) (lf 1581121) (lf 1581121)) (node (lf 12839366271999406669900) (lf 116561923440716) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3309867) (lf 1044936278955327514) (lf 3309867) (lf 3309867))) (node (node (lf 12013838499) (lf 9150593950447406153752) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 8456159284) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805324288167) (lf 738671711003901972) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375445) (lf 936849889374634032) (lf 3375445) (lf 3375445)))) (node (node (node (lf 221195) (lf 10469408779) (lf 221195) (lf 221195)) (node (lf 6936768500368374268044) (lf 1008922875233304660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731143) (lf 981901273039798326) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 828752500785184780) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 136348770959414) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 954868679756480552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14161600663) (lf 112163071557696) (lf 14161600663) (lf 14161600663)) (node (lf 3178765) (lf 855765298966937620) (lf 3178765) (lf 3178765))) (node (node (lf 6862900449933387776138) (lf 7527046284777389129752) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 837764097147093036) (lf 1597507) (lf 1597507)) (node (lf 1008928926708908190) (lf 13691240524) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424565) (lf 7231916400593078714404) (lf 3424565) (lf 3424565))) (node (node (lf 55528894341157) (lf 126454307012648) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 954873077803057204) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273498665) (lf 909817292937314340) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293533) (lf 107764488273988) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 7674728344649111994430) (lf 548883)) (node (lf 15436406946) (lf 1278004) (lf 15436406946) (lf 15436406946)) (node (lf 113813212455107) (lf 116556688949300) (lf 113813212455107) (lf 113813212455107)) (node (lf 15235375275) (lf 1103509464806129726) (lf 15235375275) (lf 15235375275))) (node (node (lf 6346382602072256233604) (lf 119852807553035) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 1278078) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632368042000) (lf 1032246) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303956300009) (lf 7453340366678639755276) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 86321931657349) (lf 954873077803057163) (lf 86321931657349) (lf 86321931657349)) (node (lf 855787295844221098) (lf 116554944118824) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426767385) (lf 8043699260418551283784) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277079) (lf 8560036930209727168534) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 7084387477402337886232) (lf 4228112407) (lf 4228112407)) (node (lf 55530236715013) (lf 954857685714108460) (lf 55530236715013) (lf 55530236715013)) (node (lf 15504007331) (lf 14630551642) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 891813892429758502) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 8560181070686570725444) (lf 2483134469)) (node (lf 10994520702000933650442) (lf 918836589034569786) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388872717) (lf 900822184887795766) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493358686254) (lf 6124985642184786214924) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695889) (lf 94564711235595) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681310224) (lf 3624304680) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1745107) (lf 918836587021303866) (lf 1745107) (lf 1745107)) (node (lf 2105589) (lf 6051225691885624573972) (lf 2105589) (lf 2105589))) (node (node (lf 10256632915856606773254) (lf 119855223881739) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216705591) (lf 16643981352) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410684874907) (lf 1035937872303915080) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 936831191771381782) (lf 3211559) (lf 3211559))) (node (node (lf 1297071879068254224) (lf 918817895323631640) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 954875284410613892) (lf 1035922480751755308) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029942616103) (lf 1032292) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 792726998811541546) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 59926672416805) (lf 105563586281536) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062963875027697804) (lf 954873077803057206) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023669) (lf 7305586270103599759372) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 102258474139659) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 6711328808) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 12483280954) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303889002688) (lf 747678907909849108) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10404224882845061103626) (lf 85772107956248) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691421873) (lf 918828887084285996) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701855) (lf 119860458373196) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440941) (lf 1044919782925336602) (lf 3440941) (lf 3440941))) (node (node (lf 15235080355) (lf 83571340247064) (lf 15235080355) (lf 15235080355)) (node (lf 13893165251) (lf 981886979388424244) (lf 13893165251) (lf 13893165251)) (node (lf 135805726941383) (lf 1103489670777962516) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490133) (lf 7674728336952530599984) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1269899) (lf 102265050841095) (lf 1269899) (lf 1269899)) (node (lf 8707709974640019669132) (lf 1117009266290393172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966989007) (lf 1117009263874179126) (lf 14966989007) (lf 14966989007)) (node (lf 2007253) (lf 828753600296828940) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 954865381221548043) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 12885426216) (lf 16644571321) (lf 16644571321)) (node (lf 16577519767) (lf 116561118134336) (lf 16577519767) (lf 16577519767)) (node (lf 3293453) (lf 7674737328758622568468) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 774702705502683160) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 8486367059599694495788) (lf 13356277955) (lf 13356277955)) (node (lf 6510338137) (lf 981901275455766612) (lf 6510338137) (lf 6510338137)) (node (lf 3359031) (lf 882806693040783396) (lf 3359031) (lf 3359031))) (node (node (lf 94569074278532) (lf 918828892453175340) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614661) (lf 13422362676) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500738601) (lf 1044925281758674980) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277151) (lf 936857586492899398) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 7674737351848366751806) (lf 1204357)) (node (lf 57727112241189) (lf 105563585773622) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980291) (lf 1035951066443415604) (lf 13758980291) (lf 13758980291)) (node (lf 129757540335786) (lf 1103509465343000646) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 139275) (lf 327691) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 837764092583575592) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556937) (lf 7822284280641524072506) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315284712) (lf 7674728317161321299980) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 702645114753925252) (lf 1008918473160097799) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 855786745484361882) (lf 1008926169741606952) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52233044189267) (lf 8043735289215570313288) (lf 52233044189267) (lf 52233044189267)) (node (lf 3195163) (lf 936849887629803542) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 837753102030815256) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115941660810297348) (lf 954857687458938924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930162520133) (lf 14630764634) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195205) (lf 999900283486847014) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 8560289157077627813956) (lf 4630814725)) (node (lf 12550774955) (lf 102265051185210) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939107644646129676) (lf 102261292744758) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407076245678) (lf 7010429357724455305228) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 3624304651) (lf 1433759) (lf 1433759)) (node (lf 105564995961004) (lf 119852807651368) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794259) (lf 116560715481146) (lf 1794259) (lf 1794259)) (node (lf 2007229) (lf 6272631656766815633428) (lf 2007229) (lf 2007229))) (node (node (lf 1253401) (lf 126453166162020) (lf 1253401) (lf 1253401)) (node (lf 106115691405487) (lf 864785690750517292) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410617757850) (lf 126457259802696) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326247) (lf 6125057707475405668378) (lf 3326247) (lf 3326247))) (node (node (lf 1297089473536000016) (lf 116558433779736) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 56630151028807) (lf 102258474139700) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214755541699262988326) (lf 134705744666728) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457357) (lf 101166478983210) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13490135185) (lf 3506559) (lf 13490135185) (lf 13490135185)) (node (lf 103915728511147) (lf 954875281658249292) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 1117002666804314166) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 6125012663782550487052) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 112155286749195) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703204) (lf 864793387331960872) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 102762974726246480931749908) (lf 109964048269376) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3252619) (lf 7231916391796985692180) (lf 3252619) (lf 3252619))) (node (node (lf 102815008792731) (lf 1035913686403563544) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557171377) (lf 1116987273641377836) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913288357382577569822) (lf 123158993305676) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178801) (lf 828755800930730020) (lf 3178801) (lf 3178801))) (node (node (lf 1351717) (lf 94568469332008) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 12482723892) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394278) (lf 1103472078725873686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277145) (lf 1044931877553242160) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9887652990688889487364) (lf 116558702215175) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719399) (lf 1117012564825276506) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 14630469686) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 7453250294686092181516) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 12482723851) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 1008916274136809512) (lf 136352328261784) (lf 136352328261784)) (node (lf 135254024700054) (lf 119859653066816) (lf 135254024700054) (lf 135254024700054)) (node (lf 3244303) (lf 8191291198819703324692) (lf 3244303) (lf 3244303))) (node (node (lf 103364630364308) (lf 864774695634239512) (lf 103364630364308) (lf 103364630364308)) (node (lf 13624729795) (lf 8043681230626878980140) (lf 13624729795) (lf 13624729795)) (node (lf 6510288977) (lf 1008922873220038740) (lf 6510288977) (lf 6510288977)) (node (lf 3522871) (lf 855774095059959844) (lf 3522871) (lf 3522871))) (node (node (lf 94569074278532) (lf 1116987276057837612) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399367) (lf 981896874993221684) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915977) (lf 134701315194918) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440993) (lf 936859785516154954) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 1071971072872398928) (lf 548869)) (node (lf 88858040197222780681601030) (lf 109961632350260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638077641) (lf 112158642372660) (lf 15638077641) (lf 15638077641)) (node (lf 136355080093896) (lf 134703463465030) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95118293082253) (lf 10469801995) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 1117015863360159840) (lf 7449468971) (lf 7449468971)) (node (lf 44535523156041) (lf 126450683117622) (lf 44535523156041) (lf 44535523156041)) (node (lf 2040055) (lf 7305703363693911605260) (lf 2040055) (lf 2040055))) (node (node (lf 10182836929063844724740) (lf 105559827677191) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104751532957843482) (lf 981896874993221672) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332287332377) (lf 12885721152) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195157) (lf 8781695095570539806740) (lf 3195157) (lf 3195157))) (node (node (lf 253979) (lf 837753097467379736) (lf 253979) (lf 253979)) (node (lf 8338874188302428700867) (lf 7822338316140471222316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17181712606) (lf 136353669906516) (lf 17181712606) (lf 17181712606)) (node (lf 3522875) (lf 1044925280483475492) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3482023) (lf 8560226103384309628990) (lf 1597579)) (node (lf 1333122667527872550) (lf 10469802038) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1679437) (lf 819252) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 134705073340504) (lf 7315497005) (lf 7315497005))) (node (node (lf 385055) (lf 94561624227851) (lf 385055) (lf 385055)) (node (lf 35737416622125) (lf 981879282806915112) (lf 35737416622125) (lf 35737416622125)) (node (lf 8265082710607389065360) (lf 7822320309438543102010) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007707) (lf 936825694213242892) (lf 1007707) (lf 1007707))) (node (node (lf 954848893111279748) (lf 116554944118795) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12953559197) (lf 123153758814248) (lf 12953559197) (lf 12953559197)) (node (lf 104576584825608357357961242) (lf 954873080621727816) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211553) (lf 855766398478565398) (lf 3211553) (lf 3211553))) (node (node (lf 999903581552459926) (lf 8265042148516679974936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112713432342661) (lf 123156845821996) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076773038304280644) (lf 1035951068054077536) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211591) (lf 882796792335859750) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 1044949469739286608) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 900825489059938368) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 918839882200645686) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007715) (lf 666609716570521612) (lf 1007715) (lf 1007715))) (node (node (lf 139277) (lf 116553870114827) (lf 139277) (lf 139277)) (node (lf 3691421747) (lf 102258474139688) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1008908577824047162) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529086) (lf 7674584206371291693076) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10268893333) (lf 16643981323) (lf 10268893333) (lf 10268893333)) (node (lf 864796144299262110) (lf 94564711301164) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321749) (lf 8265096220299510841420) (lf 6510321749) (lf 6510321749)) (node (lf 3195179) (lf 7453250302382673575962) (lf 3195179) (lf 3195179))) (node (node (lf 3422871587) (lf 119856968712216) (lf 3422871587) (lf 3422871587)) (node (lf 12027736546106338197510) (lf 6711328820) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777095) (lf 134699570364428) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260753) (lf 1044928579018358826) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13423018128) (lf 83569594793991) (lf 13423018128) (lf 13423018128)) (node (lf 103915728511117) (lf 1117004868243882060) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989323) (lf 1035940071326974006) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 693631314334793740) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 6711328779) (lf 1812127763) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 1116994970222805032) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134154714382484) (lf 8265060184905422045248) (lf 134154714382484) (lf 134154714382484)) (node (lf 3514795) (lf 101165002588180) (lf 3514795) (lf 3514795))) (node (node (lf 120407194820755) (lf 10200875032) (lf 120407194820755) (lf 120407194820755)) (node (lf 1153027620231151792) (lf 8264979109117012951084) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321375) (lf 126457528238156) (lf 15101321375) (lf 15101321375)) (node (lf 3326257) (lf 8560054952304818077732) (lf 3326257) (lf 3326257))) (node (node (lf 55528357437477) (lf 116558702215208) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745223) (lf 105559827677236) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 792723702625468452) (lf 1908841) (lf 1908841)) (node (lf 3473755) (lf 104465953390654) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286731) (lf 3359079) (lf 1044957171689521246) (lf 286731)) (node (lf 127005338427555) (lf 123155772080180) (lf 127005338427555) (lf 127005338427555)) (node (lf 12175202411205714526218) (lf 1035944469373550644) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878283) (lf 134705745166440) (lf 16040878283) (lf 16040878283))) (node (node (lf 112710479093893) (lf 136349911965816) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 136349911810148) (lf 11879702699) (lf 11879702699)) (node (lf 12396576851988690042896) (lf 1117019159478976566) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693419988264583272) (lf 936849886958714892) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 86321931657363) (lf 105562445430848) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015911276699) (lf 112158642372648) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769417) (lf 12885934144) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 828752501456273430) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 83569595039768) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 918828890439909420) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806307) (lf 123159932829786) (lf 6778806307) (lf 6778806307)) (node (lf 3375425) (lf 792724799788285990) (lf 3375425) (lf 3375425)))) (node (node (node (lf 873787397950750852) (lf 3539315) (lf 8781695118660283990078) (lf 873787397950750852)) (node (lf 32438747504683) (lf 10470015030) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 126452293746740) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 5534689831825006821388) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 981879282806915083) (lf 1187979) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 11543085096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229187940496) (lf 7822338323837052616762) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958573) (lf 7305586274501646270484) (lf 958573) (lf 958573))) (node (node (lf 10256524826167014998022) (lf 119853479051275) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956091) (lf 8456536104) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066955) (lf 123158724870216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 8560172038198548529174) (lf 3195173) (lf 3195173))) (node (node (lf 6509764625) (lf 900803496814116888) (lf 6509764625) (lf 6509764625)) (node (lf 7822338331541218279556) (lf 11543543852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304034852) (lf 15435874404) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342663) (lf 1044926379995103270) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 1071984262045827160) (lf 13221666949)) (node (lf 59926672416811) (lf 1008911880117026880) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 12885426230) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 6051207673089068548108) (lf 811059) (lf 811059))) (node (node (lf 663569) (lf 425995) (lf 663569) (lf 663569)) (node (lf 3959873587) (lf 116553870131240) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 12483067962) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018081) (lf 7231871355800711905300) (lf 17249018081) (lf 17249018081))) (node (node (lf 101165338640532) (lf 136348771008632) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592305) (lf 94566456131628) (lf 4362592305) (lf 4362592305)) (node (lf 1826911) (lf 9150539935839179931724) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 855768597501820954) (lf 3326251) (lf 3326251))) (node (node (lf 15235063971) (lf 1008889887871205400) (lf 15235063971) (lf 15235063971)) (node (lf 13893181639) (lf 864793387331960884) (lf 13893181639) (lf 13893181639)) (node (lf 128108608413863) (lf 1103475377126588436) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391829) (lf 101166881636400) (lf 3391829) (lf 3391829)))) (node (node (node (lf 352267) (lf 10470121524) (lf 352267) (lf 352267)) (node (lf 8707709976289488486564) (lf 116558702346324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 1008922871206674486) (lf 7449862223) (lf 7449862223)) (node (lf 958549) (lf 7010501415318493364236) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 9329164342) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 981890277923356712) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577716423) (lf 918839885556187200) (lf 16577716423) (lf 16577716423)) (node (lf 3195149) (lf 7305793440084505690132) (lf 3195149) (lf 3195149))) (node (node (lf 8043492070650799079562) (lf 7822194189957278826520) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 7527136367765052981292) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 981901273710936148) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 792723700276658212) (lf 3473717) (lf 3473717))) (node (node (lf 55528894275589) (lf 1277992) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333810761) (lf 981894675969933364) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755017) (lf 1103496268921569316) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162463) (lf 999906881764573252) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548899) (lf 3506535) (lf 882809986475393086) (lf 548899)) (node (lf 15436464295) (lf 136349911810100) (lf 15436464295) (lf 15436464295)) (node (lf 120410416455883) (lf 1008926169741606964) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857723248842) (lf 134703328460868) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 7526974222789667537028) (lf 123151745089547) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 136349911859320) (lf 11745452199) (lf 11745452199)) (node (lf 114912858317001) (lf 136347898544182) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303956299961) (lf 7674701295563557027852) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 117108525703317) (lf 1008916274136809479) (lf 117108525703317) (lf 117108525703317)) (node (lf 855787295844221082) (lf 1035944469373550632) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12691792317210304249880) (lf 8265060189303468556360) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293463) (lf 6494019608349008805910) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 7822257240352062128152) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 8486457131592242069548) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 119855223963738) (lf 1859779) (lf 1859779)) (node (lf 3522881) (lf 909828290939273254) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 936856480538820676) (lf 4630618117)) (node (lf 11745468587) (lf 954865386053599290) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 918836583665713206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538181550126) (lf 6272559594774731063308) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302667) (lf 11543085067) (lf 1302667) (lf 1302667)) (node (lf 106114751783085) (lf 105557411659816) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 8043735281518988918842) (lf 14698586323) (lf 14698586323)) (node (lf 2105581) (lf 7674539170375017906196) (lf 2105581) (lf 2105581))) (node (node (lf 10268893331) (lf 123152013983755) (lf 10268893331) (lf 10268893331)) (node (lf 69823216672815) (lf 1032232) (lf 69823216672815) (lf 69823216672815)) (node (lf 122060489244874) (lf 13422592072) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227943) (lf 8191291199919214952470) (lf 3227943) (lf 3227943))) (node (node (lf 1297089471254298640) (lf 8043735262827291246616) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 954875284611965060) (lf 136350985551916) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 57731273252903) (lf 136354877866086) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 8560081977201117233194) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 11068532859376786292772) (lf 109961632579656) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062962225558880396) (lf 1008916274136809526) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 7674521151578461880332) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 105557411676171) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 126450682740776) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632900) (lf 1116994970625966138) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3187075) (lf 6494019607249497178132) (lf 3187075) (lf 3187075))) (node (node (lf 10404368998033136959498) (lf 837755302798901272) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691389105) (lf 954857684640120876) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451407) (lf 9150566957436944203852) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457325) (lf 828753601907441700) (lf 3457325) (lf 3457325))) (node (node (lf 12013887651) (lf 126454038577176) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 1008908577555300404) (lf 15503777987) (lf 15503777987)) (node (lf 131407143297191) (lf 1103492969312894996) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 882802289893998640) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1400971) (lf 102265050841099) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488437388) (lf 116558702559316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730831) (lf 116556688949302) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 7453232280287582666764) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 981886979388424203) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261784) (lf 105561572507688) (lf 136352328261784) (lf 136352328261784)) (node (lf 135254830104774) (lf 9150539929242110165056) (lf 135254830104774) (lf 135254830104774)) (node (lf 3326221) (lf 891794095985967124) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186381) (lf 8486276976612030644248) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624713411) (lf 105564659515436) (lf 13624713411) (lf 13624713411)) (node (lf 6510338129) (lf 1008922871475208276) (lf 6510338129) (lf 6510338129)) (node (lf 3408183) (lf 936849888569327652) (lf 3408183) (lf 3408183))) (node (node (lf 11544076450) (lf 954857689472204844) (lf 11544076450) (lf 11544076450)) (node (lf 128106595147973) (lf 1117002666804314164) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731139051561) (lf 101166210785318) (lf 57731139051561) (lf 57731139051561)) (node (lf 3318163) (lf 108863999901766) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 891817185730150462) (lf 1335429)) (node (lf 57727649128487) (lf 112160655638582) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698520779) (lf 15033172020) (lf 14698520779) (lf 14698520779)) (node (lf 130857051963562) (lf 134704133767248) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 253969) (lf 1138728) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 864785690750451752) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 8265006138411358617658) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058410315284664) (lf 7453376395475658784780) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7822122132367603810436) (lf 13690830855) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953559227) (lf 1035947767908483112) (lf 12953559227) (lf 12953559227)) (node (lf 52233044189211) (lf 8265096218100487585864) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244315) (lf 101165136805910) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 864774698050256920) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 8265123224305089069100) (lf 112713432342723) (lf 112713432342723)) (node (lf 59930162520101) (lf 1117012562812010586) (lf 59930162520101) (lf 59930162520101)) (node (lf 3227973) (lf 1044936279760633894) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155205) (lf 3539321) (lf 936857580050448454) (lf 1155205)) (node (lf 102816082649251) (lf 1035930179346415674) (lf 102816082649251) (lf 102816082649251)) (node (lf 100344827939109294114897932) (lf 12482723894) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007735) (lf 7231790286609372577804) (lf 1007735) (lf 1007735))) (node (node (lf 1695903) (lf 102258474123275) (lf 1695903) (lf 1695903)) (node (lf 97318457409680) (lf 123151745187880) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 954865384040333370) (lf 1728707) (lf 1728707)) (node (lf 1941693) (lf 6493992585651732906004) (lf 1941693) (lf 1941693))) (node (node (lf 1677910037) (lf 819207) (lf 1677910037) (lf 1677910037)) (node (lf 106115691405471) (lf 918828887084269612) (lf 106115691405471) (lf 106115691405471)) (node (lf 999919527894007962) (lf 136352864600136) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424553) (lf 6272631660065350516762) (lf 3424553) (lf 3424553))) (node (node (lf 1335331) (lf 9150539907251877609496) (lf 1335331) (lf 1335331)) (node (lf 12027628456416746422278) (lf 105557411676212) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407277777123) (lf 1103463281961631756) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490125) (lf 1044936280029069354) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10201727108) (lf 3539327) (lf 10201727108) (lf 10201727108)) (node (lf 97318390292621) (lf 1008918477186793548) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 109959619084342) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 6272586616372495335436) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 116553870131211) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703188) (lf 954865381221548072) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 102762974726248130400518164) (lf 9150485886046581620800) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3260675) (lf 7305703368091958116372) (lf 3260675) (lf 3260675))) (node (node (lf 120407194837147) (lf 10470227992) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197695665) (lf 94566456148012) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321435) (lf 9150593979034708475980) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 7010528450110397169700) (lf 3211569) (lf 3211569))) (node (node (lf 29139809902627) (lf 10469408808) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166964805) (lf 102263037575220) (lf 48933166964805) (lf 48933166964805)) (node (lf 8781695141208057757862) (lf 738672810515529750) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342681) (lf 8560289146082511536176) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9887797105876965343236) (lf 116558702665812) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228259887) (lf 119857237442650) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 123152013983798) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 765688908372852748) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 12483387450) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 109957874253864) (lf 1531963) (lf 1531963)) (node (lf 135254830006422) (lf 123158187999296) (lf 135254830006422) (lf 135254830006422)) (node (lf 3260687) (lf 8560226080294565445652) (lf 3260687) (lf 3260687))) (node (node (lf 103364630364300) (lf 900803493190074392) (lf 103364630364300) (lf 103364630364300)) (node (lf 14161600707) (lf 8265042159511796252716) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517712) (lf 14227898452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359035) (lf 8560145024297365651492) (lf 3359035) (lf 3359035))) (node (node (lf 11544076420) (lf 94568470003756) (lf 11544076420) (lf 11544076420)) (node (lf 15638012103) (lf 1008918473160097844) (lf 15638012103) (lf 15638012103)) (node (lf 136355080093896) (lf 1103509463195516966) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490145) (lf 1044946176573243466) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155655) (lf 3457381) (lf 122058139484248) (lf 155655)) (node (lf 88859811084653856798556166) (lf 112160655638580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249747652) (lf 981901273039798324) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16644907208) (lf 134704134553680) (lf 16644907208) (lf 16644907208))) (node (node (lf 112710479126669) (lf 10470121572) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 123155772325984) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412361) (lf 819254) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023655) (lf 792710506137124876) (lf 2023655) (lf 2023655))) (node (node (lf 10182981044251920580612) (lf 12885426187) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104749883086422042) (lf 1008918473160097832) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526426865737) (lf 105561572802624) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227925) (lf 693636811892932630) (lf 3227925) (lf 3227925))) (node (node (lf 253975) (lf 864774695634255896) (lf 253975) (lf 253975)) (node (lf 1613893) (lf 8265060173910305767468) (lf 1613893) (lf 1613893)) (node (lf 17181712592) (lf 14228111444) (lf 17181712592) (lf 17181712592)) (node (lf 3244351) (lf 828755801064947750) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335443) (lf 3359091) (lf 999903577189843006) (lf 1335443)) (node (lf 1333122667527872548) (lf 126454307012662) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 44535388921925) (lf 136347495727156) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941709) (lf 134705744511064) (lf 1941709) (lf 1941709))) (node (node (lf 647199) (lf 837764092583575563) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 1008900880973791272) (lf 35737416605737) (lf 35737416605737)) (node (lf 941365585509941392) (lf 8265042167208377647162) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007675) (lf 1044912086343942156) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 116556688949259) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 126450683117608) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357895706) (lf 981894676641169480) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244321) (lf 7305793441184017317910) (lf 3244321) (lf 3244321))) (node (node (lf 4362330137) (lf 900803495069286424) (lf 4362330137) (lf 4362330137)) (node (lf 117111478853765) (lf 9150593961442522431532) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076773038304280612) (lf 136354475212896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227975) (lf 891803991590617126) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 8560289163674697580624) (lf 11074117765)) (node (lf 1417261) (lf 918839887569453120) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 954868679756480566) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007699) (lf 8191020978444014092300) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 119852807651339) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 105557411676200) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 123157785346106) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884496544902398014) (lf 738671708655091732) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715094462613) (lf 16644137080) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565935485086) (lf 1035922479140732972) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510321741) (lf 954875277900152908) (lf 6510321741) (lf 6510321741)) (node (lf 3244331) (lf 936849887898239002) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 1008889886126374936) (lf 11208532131) (lf 11208532131)) (node (lf 113812943986883) (lf 442420) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777063) (lf 1103509461450686476) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293521) (lf 8560289142783976652842) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1138699) (lf 10470121512) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 112160656048204) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 13690830902) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 8191048000041778364428) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5570224147) (lf 442379) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 102263037575208) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005383) (lf 918839883811356736) (lf 14967005383) (lf 14967005383)) (node (lf 3547567) (lf 1044936278552674324) (lf 3547567) (lf 3547567))) (node (node (lf 120409073901723) (lf 7084324427007554584600) (lf 120409073901723) (lf 120409073901723)) (node (lf 1153027620231119024) (lf 837764095402262572) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14967070927) (lf 1035940072937799756) (lf 14967070927) (lf 14967070927)) (node (lf 3375413) (lf 828759099465662500) (lf 3375413) (lf 3375413))) (node (node (lf 55528894308389) (lf 123155772080168) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852101) (lf 12885426228) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 134702523777060) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490139) (lf 1044939579503476798) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3408231) (lf 1071984267011932264) (lf 548875)) (node (lf 11678310562) (lf 10469802036) (lf 11678310562) (lf 11678310562)) (node (lf 12175256455500821782538) (lf 14227767348) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040878251) (lf 127555697860712) (lf 16040878251) (lf 16040878251))) (node (node (lf 112711552835717) (lf 10470121598) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 10470015076) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502292496) (lf 126452293746742) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988264583256) (lf 101164465717260) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108257235091) (lf 918844280247222279) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911211163) (lf 981901273039798312) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287234073) (lf 1116998269160849472) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211543) (lf 828753600967917590) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 10200989720) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 8043735273822407524396) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 9150593986731289870426) (lf 1892579) (lf 1892579)) (node (lf 3408193) (lf 855785095410728998) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 3252619) (lf 7674737355146901635140) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 864793393506025530) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132458688525) (lf 16643981364) (lf 51132458688525) (lf 51132458688525)) (node (lf 69826438291535) (lf 5682263784414951669772) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302673) (lf 1008900880973791243) (lf 1302673) (lf 1302673)) (node (lf 11215841098488869093392) (lf 1116987273641295912) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 8265060181606887161914) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 7674521155976508391444) (lf 893021) (lf 893021))) (node (node (lf 10256632912558071889926) (lf 14630469643) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823350956087) (lf 15435874344) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066907) (lf 9150593976835685220424) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227941) (lf 7674737329858134196246) (lf 3227941) (lf 3227941))) (node (node (lf 6510092313) (lf 918817893578801176) (lf 6510092313) (lf 6510092313)) (node (lf 918844288368394372) (lf 1116987273641754668) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 126452293746788) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 828759099868315690) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 12886179904) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697860) (lf 1116998268757737526) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 679987) (lf 6272568601973985820684) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1138740) (lf 5436219409) (lf 5436219409)) (node (lf 3691405347) (lf 119852807667752) (lf 3691405347) (lf 3691405347)) (node (lf 51133264076869) (lf 102263037919290) (lf 51133264076869) (lf 51133264076869)) (node (lf 17249018049) (lf 7305658332095684329492) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 85772107841560) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 837764092583657516) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701915) (lf 954875279644983372) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375405) (lf 936833390794637338) (lf 3375405) (lf 3375405))) (node (node (lf 11476983971) (lf 10201366552) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 918836583665713204) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 1103478675661520916) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424597) (lf 1044936280431722544) (lf 3424597) (lf 3424597)))) (node (node (node (lf 614411) (lf 10469425163) (lf 614411) (lf 614411)) (node (lf 8707655931444491223180) (lf 1035944472997576788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448523) (lf 116554944118838) (lf 14027448523) (lf 14027448523)) (node (lf 958517) (lf 738667310608580620) (lf 958517) (lf 958517))) (node (node (lf 14161191059) (lf 864793387331960843) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184537) (lf 1008911876090232872) (lf 136902151184537) (lf 136902151184537)) (node (lf 14966907031) (lf 8043735284817523802176) (lf 14966907031) (lf 14966907031)) (node (lf 3244301) (lf 7453367392674450538516) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539944263818) (lf 8043555118842196099096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033730115) (lf 8043645201829859950636) (lf 5033730115) (lf 5033730115)) (node (lf 6510338141) (lf 119860995244116) (lf 6510338141) (lf 6510338141)) (node (lf 3506485) (lf 8560081973902582349860) (lf 3506485) (lf 3506485))) (node (node (lf 88253503491431971867082756) (lf 10470015016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527527676485877828) (lf 1008916274136809524) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500754985) (lf 134701180977188) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211615) (lf 1044942878038360132) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 8560172060188781084734) (lf 77978150488493595035746308)) (node (lf 126455515504802) (lf 10470015028) (lf 126455515504802) (lf 126455515504802)) (node (lf 13893214411) (lf 14630469684) (lf 13893214411) (lf 13893214411)) (node (lf 130857723248810) (lf 1103509465208782916) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 7527046280383705464964) (lf 6711214091) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 94561490010152) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 7379562422871689527354) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775456441) (lf 855760900920426508) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117108257235077) (lf 981896874993221639) (lf 117108257235077) (lf 117108257235077)) (node (lf 855787295844155546) (lf 14227767336) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12691900407449987383320) (lf 918844281857867848) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326231) (lf 7674638250666331865110) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 8264979098121896673304) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 116559775957036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 126458467762266) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 936849888703545382) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 8560226106682844512324) (lf 2483200005)) (node (lf 102815948431523) (lf 981886983817871418) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827885064449117683724) (lf 954865381221548086) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911055) (lf 6493920523659648335884) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433739) (lf 1116987274916986924) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 112155286732840) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 8265096210403906191418) (lf 14295916739) (lf 14295916739)) (node (lf 2105533) (lf 693635712381304852) (lf 2105533) (lf 2105533))) (node (node (lf 10671562903) (lf 15033171979) (lf 10671562903) (lf 10671562903)) (node (lf 96111964126363120197550110) (lf 94561624293420) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060489244826) (lf 1117002666804543560) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260711) (lf 8560226081394077073430) (lf 3260711) (lf 3260711))) (node (node (lf 1297089473536049168) (lf 8265096191712208519192) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 1630279) (lf 11543756844) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 15436071014) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 855785095679164458) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10268844165) (lf 3441023) (lf 10268844165) (lf 10268844165)) (node (lf 11068532857727317475340) (lf 13423050824) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062963875027648652) (lf 109957874253878) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007251) (lf 675616915825278988) (lf 2007251) (lf 2007251))) (node (node (lf 1450129) (lf 105562444922934) (lf 1450129) (lf 1450129)) (node (lf 102266595197074) (lf 442408) (lf 102266595197074) (lf 102266595197074)) (node (lf 102762974726248130400632852) (lf 7822320312737077985344) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3195139) (lf 8560054943508725055508) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 981870490875019288) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197744825) (lf 94564711317548) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913153249393756454942) (lf 981896877409255500) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3506477) (lf 747687704002871332) (lf 3506477) (lf 3506477))) (node (node (lf 15235113123) (lf 1035911485635477528) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278210) (lf 102261292744756) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 135805189808295) (lf 134700107235348) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178841) (lf 891809489148756016) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1663115) (lf 105563586388032) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 119857237229658) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1008926169741606966) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 828755799320117260) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 102261292744711) (lf 12013756563) (lf 12013756563)) (node (lf 16644513944) (lf 918844280247222312) (lf 16644513944) (lf 16644513944)) (node (lf 122059885166742) (lf 954868682575216704) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162383) (lf 7674755343157132083220) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 94568200896536) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 864785694911365164) (lf 14161584323) (lf 14161584323)) (node (lf 6510321753) (lf 123159530176596) (lf 6510321753) (lf 6510321753)) (node (lf 3424567) (lf 101166076330020) (lf 3424567) (lf 3424567))) (node (node (lf 94569074278532) (lf 1008900885000749100) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512069) (lf 109959619084340) (lf 13490512069) (lf 13490512069)) (node (lf 66527500509225) (lf 134702523793446) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342687) (lf 1044943977549987910) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 7674755366246876266558) (lf 1597573)) (node (lf 57727649128485) (lf 116558702215222) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698537163) (lf 1117015860944044084) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 1103503968455868496) (lf 1941613) (lf 1941613))) (node (node (lf 647185) (lf 8456044555) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 900814488306286632) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 864793389747929146) (lf 123709085556881) (lf 123709085556881)) (node (lf 1121531563521933496) (lf 7674737324360576057356) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 954848893111279762) (lf 13690830859) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12685107373) (lf 14630469672) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 954873078876897352) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 1044936278686892054) (lf 3277083) (lf 3277083))) (node (node (lf 12819095703) (lf 105563317338136) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 119858310889516) (lf 117111478853827) (lf 117111478853827)) (node (lf 59930430971941) (lf 15033204832) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260741) (lf 1071957877524906022) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1220741) (lf 3187075) (lf 8560226107782356140102) (lf 1220741)) (node (lf 11745452195) (lf 12483526714) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082885) (lf 1116994970222805046) (lf 114912724082885) (lf 114912724082885)) (node (lf 974947) (lf 7305577262904345001996) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 112155286732807) (lf 1695919) (lf 1695919)) (node (lf 105564995960976) (lf 426024) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728659) (lf 8265123232001670463546) (lf 1728659) (lf 1728659)) (node (lf 140753864851644) (lf 828752501322055700) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 48929945346069) (lf 819211) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144299262110) (lf 954857684640104492) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321755) (lf 13422805064) (lf 6510321755) (lf 6510321755)) (node (lf 3457321) (lf 8560027925209495666714) (lf 3457321) (lf 3457321))) (node (node (lf 2617548835) (lf 954846692342661144) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 109955995058228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643271) (lf 1103472078054785036) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178833) (lf 8560172049193664806954) (lf 3178833) (lf 3178833)))) (node (node (node (lf 109961364504708) (lf 10470121479) (lf 109961364504708) (lf 109961364504708)) (node (lf 130303739125901) (lf 112160655835212) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 954875276826345526) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 7010456379322219577356) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 116557561364534) (lf 1543675923) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 1008908577555300392) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 134154714497220) (lf 900825487046672448) (lf 134154714497220) (lf 134154714497220)) (node (lf 3318163) (lf 7674638249566820237332) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 1116978479696379928) (lf 102814874558611) (lf 102814874558611)) (node (lf 869299194305118384) (lf 7084387488397454164012) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025195727) (lf 1008918475173527628) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 7453250307880231714852) (lf 3244337) (lf 3244337))) (node (node (lf 55528088969251) (lf 102265050841128) (lf 55528088969251) (lf 55528088969251)) (node (lf 57729259987013) (lf 918839882200645684) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076843046387410583718) (lf 134700241453078) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359067) (lf 882809992917844030) (lf 3359067) (lf 3359067)))) (node (node (node (lf 81000834017446539126980612) (lf 119857237549146) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 123155772112992) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 15033172022) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 8560054939110678544396) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801122323) (lf 102263037575179) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576050203) (lf 1035937872303685672) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568218308758) (lf 9150593972437638709312) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293455) (lf 8781587009179482718228) (lf 3293455) (lf 3293455))) (node (node (lf 846763051944411276) (lf 954846689523826712) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 109962706092076) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490641) (lf 116556689080404) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 936838888352776228) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 10469425204) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 112156897542196) (lf 128107132035269) (lf 128107132035269)) (node (lf 16644907238) (lf 134701986283568) (lf 16644907238) (lf 16644907238)) (node (lf 3514795) (lf 114361558040656) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p35569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x473e1488348a39b034c8e5c28f0181472605980bf0579471e17186daa38b15b42ac51c381660afa8e0c7bf09191c0638080aa8ab71b042ad51bf815e02ec15e51bd8aea468a8ddd14b078546e637b80aa83fb07f41034829908e20a432851b7865a2b128dac2ff066d46ce1a682b2a36315d42484789903e1e2288ac0ab222a06e28d7c0af01760afa8d6c7110e39449e00b80ab224e1b5a3cec82f0f3946ae0e48270a35303a48b747ad8f161eb28d3c355057d45468a880aaa34b07240f946f98df202aa894c0ab2252054a846c0ab211a122a8d1c0ab0922423684686f6a3430394095422f85fe08ba8cfc29106894676036822ea30b19a48c2519b865a0d3a8ccc8550eff211c3bf51978e221c9a8cac81f0e911d2e3e4878b0de91bce3a587f50de5464e14782bea2b301c4069826322b11b8637087c8a32315ac23e84faa31f0a3c107518d8d1a462e3588833108e21128c4c76d0e7f209439f5187815e44fa347c6690962142c2a0868e8dcb1b943e9510d851e44328c2c6770d19460e42a87e1908e1f828c0c67b0d1a0b9c10e834ea2ff153427c4835906e20d237fc6ff01551f3642387cca17719bc09e82dc8e8719bc16382dc855b1d0c85d82aca1e70d3c3bed0f30ef945f616382daa2f7179c8335179859a0ccc181485190a6214487c51778cd20b1c181877d10a620c4346517588ea03028b9c4810ad545c60cd8348a29f03448a751658cde45928b7c19f0271459616391648e8b08c405591270e8945b641f8742a2d7034402e5169905e1cd2096c05102591b6e02886daa2cf033c055516585b6439c181516390a61df28b0c0bd0691450633782db21ee1a32376d1410dd9457e3a29141a2820aba8aec8410dd9441e88b82aea0d71944358906b104d1b1e88386c6a2b719a488390f88dd31ba442890eaa2b3011c049514780da014c0e1914704621ccc8abc8410e8945560299146a2a70614055807d22a31bdc41f86eaa29f01c401e8092a29b00f401f817ea2971eb4370c0ab0dc21c0237dc6fb01551e9e41787a68e731ce43fa87aaa2931b7c15751478386081a8a2c3710789450e0209094a28321043ae513f807e017289ec07708de030289dd13b015544e689c80aa8e2320bc388513b8e2220bc37d51398dfa42b4095476387f6176236dc0ab0df61b6c3888132856302ac37f82b10dbf1b7c3b15137838e43c2386c83f0e1944d60f38b48a247014489151338536083a898c3fd225f052427d512d831a04aa38dc8410e351e8e41f87a2a25702ac894c71b224f210437c46d58daa449639181b48e631cc441f8722a22b4454391416f80e605ba891c0e5224302ac37d86db0e2204b2389c713103e1cda88fc7250e0b2104382511d87f613d288dc6df0e7107f639c80ab0dbe1bfa0fac1f5003a07f20b8c07302e144660e1820482e303c40b8511781561d6c88ac83f0ded444e057911181620d22887c29b221b071c107510b8cee1b1482d868aa103010c84051098d8a441e42886e91087210c358510581ae0af2881c07302e141761db84fa868719dc82e4341868602ec1a0477b8ce60e8c26f46e78dce1dea873d0e70ef94406339869ca1ff07440e98666a1ab0c9486a50fd8ce217ec34d468f89ae1f4c34786e58dca20ea87dc08708ad43e633b90eaa1b7436c3be50f790661da642387688dc720d43718791069d43d6850802ca1e71ba43c650f1808e07da877c67f0d8d1dce4298772a1db19cc259811509c143ae35186c6a1d32144873c8530ecd428e16e876b8d62428c3b550e587aa0e12871c6690d1d4386162820105cd20ae41586508f9f20dc3e750df81ee199a3c1c7e70ffe1e0a86ec7cb0fbf214c3ef50db90a620c286cc6e30eee0ba286bc8370ed54356043817ca1a7195483750d1852e0912867c627083a113a256c57d106a20dc3fd44a3894602cc25650cd8cfe0cbc17350cb8396072418c50c989de139c07d50c781ae0172862c0ed023542261bd9088a18703a408d50c19ac235a42f38d648d431b3435050bf8236009c0fc50bd855e1cc485dc83f0eb542e618f8318a16f02bc059856aa16b1a1434f50b386461afa858c68707ad42be3d490ad903e1c4a855c3d70b9316fc2e48666a15302e401650a78cd616b4852c6b1100a428e41b8848a143072c0e6866689ef1a1c27b847707ad427e342869aa13b1204060509b8cb6198427c50998d9e1a8284bc6830d3d1fb641f87eca12b1014030509388e612aa848c0d700c1423e2018060a11b20fc3df508b852618ea844c07708ee108a27ec4fd0cba13da2bfc57f0d7d421e36886bea10b13e427b8687210941ee03b837520f5421623883f321070dcc1eb507988e241e2840c0d90802018283fc47107f60f5a83ec0d90802017a83dc43f08de108a83cc3fb095541de358834f108a211c3c750758cf6144434750738c5641ca274c4e9029941ce32b9071864e1afa837c3250d7d41b635887df20d7214c4215069839e0912833c6690d1a169c401c8330eab211c401425584aa1ac43aa88251095419631586bea0c714fc292506181de03e40bd449989321284060505f8cd219dc35185df0bc61794316905d8d1a1b1482dc83120b3214c428505781f205b282ac6690cf61a3a829c4b7097200b2828c6a7059a0cac1804217839e0a5410b504f84020882345c6690d15) (ReplayFast.packedGroup 6 0x6c02e527f88d243ba892c70d224948be01f922ea4fb0524863527b85260ae293cd26b0c3149de3a38711232949d62c585aaa4e30bfc14186f722da49c40088232a4e70d6435f527185fe063c0a9526f867a03028f5c291034647aa936c1a3213949ae31d92698b1e186a933c4b30ef549962bd848aa4c70db41de52618c5209ca92fc5af07ad49760da807d24b745743925259840e00541df5257890248ca84ec29f2139495638386eea4a71c1408351b1819600c48d85251858e0c02927c43300f9425606c9094a363092c8d8524d8e1a487a925c02b03f1492616d87690f1e0d3a923c57b0369491609690ad002d490e23884a4a4830d5c35f523f80560eba002c005077948f62b981b52477465c0965239a17a081a91bc73b0f5a0f0291ac7ff224947063ff91c083e316840f8515f819e457a919c29f0c7548c62698106a45f052c02e522d825a46b40aa522ba14207ea841c47f210548a636e8766a44f010402e5225889a025a911c62904d948860748138a43f0634072812c84df162c833426b84de1af413541f383e6073430d521d8f7e122a90dd0ad0259486631386bea2bf09e48af5217a14a16aa896d1d70e2644b2907c0e5030a1bac37886f70e52054c0d982fd06960cfa8ecc0d50896025a8dcc373076146ce3148270a36301ec3798230a2f31c44096517784f207048afd15f0461459e1bc83770ccd459614f8346a2b70b9c8a9c7730ecd45461fe91fa8ddb031c376807aa28f1cdc8568132a0c7038483151458e720efa885c0e5026543be0c89122855b09e415650bf80d245420fec05303f91b1e35186c6a16b19ec8bb509f818a454a27bc4f709f1418e14191668e6b014c39a422f80da08ba429c45f2361213e13e91b2909b01bc8ec455b88da156a425c46522892126351915a86871a8c1a148478ce242d2420c04b217d20fe0c3920e906f0a048a3482f8d4e4592416c6a722f120ae351910a904b1a8c877452b8d4a14aa293c6a50a4d148e35285228b5319ac2d445ab8cd616aa0a9c06b02a50816029820480ff01a403f423180da08c20aac06b02a9055e0358156878301541e043bf80aa0efa03dc06900f51036037840c877b01541de43c580aa0f121e1c0550785082e029820a840f014c103420980a60822099c051026504be028812e82630144098412b80a204aa205c06f0815103e037840e80fb01a403e408180d2020216fc66f05bd0b7633782dc85c319bc17044d98cda136226ec66d09b9136e33684da89af19b426b42db8cde0b6a119c06d0465104603784108d1b19a434646c38d461b0a180c6a7060114a635285288a4b1a9429248238d4a418a183c6a7060d0c16353830486071a9c18146918cd21a4226ac66d09a91b1635186c48d971a8c36546c98d461b222d6c66b0b59169633585a48b4f19ac2d348218ce2427a40fc8371055204641b88108eef20dc3bb473d906e1cf2402c8371009206e423882c8f73211c3dc4751908e1d4236cc82f0db11f6641787d88e5f20bc3974707905e1c1a3ffc83f23711ece41f881a8f2f20fc3d947958f2e1e523c2c7970f091dc63cb87708eb31e5c3ac47418f2e1d023fec7ff0ff91f9e3ff87e68fa71ffc3e947bd8ffe1ef23d8c7ff0f61204e41288128f7720943dd47af904a1eba403c825100d1b7642986dc901b214c406478b8f16208a3fbc78b0fed1f763c587dc8f931e2c3e447a18f161e823fac7f5104120663fa88188fe7207c3f947db903e1f6a394c81f0e511b5e42086d68f3721043cd472d90821cb2358c84f0d61211642686b0905b2114358482790961ac23f5c8490d61194641686508dbb209c328454b8fd6152a00bc6dd002d1b6636c80168daf1b5c00b51d780a6475a896c0e500a244b28f2c18523c94856068803d00b945f6337917ca4271a0c87e51018d0a4402868c07521a11a8633886a0a12f19c484b50c58096431284cc67121314846027908ea0f3036483c442380ee108a04cc0710131025e0388096848b01d4122506980ea41a234dc6710d35138633984e0812b01c404a409380e2024a272c67309c9137e33984de89c719cc271469f8ce21a7a34ec6710d39415e039905682db01cc0b6416b80e605aa848c0412121450e06c9142855b0ab411851e580d603840a951b58b2a00b28d0c62b04d9459e036818f05fe459c0a9516b807a45aa832c6d1064641928cac18f00a60b8c8d051678e3e08ca88cc56b0f0f12ec29d471fa32a1c7a1b3c28700a6063c8da836722311cd6143818f05fe446419c83678e6a20bc3c3435f86ce1adc1af47b78f161eda863c041218d1c6601f91e48def20fc38c46d5819601bc8b3857b0daa1bda907c0df027a04aa906c2732417034c15f520980e606748f5520787f613ea902c19d09f1480e14782bca403051427d51ff838e07da8fec13709f51bf61e884fa815702ac37e881f0fe6155a83ec04320f947ee0208060a3f30f6424851f788fa178a8fac6fd015545ae0a4916aa2cf116c8b351f387ee13d28f8c0d7003a47be1fe8060a3db036c23880c0a3d7036c23980c0a2a3454403f51e994320cbc51751e788fe13d28f2c14500b9478e14982be8e13207c38451e1869a06ca8efc06d0db5477621284a6a3b7465c0dc51d986e210428ebc2812231475606d91d0a3a71e943dac8410f69474603a828d0181)) (q (ReplayFast.packedGroup 6 0xdc489353b38046083a9d8c49b0b0d4ea603b8071004a006431393a8a75f1f4c26a53ad8c7618729d5c62d0d894ea622a845309360ec29d3c2dd274b1dc441e90e2a74701c403a890d04d54e862d3939f900e1db29cec2c505b91bf634386fca7371fd437f4f698cd20ccc1a1489d913a17cc4a04e83849e09247414e6d8ed645f2445c8eb11152536419876922f923f6736824b1ed123ae192938c911f12c426b487d80ee01cc433487789ae21c616e88698ee21f52433c4b50a7507ce0f9887710d2219a436c777024e0ba2434c021016a04e44349383111921a6177888c90cf21f40f988fd024e02dc056807100ea21c4166886710da223c17487750ed20b6c0ed81e310d20afc135488f8cfe223a2dec5bd0ccd21f647e887d10ee23f44a686cf11d5253605a8021027223b443b894691d723ac199894c91db0bbc9c548d7904e201c2d2487d90fa23b419688d6a72709c405b80ad057d243600c802303f121fe353881a90ef228c0f9887710fd220e33d939a90ef4e4c98481f311fa220c43b887090fb0cac4864877824e19ec16686690d4e01dc03a887d10ee12c42a0832b05d21dd4414881b0b12187c30d488383e623f409388830da216142a688e90cf60b34447833321f2436686c8856a7034e641744883a72607cc47e88712612220a443c7712701220e33d82cd0cd21a9c441887d10da14fc258850320aa20cc3b48829103645f42ce8886a7370ba487193998dce20f29cbd09106d14e4e9c981f310e14e4e0f988fd024e4e4a486c33312194e562558452a72703f44368fb70666223a9c8c2c7214522de2a78524914701dc039878683e723f401080b50272049c0388073116e07cc9c888a30d6e05f29c8c0b5016e01c4039833f271f0c940be4fb78cf60b3416e915305d1228e451890b864a0d8a484c6bd02f9228e45183272719228e47489090cf60b34038807500e60cac7db8e8b05d21dd43bb81790ed21e4407e834f05ba092c45141f3804202d409c88b711fa02dc9c686bd0d6e0c9c192833f03e522de0388073028e05e20f9c07700e2006403a938b11d6242c45b832b1f6e3a2c12781f31ee14e36038807302f94e2e342869c903f207c42b5389816e02b415e5387a63213529c2c755103619142d353838d0a1b3c34e5381907a1a329bfc28f26f54df6024809695f32c4c581838f15f1075e35981d583aa075c333537b838e08429bcd31d064e02529bbc46306e20f148e98410a6eb036c254529386e64a4a9b9c46706e216dc1e253718b6e0f0a9b7c5710ab14db6069825d012d4dae0cd830f02d54da614682bc9a7717c469d53678bda179c69a485190a220c2401c8030d190dfe25e84ed06fe199a9b2d359018201cc18c53638cf61a2a9b0c42b084e38f29afc61d0c4e108a176c6cd0d0a0bc434e42e585ca190c17646f384961bca9aec04b02411bce03d86f323394d6e2ea821082a706340728152a46300e4918535980ea0a5c0605357a1124d563138616a6a7134c28a535181be0394717534f81ee440a9a6c4d3172d44860289120a697037c0c691790e3a054a9a4c04f00594d1e15b83230c560224138534584f207041248230a68711ac2d883bea68302fc0598211267f0074030531f88ee4c7a89dc187227604c299ec19b061e4bd2160c0d3012d0aee16080b105754cee86b8790a6730ccc82a905b21d54cde0488180a66b30bc999cabf0be63092997d32f06d14cc6240908aa65f47ac2c3532d8b16169a995c7fd10b54ca636786be824b03ac0b5411f824a006c08f5327896a1dea992c297068d4c8e25a84dea6430354254531f86f60f5a1dac2df0c9a16aa1d5c3ab003e0ed298ec0d5012d4c6e162877105b54c663e98844a62f12d427053158f9a1d542d2864b09a94c4e2a4839508754c4625a84e2a61f0cb4182530d8c5a1b0a985c2c5065e0ba2984c4b309c14c1e20e92aca60b1e0486b8742a60708ec85c530186520c5297fc41d0a694bf60b18536a5f7153c29352f98fc61f3c26b52f78cee438a97ac29706894bce41990e2a5e318fc2d252ef870e1692976c11909c54bae241857ca5d3058c973c4bb0a6d4b5e2a092d6a5cb045427052e38476185a970d18b0d154b7e11d83128fcb1eec3f24307858e0c1a96ed18b21c54b6e3f192d9906a438a96bc4b10a5145c614b830f22e14b5602987ab0f4e446c37d800d040d4b4e03784670ffd4b4686a8325018201c40be52cf8366496c03d52cd80920252965c04b03f14b268ae87a49097014442590af02654b1e38686eaa58b163c30a4ea3818e10b401a90be9d3b3a8c2db8e9ca58700f404a45678ace4b0625d8534a57f0664078816aa57b18ac22a52bb8a5e415a95cc0b30b1e48ca95bc29105794ad603d925b03694ace06b908f8086423a958c199255f051c09c52ad8976157429a52ab819200d4219807ea55305ac0b780f90a6945de1249176a54f02bc15e51b58b2e46d22e9c5cf0ba6199a952c291068d4a8e05d8138a54348540bc529f86fe0df4333529d8fe6156294dc29106aa4a5294cc47107ad489625984de84cf099c9125159a2b2098c0bd832505814a5e2b684aaa52b036c15f529387ea0f5a948c45f0ffd4a3e0cf80c085730d5415c528d86b61afa945c7c909214a26074814702354a1e0d08138a50b189c30d528381ae48ba940c14922de) (q (ReplayFast.packedGroup 6 0x4dc269dc5e71a75493e064924ea5f700c403d52bb8a7e4bea117c283045d214e0668852909f032c42752b188c621322adc1970ab50d0e3348342a503116ca5c5203833a52c28f7c19d291943c60189474a0eb035c9015069853a4d6a7b1c32f10493d7e0d191649e8b03549bc4deb81e24ac2133c0d504cd370e06b9280907f014441f4dc181ae47ba495c66920e914be0ce852e8b831704a5247bd8d9a4e2a3abc03d27cd1d3e17793828a4f067495d443b852a41a204cc8cd0cde187c037806900da18a445a893f03d6095c3ac87570132370c35840998eae24fc46694d500d201bc30f806d0c5222d40f582570e9e458ca6c88fb0fbe109403587bd1e8a3d7c21d80470a9a02642938163125d1ef63ab893f119a01a4037861f00da18a445a81eb04ae1d3c8b194d911f61d64337824321e237ac3584757927e2334034861f00da18a445a81eb04ae1d64337860b0eae370435847578c1624fc466806900de187c0368629116a07ac12b874f22c6536447d87df0d7a01ac21d854d0a4e24bc2988f3d219643c221dc06f00d2187ca6a806d116a095c3ab87bd0872120c3a7916329b223ec3ac84250cde24ac21d8f6329ba24bc35286b09ec701b404c80470aea3d8aa6fc1630a71537635e94db82c614dc3328318a9b301ac036830692571ad42c0492189021d4e14c80c08877535430f806f00d201b431488af126a07ac12b87530e9e1d5c86b87df0f7a10ec1c38395124224ac27180fd05c124ae035806f095e12d4294892aa9af058ca5f54d58c4e247aa69c5eb03ca188c99654d1851e0852085c4d30215533e013801b03f15336074801b0052532e98483b0a993071c109535fa6be185a1e0c36d0781531e24081a30ad54fbe0e193eea98b012c09154c381ae0afa57bc39507222bda699cd3726ce34ca297c0f90a5d4276068909ca9831c4c09852c3807a10149f34205837e0a1c10249f581a24b0a08ec03f01d2051408e49f393e627e41ca89f4a97f12d429b4125833a0492a5ec66722ce52ee2c9802ca9730dbc213840aa96f0d241a3831d0631500e2e29402a96b0364202805ea96703e42999102a96311e4298856aa95f03c48b754ad8c4e165420d8614a95752aca5689f103ce27e2a56c1e303ca283aa55c9db13d207ac4ee52af81d24abaa54c6870bb1529e11d826ca94b196c32a866121fe0a3c10854a38092024aa50c3e7086600d4064845d06da502c3d287a70f361f0c1cb85050915452e03580550322452ca0552ab86da117495586ef0f4e0ef2a4fc0430806017aa4ec6210b49526e33c858b27b61a32835c2c520d552663109066a80f16dca0354978a8212c426a54958d86416c871549380624972a08c1bf2821524607e9308a91f06040b6548d8a6205b2a43c187290d4b3e06292cea91701a40378e74a9131b342c3548781964482a42c1872907037c0965481832a04b2a3fc43f20f651f698b83aca8f74c241d6547984a201eaa3bc32102f545e606f9178a8eb031403e54738e0e1c72a38c42d00f951be01880c524a951b634384fe80ff094403f546b90721a42946c5570fee1c5a370c27b220d0d761ae928c891f1b8424754698fee155aa33c6e50d2151963b882e0a8c7199432f84fea8c31a3487b82dca8bf1b442c2545d838607f2a2dc62303d60b84a2cd39f0b59515e31384a6a2ab0a048aa545590a24612a29c251220d51461ad9294a8230864a08544fa44a048aa26c32703f5512e0a0818703715126443939ca88f150444753a5a74a1d0aa22c8330ed24e72a21c7a90f4e42b437d800b025951063b6873f044550fe330865b09f5427e035909ea87b162c2d245e18ed20b822eec5e10cb61772a1dc6770d8550e620e8614a2770b8c143913aa86f18ac0488456a86b0cb487c543386e2102a891c18d224550c6419942f8ed20b6aa16c1e722f950ae0f586230b59495603e9255020d506e190941aa773188c9dc54298a7e1b1a964d2c900f9509e08084dca4930b149245229a4520b6aa12d39f05b5508e25984faa28f451c1055421865e2094a0fc34f283b1e5442e5337864e4cdaa0dc16302f550664348742a82f07f400a83c4a82b0174a09c01d041d504613d81fca81f03dc076817aa81b0c3416b540b86da0f741de5409837e501e1448206a80b00f4068805ea80711fc1eb54018b1e18729ffc6370b1e17629fec44527f70dd4211452f8a5e440a9fcd0ff041d4fde19086be82af14840ab46f384f21bca885c18d22154fd602881950dfd0e0e25e83830ccd4fce0568375009a00b29f8c53121114fbe140820aa7db064c09953eb882a159a9f4c18d01ca04f491653e781a201829f2c2310e9a4f8e3c58632a7374e6c31953e1893216029efc32702fa06040759102a7bb053c1814959941e25640808a6ca7b720cc3aa85a4a7b30c7435f53d38c424f4a859c6d121654f5e01f806289b312dc1d743b587220ed426c864b0c9e16ac9cf82dc876b1f443ea88070ee20ed29eac64d05bd21de320864310ed4f4e1c785f10b494f4633b868aa79f192c26685aaa79b05f40bd8045012d4f2e20e8454a79314fc2a78522a78f0c9c315809104e149a603b807524d139b63378e6ca78b08047ce53c38d9e20829e0c3d10bbd4efe3f590d705b54ef67de8e9104963f3a9ddc2511ced4ee60f285aca76f01dc0398538a76b) (ReplayFast.packedGroup 6 0x1254a9753bf83d64efab1dc1632c7558f61c3922490cf058c433563b896a56fc29d4b6f8202587a576cb6f03ca2bb28c8d19109f158e614e93f8ac6f438c82d86c4ac6b143c69144398aea10e2a52c669294958ce38287a48f9f1f8c3e79496a1330bbc84c48ed8d9e140428288ed135158c62448d20ac5f01240bf532586324c9418a562d8a7e35bab15c2a9054a47d2b12d6251aed58a61539420ac4f151c2a28bf8ac4b15246ad56239036215436456218a8e352a9e0c6872781587e16290a2ab13142cac4561d87a252a2b0dc2c505d158661c69496895b12b48715617803a00ac1d656158c824e1a45bc4b1116d34be69789aaac27140c283850b13495846a4b8c169a5f14142848d2eac1f35ec2868d24ac1b35ec28889beac171a1c2b584e70902178aa3ccc810a02316a6c7c2c50cf60b9a67cc5450a82363a66bccd719e13046153834e97eb33e45fa8c1f0a02304267cccf928f214345f54cf997de141c6044cd78a1a335a4e5cc6d0a0e31524dec5450a8233e24d5c9cb135614044de539580e201dc05680b92729582603995f8ac0f41142ba904aac0b57d4189423d83b208f406056038a7e35c2b00c6772bff19ec33c8c8eabfb14344be549b8cd2526aafdc5470a7e2feaafcc315062e01d4afa55f780e601d418b50238ae615ec8115027a04215d481355f585a60b5401655f380e601c40bf55f181a20602af7c34d1ed9428e33790a2abdb0c4c3078666abd7041c88f81b4abd3499c255541fa83e1b12af3c1e305b5579614e85de8a53053c29455e383c655aaa5ec02d05a652f2af0d1852bbf419c419864d285d577632194248127011404955db822a1392aecd39f2659575e31195d0abab07ac0f38aa6aba7435c9ea55d183d6569aae7c1eb03ce2abaae6cbfd0a863052ae5c08d0752115aae4c66925b9571e244857cab8b07ac55252e18cd24b82817c3ed07d60f9481755c38cc60c4aae0c5f313dd56fe25a84df262e56f61ba95bb809a0ebaadcc0fd273956de0f18b20ab6b4e8417055b381965042ad8c32f20aa20c42b79059104956be53f854714bd291e2a38a46ab5b03f427055ab950e151c53355a9941a151c5035301a1f2053c98055a78cde4c6aad2c32f20ed568e1539076ab4335cc2a18d4eab3f31ac29f8c6cab3b2e3c29f8b90ab3719bc40d46e38dc61a32accc1eb24930cbc92453af8c46206a404d3af10112a760f581e71539565e1c084f4ab2b1fd43d555938202135aac8c621072a4e1aac7c501072213526abc5410a92355a979c2c510524bcaac6c3952629562e2a08545182936462a085451b2156260808876ab0f140c63e55858ca619542ec537182da0d1c18b487181ae4dc226ec87109b9560e16294ab05b5206640c87aaaabf557c404558183ce2ac2abfc01d231d45ee2c5867922f555f616286810db955ee2818c1aaaf34e7c17055538d4619dcaa955778a66199a9c3c66d270d55d60f59431a8624152ab9c50720a955c634383d109e9556633c9558aadf140caa9556d83d655ae16282daa9b70c84a6d5465a8ca1ac298dd31b0d6155a63b882deaacf297452d854714d529762a4854514b955960238094aac3202440587710fa6558416f5563854609b2a53c50310ef21dca5355618c9e136aaafc7d309b9535698a94d4a1ef43dc345555d83b60b6aaadc1e7265955662f3868caaaf1dbc3b887d30d62191c26d55558c4251d2aa9c66f25b94c6698c84dcaaa30c4c0cd816caa9f42942d35431858a50c2aa6c6870ccd552e23784aa964f17dc2f68b26aa9301dc82984df09c20dd4088802caa8f17c45f94d2baa8e34ac28989c6aa8f143428889a6aa8b02f41a355438c8243aa976c3a925d94b663c0867725b155061919328aa7f03ac08d553d8cd219ac613553b83360d12a9cc0d900c154de0a78306aa6b00a400f8120aa67053c0be5531858a0b7aa97c49d018154b608082dcaa5719c436686beaa5312f4016468f82021a3aa93c67f065e1b12a92c0fd029e05faa91c63f0d15548634384f4aa3f1a1c2f150e7a1ce49429c8c6a70cde4e42a8ec4db2a371f4c40455198e8643dc8c2506da0da4b5a96dc6770a064b6ca8254e7a9ce215aa8bc5030a0e34b2a8ad0e90d89544e0cc80f102d9529e87188330ed21f34a5354e38d46538aa88c8330d21437686e84daaa1f4c6426d550d8d0a13d2a85c76705b554261778362aa0f04044b0550589624f22a81c02d05aa540625f8666a9ff0ca4a2a54fda62a20caa7dc5f128a953e606791c0a9ef007c0fc54f5856e09d2994c671265153ce18390e722f953c642890e2a9df013c22b54ed893a53ae1d28456a88b511482a54e98faa1dc49ce54e7906a4612a72c6690cda3042a71c81b10664612a70c32d105d5376351881b29ab20cc9e854b990661a2aa58c4dd10d20b824a8c1af12a152362bd948ca94f135c32782dca94b1a8c33b92dca937462c34854938cee19ec5e5548d8aea3892a3cc5010a062fd299cc67f26714ad606292b4a47b062c91e515981a64562156c06d055942d635390b4821700e4085514b88d2452aa3ac5e72935505606594789d070314a4946f3818e1bca47ece8311f94f162f793c4a7cf033c159536f88be4dba425c195109546c613c91b0a13b01c484e53798c52529a03fc03300fd4dc6147941482af06440ab535b88d6)))) (q (q (ReplayFast.packedGroup 6 0xb1c1815727859a0b9ab92c14f10594296852949cae470b3419582e6a5bf0c7c96f5721a5c608ecae152e38c524b8aa84c6cf2a1150560189414a7cf09fc9f35485827a521295ec091257942760d1909ca6f30c7c9bc407f818e01fa9e5c62727955c7e3668584a5f7031497d4cc38d46330aa9ec66f2a7941ae337906aa30319a48c0513b80a644ea89cc051227143be03590eea8870144a215255806249528a2c5b7228a501a891c06b22455c7602090f4a75f19ac9d7532b8afa4cac87553198cda4c629c2c66b27095c6e15b82b501815c662a187eaae2f00fc02f485190a24f42b8ac54f10495c4e12c8364a9eb0214a7a57118086018ab87c6170876178ab86c07300ee14eab85d31f2532113ab84c4fb270213e232ec65d0cbe03eab83c08708a5582619080b5016e0d1cb0456fdabea00b4086815f097e5bf2afdc0d1012d5736afd95ccade302bcb785705864a06024c2c32d13095c0e29a853b0ace33d60ce80c09397272c67a5701a5ea066c0be4d0f830205f4075935c992b325468756ff805a057cafc56fd826a03eab7dc15f01f5541608a858502f214bc27047cf8f9e5412a8ac32d2a2a45f2b7cc55d25cd5bde7bc8e91049e3ef2b7ac2c72dd95bce08a9316a017078c805550184920d3a9ddc55d0b09330e35286a719854bb632190ea9fe312cc9764fed8d0e54027ddc07300ea0c627d7c6b7030135761968c109a9b35746bc85471a9935762a285491ab93d6e7d793bb1eb53ec67dd8fcd04963a3a7aecfdf1fda1b047f848fd91fa3ec473c82511eb95bc6881817cadc701dcb714fb383460c527b0cf611f663a1c1278f6c9ec33d8412482511cf93d86737824b1ec15bbe197832d169d5bb61968302ad6f0584b5b56eba23214e2b74c28d0526185ab73cf771d1e09447e6524f806a493ab72c19901e204e2b71c3750059329e211847909f932966528ca70a0e32da652c5031949537633494dcadc304b400587fe932b140c4ca4c538702108a4e5c9cb0a1a314a646d0eb104a323228fc77f1052147c18154e58cde5392b65c29b04214e0623e83d6a36f05640bd51538cfe4c2a64accd506563252805cc11267645f2803cfe5200e1b048054c5baad6454c9854c5582ba14da629cc5318aa140c62d4c4f8cee4e0497b4c33ad96313a57ac32d18652b9e56c8ae706562bd256dc1e329e52b1e56d91b7158d08860f18220994b14346524d7b83c645f26b9cd731af55b7e0d184fcadbb3f347bb82491f752de65be850316f14b76334960125b9476602491d897032e045d3850117315b6e82690290d82412ab1bc47309492b6e197833315b558d614e8210934758d44d185111a3958d628585031349525633b96369a5f3f1481482ff1ea5328e33b9494989f328c1998c4e935734bc4d596351af15b6619690eb23320c12b6bc15d02f55b561799008ac1f414c016811109c135062a694e69a633504698960e834b04dc0d254798122114a67ad47918e533762818c3699af335c66e8cf50a0233fa66bccd70a0e140c66c4d419a8236242808daa9a63141c2818d30991b19f464656d39fca0d347e656d1865a0c024cdc32b13355b3e16b9166ad9b01340904c4799360ccc62356cb865e0cb461f56c982ba14eab63c77710ad5b1607680ef0ccd5b0e25e8384ad830b1c1628c38ad7f25348c25645ac8a549ab12c20121995886b1285452c415af6649832b19a55aee075817cad631224b5856b9810a05f29efc0c1010a4f7ab5bc4c30a6d5ad62838c12ad67300c2448bf2ad630e342809034a9cf539ca1d516da2da1c8ab57c5650b0549be19d926ead5b18a485955a1864e021415b82709aaf355cad056aba1ba1492b54c1eb2b695a9e2f88c5897d725fc2898beaad4b17cc5564969ad4a141c2858968ad4b2de4289896c8883110435f56a38d8e5a862a68584ad3f0b6426d569d8d0e176aa2cd45905b55a6e27d928709e95a6633b867b19255a5e2f38c2aad2b181c80455e183d65782b49c1630a755a4605880af068d5a3e2f48db4ad1b17c42f98b00ad1715042a48c60ad1315347b156878766101ab42cd6f0a86352ab41c32f069d5a062f98af2acff1574974567d976a07ac617567b8da2161a328c1eb0cd619fcad3956d2c8e0b143b8851b0ca159e62a08b9eacef4be429250fd8d061b3487e4d718d9a4ec26aacd550a82150c6a64d559ae215246aa5675871e17d49dc4497893e125c06056738a0635f2b37c2c52cdd59c62a08c76a1cb0e84872566facde13829dfc66b277d59be07e90a2abbb57742d3566d8d0e199ca5dc591297559ae1d084e2acd312c4980c83310621f8482c93010a49599e2818c0ea9e319dca78546ba8d6169a587c545161d59962f98b34acc70f442035661897a1644aa6565f8a8a153c45b9183104959763a5848aacb7198ca54546b900e51aab2cc51113754bce33d92f290d321a426d5657872a0e4468c5655872a0e4468a522987a217726c8c2c5245135ee6c88d7aaca72c1c2a18b1aaca302340c0552d858a54b2ac0c1eb2b01593e33686c6ab8b079cae24d738a8a14fc6b9564d829e05eaac0d5811699592e3208822ac931514ace56479ec65916874956aac8719fc363475983d650ac12b8759101558b62a2962c9adb151429f8d6c8b7308042dc5641828e05eab1fc3a32bb554be1e684fc892b) (ReplayFast.packedGroup 6 0x17641ec84050a2a38343eb81490e1a52146f0443d828610f24a7c6731aea2c440f38c08887b10f433889d8887b260c339843d13751f96b8d8364887b141c4d485031392134426384d3134e176432c86bb2fee15342ae843d129e25844ab97e3230a4c044aa443d8bb2134cbfb855d0a9a134426389a701fa1aec35993b10b0e0604bdd89c51362120c03c814f0c4210f43f28524934f176407e86bb0ce625644dc84d3098e13442838503134e271c4e9918510661f84bfb854d0aba270cb268524afef194c359865709ea5fdc2c058058886035423784a6afb3188cbec5803876e13d29f0c6b327c20302c00c1bf2fff09ec10357fda2ba43c2bfdc7a30f31387e2b9857b1c3d5fe622283b2a59b112c96657f787e60fe470b52c981925d1c21592c8afeb064ca4157f38b16235abf8c6b32fdb15942c257eb8d66068c2c257e9808646e2af9c67323714f862b193e09a6f1acc2c285870aca126249dc93b0a1634dc4e755e594e6040450a4d379276179c69b53b38a06142c4e44d378a16275252accc51b4124ee3398d7d0bce3602446c0fd0d7619c4af9888c8bb35fa449d8a550a0e142c4f689651a6e179433885d91e7d34deb468afc94ab24ec3388b328bb303f432a86530d76195c1e884fb09ea17642ef813714a924eebf48671127617cc69b93350202276269bc5f30bea34dc2f286550ca619c432b8f3f07a213ec27a85d90bbe016c09b8481053a4eca69bc6711a7924eebf486711276141c6d8493b8bca03f432a86530d7619c432b893b1a6e2a34af284fb09ea0684bf785d90bbe2956240829d2be24eca49dd7e901fa1aec28185ef1276579452a8757030157961e897ee927734d432b865309ea13ec0d085e50caa5facbf6847312765794bf7c6711e7d24ee32a8653276603042ef893aafdb12846cf57eb8d66161c6cf57e98ce65fa46be86710ce617cc6c257e98ce62c5ab9fc0392e7d445e0679116afcf5a74a8f83d10c0d5f962c78616afc7079cb5f45b98d0216e28c4cf9d1e3e0b8c7f34221a3120882af6c3110a4e57b2bf0c0eb23dd558e1959051069e08a4ab157df8ce641c2beed6c500595f6e29d81250a695f660f595dcafaf4c54a5c57d5afa2178abe9c23721715796af285d8a47f007491f57d185364fe2be7c3d10bb15c9e0f395dca9bf1074a6f5399866619ec2f7972727324612a6ac38d0a9218842f894d49f6706747d957cd8976314ab93c2012e4d0b2616482dc836f15d40db57cb8056008c00e83212c09578633b86232bc15f2633986beaf8f153ca1d55eb81be061caf555fb807a57ea5b3c04726392a6e5b38b3903ce2a6a7eec5ff1e7e3f72be2c4b32612137c0269288af874c2402684deaf830ccc1668300aaef55dc18c50bd84a2031c85e57bf8ebe0ababdec0eb01de14dabddc6bb02f55ee61438208af6f093c2168b8aaf6b06240668700a1e7414419590f2af635ec47bc8fcf04323e72bd8d7b1043e086c7c557b19ece08747aa564b8a9e41643ef964b0d855eb61c7949c9e0b16d42db8f04a0c7007c0304f7d9c7a38cc71f846b037e0db41ee91449e7f5ebcbd64ec99e7e3b247ac8f651efa070c83157adaf5a2cca557cb2b158207ac5574c2783c6079461357afaf5e5ec459457b3af662f140f18b56af67079c0f28b36af63179c59757af8bde17cc6d6522b808248aabd6cdb10bd636d292dc5f51b6106ee06290f124b606ea9d9d3b301815eae013811aaf5317cc4f657a7ad8a046abd2d0a125955e8e0728154847f18e411f8616a50f051c94357a187b25d1abcfc1d504895e760cd830f25515e6e23c93faaf33073c2e38210af2f1a24303579585c604c2bc9c58f0ccd5e4605780bd094d5b3e00d96ce86070b34181578f833a05aabc6c6df109d4f9e036806b1cb9445e13f911727cd5b3e01483aea3b700ac01496ce8257061c8ed812aaf1704f471c57898f421bd2bc3c04103f15e1619386292a55491e06c840509561d5c251846f08a9409e0669246a047408c8135783839e0a54107518781d2461c09c578181620172951d74f042a03d4951519381ae464a861c03f21855dfe01f8120aefb036c1fd8060aef74b541df9779801e00540fe57778526470c845526587c24992acad5950c655dd623684610af95dce028805305d55dc620e853aabbf0a7410a55ddabbe18fcaee55dfabbe1a32137c67904dd4bce33792f2aedf116c246576dad8a0482bb5c6cd10415da609a84faaecf16441ea85de903f207c875576588f2108abb1c6650cbe13e24b6d76312e2140c4b64ba797322e9c2828978aec714442858b90aec3155c0aa871b0fdd5d7e3139328998b33141998c7caebb414c26f575b884214d2bacc4bf09f54c862219320aeaf1b3434d512980d60004001912898b719fc62d57558b6e16cc7fb50d98cfe4364412575389da139c0ea575182e605b2ba7d0ff04251a8635084aaae9b11a4a05574b88ba502aba4c075052a0302ba3c46306e20ef2ba2c0e1030a0552ba1c0f123dd5d060ca8132ae7f0db41ee973d89a60e5a41fd0f1258e20fab9dc0d508de110c04a801f08455ce62c792e2ae6f4c14181573582c6199418a54a78a8a529a874d0e90e85470623081b123815cce1959728a7bb0b349ee57318a8e206ab97c32106295cb623581bf22895cae204861481cf039c06f84d6ae53)) (q (ReplayFast.packedGroup 6 0x39147218e39029238b42bd8051030e464c0668e4902760d2c84c81b90e460d54066806d1c760a0c79f85d50ffe1184725588b8046071c7188f0b039e007403083fd1c920fdcc13988923960fec7218e450af65abc59058899c6a38c471b826b04926222785c1cf1c6a076c05980d901ae38dc13582491e160ff41fb8e49304e622610f8aa89e17073c71a82491c8a390c2bd802b1b7a0f5c78585cd0b06392410f8aa6b10f10140325885819e1242c41c3e11c8962062d78212a82711ac1e14819a82601822fcc5b11c7a609c1ef9343103217e2abfd57f00c14f9614293e4b0ff0dc41b78e3f1c7a61e61fb9838a8bb01b4a2e481d81b220741ec91fa903b0a2423585b730fa61e440e8632b0fb087410c8e491c6261ec8a18e42b0f716dc23580cf1c8a61641f0986bb0d61f0ac3cc5b708d61e9c8b483bf002a501ac3bc0cb03164e6ac3ac219049220daa2bc1a308e603649ac829f24da01dc44e8e49080a515c93553e3830e61ba9cdc5b3043a09ec9cd800d040e4f8c39d539b84f6014c9cd58739c5a61c62778e46b0df13bc716586d86420602c33d8671c7161ae3d383c2a96b067c8d68139003639141f083e51c8652d47245867830a619c717586985fa4672c33c1492dc9370e6e18e49043638c493e8e389b87608c1fe8dc31c7d608e06b9613a35a01926e1d2b31c7a035c036828900a616dc235836d1c72370c0a48e3b00ca0f6420283bf3046390aaf3c01f212946b60a48e38a21716dc1b6846b078907be0e0824903de467498297288b87442c8d681528b7b170c2de49b787ea500a4d5cc112676579a4d1c9ab1346584c289850d136d6196311862117195bbe28585111ae92dde6448d070656333a5afcb5f18960ccc64f4b5f865e0cb461d4b51adde2d445af833316ed5bbeb778b5d06562daa785c4e709da43fa4cdc985133626824c2c985132132566198c949ca341546444cdd986639441968c39065e3372728cc470a0631241998c9c9c9b2ee45d485031735261e18f8986974f2e9c12782491ca12e9e726824b1e1525b64b68ba689e713cc3335863a6c23bc2c30d8611dee10b472158618866109c720585f819645dac2ec36d2685616e38c984db09a3822c2cc45d0af60f842485857803e0f5a89cc0df227161560c38130b0a701140915851884e5dbcc27c7c10f6a1032bfcc3752ff15dbe213976eb09b00dc6e857cf8caa194cbe7474b8e9612329bfc21726fe09cac25c67105e63832c24d121288642e600983bc930f42e40cd8312930b26144c35507aa0e285ac23c6630c1e52dac22c1db26f14be625892f90a4530e6196832f1871610e2b596eb0181610607b816aae2f0364b8b583f8b42347a57ac32f15e933de63a8cbd065633da55acab5153a2bc2c1ec6a30d4e32aac1dc0d73073010c030503d87d240f2c1ac0d700c94dc600e802b07613646259954c928f19ec6c8489d913a251a86dd05521b641424a3d371128d5bae05c80b500ee01ccb755371817202dc03b80750bca4dc441086b50c761862c19c2f1108d4dc69b885e5104260c635b938ca6e360d405c8683306202dc05a8077004201d401180730bca1a6cc1986b70f0e44649b8820f03e6426c2ed583780e201d435a86b704e560d62f293c2b0671a0c05c80b700ee01d434d86b524d53af6127824b1d7960c62f2976b128d60be18e8fbab05b18a493450718c5641c2c15c07700ea50029dac463276960a63d39746b04f38c42d08e3ca75b02e405b807700ea4eb2c12c7a7077d608e3d697b4b04301d4039981f863a0c5ac0ed44105bd606e51c854514695e3e01484c10a765e3c29a5819863e0974148831903360302c0bca730a8a2a12c0ac6af2e4f17ccb9347e5864e1f92c09ca370a8228d2c08c115266d105631582b52e36125c20a8452b01f151c51c580d84760c7c9bc980b84e6034c04a58098622199a2e0c2170b82185ac03c6b30b0d5fde14f8616af7711ec91955d5882e1852adbd697184950bebc197e6a6030ff427d5255a85e19342d4524b8c425772097c0df025d07160df81c505b5481e54781e713dd37b633d88872ad5378655e8c1903ca2d0a6edc04f24960ec22ecc5bb0bb20b926dfd5d52b6e2e824a7c64d05b517663738816887b0d941794037887a04ec2ec803709a6253c7068e17029242046f08e21290a061c3888727204d255e1fb84fa929f10f401b84d30ca6195c4b083fd080644bc7014037806e255c4a7843d0bb215ec6df81491c1a381c20289609b7f253c2bd843d02761764329865709f613e46df875712c2371c7108de1018a0364b1b80df084a49526dfc3fd07f638824b0c6710c0d255e21e813b0bb2255c6f88de70292376c06f94850e1e1c5c38287dd12c21d5c6df8031020d25861ec84050a2a15ec6f64957887a04ec2ec86530cae270c1ec89571c1a05246f094850e2e1f7428a857b240e38824abc9c3008207e40e481f52286255c4b049c3808207e40e481f50d761ae43ab909104e1258621e813b07b2100c4b081491c06381c702857b08ba1454a0589a78f461f5a4b0c6530cae13ea4abc6bb0d720ff46e0875704e100de359856d0b0e00dc06c843d0276255c8fd875700c2379c6df802f02920314af58dda806f1acc2c3856d087a1764338803712ae1d5c303813b1c1a371c0a480c52bd637824abc43d0276) (q (ReplayFast.packedGroup 6 0x15a42ab8e46a4c30ae4b6f8e32a32b002c7218e4130c20dbcc27848aa0cb0c6c71f800b1c860ae471980bd015e0f5c98f801f06e60df4720845100be01bc9b0813b026e38b489d8e3b0336068c717853d1c8e148468949a580da01bc71a86111c810c6e832831a87830f6c931431b8016390c18d8e2d0342391c2ba8e450b060f041f08137134941960058e4308ba0c6c71681991c5e01ac0c182b91c66014c066819f1c760a1c37d87a7017a02ec1ec83c326b616bc31d8e4a87830c6c71681a11c8e067c2e58e3a863739140058e43019a627c18d400b857238cc057800b1c92465471b9065043638e471891fb24fa39141e08e2d0f5242b418d50659c8a419438b928b1c5a0c6e0a082b91c66615418d9260a517465471b8e392516002c72482b91c6602bc0cf927d029238ec718805d050e06fc00f9451040d4a2e39d90658f5a41941e0c00b1c920ae471983d907f6100471f8e3d0b6a0f028cac00b1c920ae47198183043a09ec065919507b20fec2008e3f1c7a16d41b6977b246e4a2aa28c5af0b6a41fc71f5195857238cc0058e49043a419605791fb0016392484098271651002e15c8e331b7a181471b827b0196002a302c405017a02bc05d82bd252a12ac832979080171014057800b040b04ec032400b880a0ae471991951c8e1814b09806b001638bc0cc819b1c5a38ecc5082e3040946568ca81a11c5946560ce8e2f034638ec15c8e3305c64654102c7130409181623497b51c7d081671d82b91c66450c71881bf080a02bc05d8205041608642d78e3900ca38dca2892952a121812b09c405057238cc029818323ea42b4b0998a31c59584e0579612b14b052403258a3857238ccc509351033644ec71d58a1830604b2bdac46d08ca392c720837b28055b7e14086111c694a2e05482b91c6616d423482091c8e06840d18e2d24c30b8c71d431b8306067c0cd831b1c5946b69478e2c86374d4409642b9857202ec107978303a238d48d681a3033a38ec717817906360bfc4ef51ad857202ec10780af003a017405e988b026e13f215cc0af01760ae4716820f003a0d6e8d6805c857302bc05d820f003a0ae409d805c85735e0c71a806d0176083c00e821500a202bc03083d906b617541fd82b91c9639147218e3b050a1184066857b25165ed21adc0bb041e0074057806107b25e0c71a806d038e38c410a85af030638fcb6f85c71c92087c71c8e3706b6390c066845d078661243d48283215a38ec096819b26a10d6e05d820f2f06071c94a907506b64982b6fce3f0176083c00e80af00c25e0c71a806d03a608540c18e4b08d60a14a5483d9080a390c0669848a51f0504722514b833e5b7a2e5c0af017604ec02e801d0b96083c71945cb9c8a050471681991c5e05e409d80af00ba01047188043050e172c7249827043627a284cc7f30f51172e09d949f1c7a01941fe84051c7e390c066914a89d3096415e42b98baa073c0e3829b0046007402e806109d238fc2e683cf07ee39249479827029a426415c988889d3007403083d900ba073c71a8e4b050a01b42c985af1b7a0edc23583c3314238b40a494a90b96101487f8e4309d20334723818b2375628609d829b024e061ca2180cb019a38dc721929506aa0532c4fd8590f921c5ac4ec36f0819626e22e87c30f4e502a2fcce3d06da17e2c4cc3fb20c641fac4bc26b04922ab2c4ac29f280611fc01280c0b0e3064c02882e3228e1bec36d91690022082a8a3c00b001a451aaf3c29b30f638ca8ddc5af07b20f4471f8055237552be12482aea8f70d2cb48521b81860f648a2805b1c5a52bcbc18e2f1c6601ac0c2805304f661c48dec45f2379451606b8e3707fa437c724821d043e38cc8878e30a1bf016c722814112c91cb6187852f034636f43968e410a6213b4881861321bd1cb623e81a326b23914061805108b601bc8fa8729028215ec0dc834b267907be14480d9228a486c71f847103de51ec2d785b320fe579c72441ef8e661cdc8ab872d215a04c409682e3000603949a88e3b00e647ec0cd93591c62030471a829103de38daa3dd40923f638c290dd145051216dc235921b26e6442c1e28e411c7a0dac21f804328f5486e3d487ab215a446c0968011040d45161ec83fb080238fc71e836d08d6442c8a287a90022486ab70ce2d030e62448408e3d2f2a10141fd8e491c7e13f410e910b1c6e1ea48f596e0af2b420471e80d900c247ec8468e311c7e08648858e391c6e1ea494d96e1a15a5e5471d508d808238c410c8e37304638b471c80d700ca061c09d821b1c9206fc02980431c7a007ca018e4b05124234721929b253238ec2d782e32982082a846ce2d030e019409d8e45019a42341f3857b08c2390423b931f0d0e448c717908f091610949f897cd09f1423e3e187bf0e225b82846c45b00de03341fe908f00ca018471e9361003e500c72598931c66014c1448e3902923914716857b07ce061c846589387fa17349a083d6b123006403b80ad113a39047248061080a390c1fe98291c7d623e06b80c0b11b062413e87fea69301b414186faa3ab09ec1408e3723aa38d28b3d167269160a6c4180cd30521f0cc2c8e44af3309dc13c827b04fe38d471997991c955df6240847b1c8e3904037818b0df61e9cc419746a3270d5471c5099803a073c0e3826b01ae017471a91f12efa) (ReplayFast.packedGroup 6 0x1ac05280530e021edc37f87f5081e1484723847d1c7e16dc319440f88b200a400d8411081e0dc41b784251c7e38f41fb83ae909b116423f848108f638fc723884d1c8142660548e3300a603c4717806b014a063c84c929926b6116423f848108f61c0471f8e471c821edc426c52110994d6e84c80f11c5e02a471980f501e600846de935b0b5e16f4724919528ae4dbc71a5457814a070c17f91550e66455c1195195801608748ca536f8c1e55329adc63b21314a66010800b0186033406084751c8542660788e2f015238cc010800b1c964a6406180cd0182390c238847308de38fc7238e410a424dcc84c855aa533392c0788e2f031e02a4719805300d60294a2b91d523ea1bec3f987a7026a4a6471f910b26b638f41ec9710a53303c4717818f0052008400584ef1c8e3914360855b26de14642908e431c824a6424a9088a8af1a1c07a80f31b7a5e4a8eac0f301e211b42358e47219238fa868c5d10bae199a052c0a504ee02a6013820e814b38cc1408e35050e38ec868830f0052008400d95f50512392c0138dbd0c1e029472384bf2a0613c407d40a59c660a0471a82891c96184472082871c7643441878e2f05fa475472180a9014a03742ba852102ae51a439050d19c6609ec71b800b004209dca2b82871c7603041408e35004e434415b833ea8af38cc1438e3b04ee002c1a482891c9611ec720847f1c7e0dc42408e47050238d41438e3b0152037417e830f1c5e14840ab87210f6e10428eac2891c96002c23a91d4a6a3074c0e7802b26a20ff41eb545188c2120c720986124360dbcc27535188ee18729a4c18b23794a76230828b0df54a5e2ae9102a51738fc1ec8e453136214a93ece3d1c7e0db422e805500ee0f64066800b08f249f472580d7311e472c8e882911c6638d471d85b7031260949a4527d88f2002c930c293311d45d61ec857b019a1d84723845f0316122c212915fa2ea42223b0c3fd07b215ec0668e49310a124c23084251c9642243b086110a5a38c471a80411b7a13b4850906903f638cc123821d0386457a90dc0cd09063904c30845b09151d861fe8e49043e22740ed82a30ec238ec936921b312e38d23b0c57b019a0d3442787610e52512cc3751ed88fe002c149988f003222746e08e48a34f01bc22f80cd08fe002c0a0913b1c760a7c36a8e3701ae623cc4a889d1c911b560a08053031609ec36a51758a32155a831c29f1e0b035c8d34739880a036c032813b0bf2391c0c5800b31222bfc725846d00c24acc71e91431c6216bc7828e33037e0a2439c8e3f23da41e484682910ada081c71d87370d824a7239cc13b0bf2391c0c587393046418a39cc739280d3c1606d84052afd2bfe14991748e731ce48854a9f850a08c22fcce4501b211cc15c8e3f00162a7c724889d07ca030457f8e37019617e4a2b829d053238ec7198e3503120d3418d85b522aa1cdc3949297037117e671b8e4901b238fc725908123f638c410f85f895ff11cc06c800b1c9222740608e3f23960a4c7198f050bba0c6c57f4a9f81b211cc15c8e3f0016450c7188a9f1c6e47449598e35312238f406091cb23d60db41ee82931c6638ec72581892e5a370c831d7951c592a7e840914301b211cc15c8e3f001638f41b683dd20c6390403b80c11c725e6406582a31c626294716818720ca11ac725829d053238cc71a826b04322a7a832d4430779418e15c8e3f1c7a0f74bcc80cb01b201bc2318e39314a38b40c39848953f092454f42b98572007c8318e49212a243e00f8dc11c6e5e64065837b1c8201bc1b98e3d1c861144c30845b1c8a15ec1f3848b121e1efc9f187fea0c70ae41bd83731c7a418c22898611c860fa468c50638572036483142b988fa4e042778e451c5a0ae471985d50b9a392c724889d22221cb48328e428e5b11843965111801609dc13f9194a0cb392444e800b01b242048fd97492396609cc44472d830e0144066857b07da423c24842b988fa13bc71684e7270216bc0058dbd0572390c83280cd24c239242e290ab1c960a2489198710e5a38bc71d908d061a44440305261a0ca0ae4721847d0016227418d872d04ee09ec8cad88f1c6d1cb69c085af09de38b40c385cb1c760334a2e91231c6a1cb471750658572390c2778e2d030e139c9c085af001636f4230845b1c963904a0185d300ee392418d85cb1c7649b414f8f5f069238e41ab95f51042015c17b45cb85c65304bdc431b8436087471890911c6d0ae623e84ef1c5a061c9c085af001603640958e4b2806515c7248e3b113a0b8c060813105321c5471a81efa2364fba095ce2d030e5b840f7400b82560f640058e43015e3914c1c83e71c7904ae72282b91c66002c721831b08be391c0d18e3b034238b4171819d26a203342bd814124c204aa18dc00b1c86060c18d8e3b033e066c0d18e2d26a2391c947812d0e2e1f24429431b8016390c066831b20ca0ae4719805303060a1c8fa8729232a38b40d08e470aea49842e581b8a4c302bc05d834b069a0afc71b45cb8342172c7235195857238cc0058e43019a0a1cc3850658016390c06682b91c6601ac0508e2f0332066c71698711c750c6e2d7831b1c7e002c72182b91c6641941fe83f71c9238f472285b30af6392c4d2831b1c7e002c72182b91c66014c0c1919524c247d43ff87f30f7e122c21290890a32))))) (q (q (q (ReplayFast.packedGroup 6 0x14423082051c7e39140a0908f30b107be0a083e103dd08160548e4308c218b407c8e372f3203341ad8e2d07fa081471982b900da01bc0358e351c8238bc98f85af30e245c471d42b987fa0d6c71684f30152390c066846106b638b402880f91c6e5e640c387010fee18b41028e330aea123c21282b922be390215cc0f91c6e02a4721835b1c5a1b5472242058b9a4d4410940f9b122081407c8e4a840b02a4721800b23da14f471f98291c8103e69598e3d01ae62440548e43078a0184102801f1c8a15ec1f380f91c7e0ae4c4985830b7903e60548e431c8a0f9c23080cd06b638b40c383b730520db483280f909f90f169598e3d0152390c1fe8e3f251660a4723927d1c8103e67208479222102a61ad80d9080a08142fc80a91c6e174c27e40a9878a17940548e4b06b6101406c820500c2007cc4980f8878b5e6406585e50152392c202835b1c5a036410285f91c8e11b40c38e3f212a007402194431c7a442c1b68e3331020f122e9c471080a1ce4c2b8dc08b7b2bec8468e328a7b11ec93044bf8af639121adce39052b00540058149027107be0c3906482af11742408e47310615d4c4241339c7e38cc13d8055019a1164c3d977d1c9504ae71b80cb0422071c0e78e311c6a087c8bb40f9825638ca054c0d91c9238e484a840500ca007cc52813b280617e427e40a586e626da04ec0db15fd005601480151c5a12fc71f865d1c5e027422c846908c611747238e411c8614c42119203093639140a085f8813b02740548e4b134a03e4723835b002a38b405280dd030e212a054c0f91c8e02741ad80151c5a029406e801b0042002c0548e37030e623c06b847900ba390409d806f224102a625f8e3f015238cc2db80f91c8e02741ad80151c5a0294c3e81870dfd02760548e33097e38fc00a8e2d014a055c04e82951c9616dcc388e3b05220a5c71b8e3530fa579c8aa8e430e761eb49b9910b1c8241ec71e409d817e02a471980f91c8e12fc71f80151c5a037404e80cd0196390c71b85bd05260a340998e4b1c6a1c542db81ee852b02a471980151c5a029406e829f053238ec71a819305c6477a0abc0a91c6603e4723865d1c5e005471680a501ba14c4720806f02ae0a54725829f1c76064c8e342958cba38bc07c8e470a62390428c80a91c6612fc71f85b726ed055e05f80f91c8e005471680dd013a03340658e431c6e16f4099870f0f6a14f2054c0a902ae0a5471a806d014a0a3c71b80cb002a38b414d8e3b0326037400d9121027646ec031453d8cba38bc25f8e3f0a3214c49588e4086b7008400580c3019a03042398e4281f30d6c7198015097e153432e8e2f01f2009ca36821286b70054716835b05c614f471d435b8e5a38dc25f8e3f109a392c2db835b002a38b40ca80a501ba174c8a386da8a7b1cb471b84bf1c7e213472585b706b6002c29e8e3886b7005471680dd051a0a4471a8e3b05c60d6cba0484d934a1cb471b8293253200547168195014a037489086db2f160b8c8318e3a8e5b00547168195014a0374065872d1c962694425d28f22411cb606580151c5a065425f8e3f014a16dcc3e86ffa5aa5de41e2465d802a053c32e84bf2eb1174e25f8e3f002a38b406e80210016030c06680c11c8611cc2378e471096390229ec355068d12fe29e83d10ba60054014801b0572018405990b1097e13e22e9c015235916f600a8e2d0042002c2e9453d805214f41eb85bd07f6390a2e9d1eb01b638ec8e582e31c6516f6014853d1c8a0f5c1ec80151c5a029406e83fd07ee4a3c7248e3d030e15ec396812d1c961c5c8f687c90fee38dc8ba921a8a7b005471680a501ba116423e847708e2391c7208e43032a01bc06691ad224113ce7238e45081f050415c435b8e264fba0abc027042503d60a4805c802b0054058801b06b500562de8e4b23aa03c4717818500d60294010800b002a030406180a91c66014c38087c90a7a38fc2de8e4b01e600a407a85af0b660f5c72490c907b20fe472388531c8503d60548e33014a008400580150182030c29e8e3f02ae390420780f501e636f4a2e8e350c2613ca29ec5bd1c96103c010800b002a030406180a91c6603c4717806b014a16dc235818525aa505a0abc5bd1c96119c010800b002a030406190991c7602a4719805301e238bc03580f3014a037429e8e3f21920d2472382fd032244ac0ab453d8b7a392c0548e330b6e14f22dec0150c7636f400580f101e603d484c8e3b0b7a39042d785d30a7a38fa2dec611296d14f620780210016005406080c3213238ec0548e3301e238bc0528463030a52d4bbd440f804200540548e3301ea03cc0148dbd232a39242078e3f07fa42aa207c0210016005406090991c7602a4719840f1c9661f471b8e3906aa5a42207c021015238cc00a91951c9203d40798dbd0b7a18ea00ac015213238ec0548e3301e203d406692991c86392c238847308de38fc29e840f1c5e0334721846f1c8211cc723852108e2392c0658e370dfe1ce42ee46ff9c66033472184711c7e16dc58e440fb0fa38dc94d8e38802b619c22c80b3213238ec0548e3300a603c4717806b014a1bfc37d870122361e9c3db884d1c96103c23b846f1c7e390c2db935b002a501cc3e8e3723260afa9adc45931060efa207c0f11c5e01ac0528459015238cc02987010f6e21347208e4b08b2) (ReplayFast.packedGroup 6 0xc840dc420781a609749b441b9811a5bfa0abc4170267189c962412b888a4df207cc0b1041d02a62ba8558814717343004015af064434139400b814616bc07c800b040e38da005c0f9014616bc00a8e3f0256392c0548e49113a002c0998e4308ea42040608e3d053a0a641ef836d1c6638d410e923722a904ce07c80a30b5e005471f812b1c9602a4724889d001611741f18133053a030423d81571c821f0c1b8982481f3028c0548e4901ae38dc06c8e43002a38fc1f1845d0b5e12fcc3598848147005471f80a91c9222740518e33037202c405980d701b2465471b8e43097e03e20dcc0151c7e02a472480a31c6616d40958e4b113a002c09981b91c6d04ce71980150256392c0548e49113a002c10480c108ea04cc72142098152392410e80151c7e16d40958e4b05320a7c71a8e3b04164552103c0151c7e04ac72580a91c92227400581b9813a0a4c29e82bf1c860304720834b019a11741f1848106e2391c1df818b0aea1ea43d387290f8606e4245813b26c20816021805c814704acaef8e4a802b04ac7258209002a081471880a31c663c2cb1a40a3815239240958e4b23da38dc10482051c62087c05187c70dbe213c71d80cb04f651ec1594205802a02a4724812b1c9647b471b820901b2390c05880cb00824dec719805304f6087405187c70dbe213c1028e3b1c5a061c8a2931f00c6390409d845b211d028e00a80a91c9204ac72591ed1c6e082406c8e43019611fc19b83d707b2437c4299872802b02a4724812b1c9647b471b820901b2390c065889d002a16bc2ea8e3304f60874051875f0eca45a43e48207037a06fc7188041005a0cde1b9837b1c7a39041f4976e814704ac72591ed1c6e02a472485d51c66087410480d91c8608147168e450af6028a14ac041234908260958e4b23da38dc23f80a91c92227400580c104ee0a7414c829f1c6638d471d821d038608242d78207041745a43af884e841304ac725829f1c76062414c8e3500da47b471b80a91c920a74719821d00a609dc06582091c86213c3af875b22d21ffc8eb845f05c661ca095c0a91c92227400a812b0b5e16cc2d88e331c7e082472180cd08c20a547188041038e4dec01680b106d60dcc1bd820b1c7a39041ec9850852b02a4724812b0b6238fc2d98e330b5e0a540588f0b04210a560548e49025616bc2d88e3f0412390c23080cd0b6638cc10b8e35050a2274005820b07b20fdc71e8e450af61244a2887c708ee1b7c8e58e37043e52ba105c0612682615a104c0d9313104ae0548e490256082c72190811c8a0a5471982091c62086c7be42098416390c0958e3f08d602a472490811c7a0f7c1b683bf0f56446c14a8e330512082406c881d1c6e0c6c71a91551b8638e471682e31c760a44782420981b202a4724820927de087410d8e351c6e38c418dc28d09d10a5614a82171c6a02a472494d1299238dc1358e31043e09245554295825602a4724862d113a00542ee82950082071c016859129510a5631680a902561774bc180a91c92082c7219081304e38c40958e3f08d638f41ef836d077e1e948ab80d91c6a62240e0828f057a091c54f420b9c8a04ac71f80a91c920f8c066846b30d66162095c0a91c92082c059847108ee390c720812b1c6e0a541e79091307238f42289361304e0fa468b4295841611c4721847d1c8e15d42c18da28257082c23b8e4100de11f4723818b08e2390c2ba80cd08b202cc13f812b165e22641e7848f30724d82095c2a3016602fc0548e49043a087c7198e3102560f3c8fd420b8152392414a820b1c6e087410f8e331c620ae60e3978684170a540548e49113a444400580d723a2623c8e58e35052238cc03681c31b8638ec029831b1c5a06241fd82e31c86082c066916925390a560548e49113a002c14a8e33057238dc06b91ca85730a54719988b0572391c8998e3b03120d3419c8e4308c20cda19cc0d907f6019409d85f8866f390c44d8899222d0ae60548e49113a444415c91331c750ae623686c1109e18d43d9875a852b02a4724889d22220a54723818b066e38ec19c8e3701960ae44274339852a391c19b8e3b0d82062c23680a91c922274888800b01ae474471a915528ba1cdc06687f31c860fec8e284aa866f11b40548e49113a002cc3b8e370522623a14ad3e30152392444e9111052a38dc06582b9040a38b49cd84611c8639141fd840e8573014c0548e49113a00543af875b22d24b4c10394091c8206f4718837b008200b214ac0a91c922274888800b01ae4744c478e35052238ec15c82e31c720a5471642b9a2aa1cdc3c487330f6a035c00a800b066e0d6c39a82b906710d6e1a591550e66455c0e1832d233a091c15d4337802a002c1b38337057338bc17e91030a3214c4720846730fe1042102c015109e38ec71c814922dd03e613d845d07c616d4c4287c30f4e45a492c40a38146061c13d805301523924065889d07da46f4723840f21be03e4230845b1c96390493687611c765e343e340f984f6014c8d140a3830e09ec02980cb015239240518e4507da05048479884815302a4721835b1c5a081472580f91c7e0ff42e29403263e00ac4878e4120d2391c71991a71c8903e607c8e372f3202a472180cd06b638b472281ef88ba061c0a083e103de003cc24420581f238dcbcc80a91c8603341ad8e2d030e)) (q (ReplayFast.packedGroup 6 0x1c4e1818301243e1c4c8aa5351866620929a0c10f022e00b2930c18524c1451e310914683df03340f7532f819a6162995c5452b1d4be62a092f89b2319cc6c8441988325e3a990c5f32fc54c2e19294f4a5e3118ca1952e181b6442a1e0c45d078149ee06b957ea3ff01048ff51cd81b649ea861c0712399164e0a290c2847f164c11f52d5828a461a966c6872ecd4ae62379320a4fb009493e52b180d24f9a955c4b32f8505c60cc8170a53b0354966451f8d4e147a328c6a30ca14a6e25d960a847b0b4c11e529987b64aaa948c3212dfd323687c8c8ca51f0decacb528d8cda555a945c0f728194a1e35b93ba8eb3188c3ac527d8032582293bc56d2c9122de2a088b68107020ca765273a51a520a3a9c6150c3611fc3a9526b863a57e2921c1f503b10fce1f99242a1eb012c87a5261818a06d292cc11b023e0134991523d82965c5a91bc5870d6a113a90dc04906ea11141d751ed818e514a1a9c35324e5477e0a0923ca3af0f7cc2e51d5880a100ca1b51c7853608528e2c547072a140cbeb47fb8cd21fac97088050c7e4f4a2bec50d1c7a1fe43fd8755106a548c9e945238afa148c2418409089d46f6a7e8690a3773cec88051ad82ea114a8d3c77705cd468e31593f6a32b210c8b18302a327153c99542258bde0804112518da5c21a2c32293daa2ef045c8bac3a709c545be29384faa2d31b44192932f0c69223e1cf84de8a4b12c4447852522bf03f4b2651478a9256328a2c66929c544ae2839618a23f141ca6a51178bf6425a888d5812659442e23a84aaa17b086485e50df8d0e13ea86ec18b03122142864d703083e030484cc56918a942360f181e5184941a6335866d1a3d418e33886852f9a199a727c0f305ad35e630d8615053218ea3a2c06d0e892e9e6bc8ba71c9d3ed627d80e92d353df60ff90cc9edf090c0ec4f65aaf24cb217fcf8705fe3e3a7a0c58b0ebd3cee259930909be01341d7802906e613d494384fa9e2b189c9fb4f0b8cf63c26334918c9e0b079c7224e898d4e0b344144e7f89764bfa2dcc8110b7139c63e6866f2d3e20a22acc6a3104e1b1c40392f085b30b64b7680e10ab1396e42485732aa5392e2b794548ab34944b7685592689123622e848c9c9300d41cb978900f9391633788270d62201c3b88e449c8f188c0f587550ed239164a785a69c87162431f93ab0c2d390620786612ee138fe19694a50ade53c271cc2c70d46138407e8577214538de28892f69aaf0cb42b7857729e134ce86c88550ed21dfc69987429aab19fc19782c50cde1a8c40d86b10d8e428c3ba87850a9e4c2c699d3e92dd92bf64a692f68f971514ab746cb90420bca250cf551ee20b8c78643e987d234ca24bc4a10d720a7c0d18e3700e6120436587cb092e601a365c4a10d7238e47af832503020a7c0d18e3709021b2c3e5d20322e249aa365c6530d6619cc35c865701d6068c14f84810aba440c187926b27e2108ca9a980709f6036c0a38368894338e414f81a31c6e3d7c1928181029e0ca4240862d0a9a0d248b88163061a531c368925719f21a1c31392b90cce364425797cd0b0e036c25084f30da203f46ab8afd0d96179441087cb1a4217c46c247cb8fa21f2c6aa85410be234a23e5c4db0f9641643ef943b0a4a366257ecd611a6a35f46c98549071a5aaa365c6cb0fa3595c690838f1a951b2e07e86cb172e516c60746cba9ce03f43658b8b1a3235a43a78afd136214247b046cb8a92136c3e887cb100e41643af863f0d95355e6cd8d3f1ad636cc6c38d570a4a0e3c86e4e3d8a8e571a71dc187036938e60d1829f24da01cc71bd38f068d38d60a190269c67050c9184e3182022922717d17d05c2040451a4e2d858e51626e1c5c72bbd36f62f3867922812be6233989c95ef2bdc57c8b089af301e45d38f0904a23c5269dc07904963d6a699c4330b42345a57ec04b26ba047c01380eb289a05f257ccaf915ee0e3457e4af795ee2be267cc6d127b10a5612c8294813f14543eb87d90f461c9c1de80a7013e06d24d3c4690ae60ef44d3851499bf396c7a0824f1e752c9e35b8584963b0cac1998cde95ff11bc2114afb88ca15cc2ab4aab8286409c88f923094d301bc9da49b7838649dc11749a58fd619142d2499b81de54a24c9c5630b0611c427e49858c525502487c0eb02d9025602280949217079c2f995b4909f36846418c212ba22ea2426c61b04e611ec9fe420b841621342f88b26909b5a3c6d8484b8ac2315240ec627287109160158245053252b23f9c1e70e720b823d9c50325c11eae02080628f1318a411d831f04e51dae3aa876927aa169a3b0c66f20ed1d7e1ca949c8eb71914833473b864e05ea39cd39f0b511cde25e83d509f51cd635b97ec8e6718f4a4d472d8052007c08d471f8202283237fca710202284a36dca690202282a19cc3391d1239c41248e7e8dab126c22b465d9aa618846c946358da2242a2fcc62b094d17761d184e48ba71dacaf145cd85c63ce22dec0cb220d1646be0882d0462156638f81548a7b0cbc60844f38c5208ec30d44e9a7960e8425fc02d0b2e090c207c41d25090f3e67c96031af10f163159478877f03acba84367930a266c197833313250d6e192836486730ce47da824f1edd0ce6128824b1ec90cde0669290856718ac22b420b9a6634ec69e42098c7611ec30d41b980e2) (q (ReplayFast.packedGroup 6 0x6ac25884d71dd63adc97c84ef0faa0cc477a877108c60b741649129059629a20a8c5ed02a21554bb5887b81b2621a2f6ca4b149238c42f645c3945e25547588eeb1d6e0cbc2e146db94fa290c16385850ac61b6c53a84b309be4aac98480fd02360b7407480ed0ee220f443d86672846257c4108a9520aa28b24afc5bf252521ee33a868521c62a5243bc4b3210a137a36dd5070bd9155653d82d914e617b452041518cee438c41987691c5e0544c0988771469054633b90e3107a1e54419877f0ed20b1c196874325b24dcc8cd8301292a040436d81510356155413f81c110f61d122f6d419288d0b66af2895e82671adc9dd8323063e0c9c16c81330976281434389df142a28ac3518a23147229145238a19147a0cbcb37980f1c9628cc2f692671461291e71c8e3e948b137c1c38a1128ea283a51cca2314560c8c18f832702660b644ef8a15140628bc50d86a309764624b37850d1489288e5158323063e0c9c09982d9140a277c50a8687144628e2515c327150e0c8c1938a5306460c7c1938519097604cc16c8a050cea277c50a8a2b0832290a515ca17148628b435382c72cde56ac9338a590a1a4e9452d93e91105285654a85191866285460f8cc919fe3204b6086c90a9a4b9c984814f01fa5cda50aca1514a214645358a4114ba28aa4efca050d0e19d416c8323063e0c9c0998a81148e277c6aa8b7726c22a126aad81714a229046aa8a2a96ef1a8c5bb85450a064b725bbca351492355c72d4a858d4630cc66e92dc93bf28544ef850314112a0618f83271472281418f82d9064e04cc33a8687148e2a14511ca8114464e644f34a47950e2a5452386a71485291e50b87cb14e9281616c8323063e0c9c09984bb1ee214dc2a68a05148e2a54a728a17150e290c5298a750d4e151428187cb103639b4a4d864110aa2ddc9c351558656320a523c32702660b645028a95261203f4193831f150e285c5218a2d0d4e0b1c33d90a30aee4e9a502ca05148d29ae5208a150d9228aa523c32705b22a42502c323064e28145274a45948e499c5224a0594d6307453586a309763dc429b854d063e0c9c0998a01286a0cb442a884926de56a45049267140a143471f4a6b863e0c9c8aa8a6b0a8e15146ab8a351466499c518850d2b622862535d15509763dc429b854d064e4664a1a82c726e621543b482dd01fa134498b8a6aa3330c7c663515589760c7c7b88537026615344249101865a45527b8c31f064e04cc0a78f710a9a0494880866925da46649ad92071402554c98b8cbb0a06331a9adc13322020c8c18f832725da053c7b8854d024a466452694a50a064c5c524519986460c7c193935b141a28e4526943523325bd29add35b262e501a9adcd57262e606a976c31f064e3dc409292ed150e151498b8a74a5db0c9c18f8a43064e0c8c529832725da285a5bbc5a116ed4bb63538133064e4404334884322c6053c20c9728a2030c9c16c8a95063e0c9c7b881250a9a053c16c832302664402903c32d0d46210c36391630c865bb2880d3170d465394c0b881b108621548b18a4114a20cb497696ec9ee30c9c18f92bf1d1712ec27c43e99fc63f9c7b883e91d15277e50a89df142d29762b78d5494b7296c33d90e310661dfc52e8a432e66294a52ec82d2b6228ba52dca19145a4b6450d4a1f86560c0a4efca011c7e280a2e5c1930b9521aeaa38c2e908b5774a1896a688330cb41958a2c85b30c9c18f82d90d0a12ecb7c855d26b50b6618f8327083204cc19182d917b60c8c18f83270266106416c86b714b619bcc0d8a43145e21d451c86a3108641643b98a19058a3d8cad3832f219a277c2a885530ec20804ad942d98d6e1a9c52d82d92b52285c506886b1412280c196866d26de41dc42188450eea21540d791630fa627fc1668f630cfe549c82882e90aa215cc14280e7290d0b6652d86a70cde287c35887951086458c16390a31cda14649038a4f065a0b6250fca5d143d296e34284bb244a4c24410910127b65f6c79d847707a24a4a50fca5b14ea29245358a1f0a8e355220cc6850d6e106434d536f8cda206c2a28a0ca6c3501c196981a88330c7c193936f27d6106434284bb0d7645242b49771257e61049b05149897645229b7d3eb0d0a1adc909936f1041501e524854514994fde6c385451b514dbe25d9771083a4afc9b784faa7cf369c2828d84a6df1af494983f9089d4b6696c96f4a31319fc19994f121c6153441992e70efe5c928aac32f187921de43b8955946a04044aa5149a75614d2699c135287d1b2619582cd1a663d8a099d155064e0c7c1918a93097604cc6508ceb189a0cccbb892ff029e15344169199104904ce25d81330a9a452429a4133826621543bf86c922931074531512d858a55ac8a99421219a0b74a4280cb043209ec7ded1490e291b2625d853b029e28fcb7a936e82673d8c6338c3d065a43ac364841d0cfa18b40998c8a9e97402478f91891e963ef47ce814122594f8e3098666a7b71a1488097c509f54f5633d8c6885070a1c1418f86a7a712ecb8693b5a6824c2261ccc3919f94eae25d92e7257e13da9cdc65f09f543a68749434a6fb076ca7042d9adea466c0c282d8a6e70cb4a78536f905a2f1a5bbd435151d2d7e5af8b76a6d310941d58c1918165ac45f85361a15613ea9add2bf09f1455631083271515) (ReplayFast.packedGroup 6 0x2084343820b0cbe57ec25d821303ee03ec29884f7029204dc09a818103ea00b49d580570626030414897b115ee3fba07dc6870426082c1eb86750cbe12ec09d96f925ce0c642a6856909e203ec016804100ae030415682911d9205bc69889cb14fa0ccc6528a9b184e2b920b7c16f1e023ce49a58f52855b0a841948a7d1fb641347e290411f5a3e142db987483ef12ec0a2803f029613dc03081f70a6215a405880d7296e5ec47a541bb8d0e1ad441095fb0c3e016c02c8f3f042607dc01681650182213c1488c070376043c07589ee837704d441086871e7e197cafd84bb02764c5c07d8b770a6205840b484fd068241fc1a585812ace06ec7538fdb1f8a3eb48228f850596032410c82ac83770d2c79f8e4d0d462ab40dd857317423c145a1484f84ee04d406e868704261ad44108f3f2bf6187c28c813b05420aec1a593d316ee27bc29880eb02c213f483f85812ace02640dd818b174e213c52980cd08be246c0554ba78ae6581a529c18b109e033422f8a5322423cb2427ce2320924094360884e94a710cc22f800b24e639620ddcf03209640ec75490470af610cc0dd49ef8d0e5be497384ed164d05960b2856925cd172e2e587158d0e1a142ff45cb8bca207430b86292bf61ad430e841f0d7a1ae430f84bb2e1a2a0409d8667195630cc2d795bf16ee355c6ee96f925ce0c5c251854d0ad2378c27d98931c5e00b46e081fb01ba03b40bf956706ca172c6aa95670e2a15646648a1713fa27bc8058a528e2b14640c78b51245a2e9a2e5ce311b962d445d38cdf05c64fb42e5871503ca446c9f78f3c9c63559c6aacb5f1aa938be02b80c10c0e0a843a782ba9bc705249c586069bbb12ec298976309ea0524c49938b2fcd355e40e84bb186656fc35c86670c5257ec35e8d57061a14c4bb19149028a06026abc4bb19564b9c0d1854d2df212ec61986290d7a187c40e8d5709460ca45bb85e50c0e1d3c5288041229a559c6aa8dcbaace156450b95811bc63912592cc2117522c944d58d009aaf4b9c2a696f9103a2ddc25d8c330c5257ec35a86b90c3e2424303956709460ca42f2813b0e9e4e2cbea814b02920d04b48915105fa33246aacd2f1a9b35349b48bfe9a9b19bcb218a249a5f36846bf8d392d62358a664d5670ab2332467fd581100a2b0a664ccc91c8a30c2664cdcb26963772402c1e503ce2d322acc66b0d461b1c2ac87eb0c7e19fc57b88052f66169a655c601186701641fe9769005930560868178980f091c0fb8338950b36e4542964f14e52dde02183b2964f016c25480590bfe5a1a54ac20b0bfa4022542ca730a922992540c5950842187253ed4e51a62272c4128857106a46146a686c694d7196c27c4a5d8dfe257252dc46129f1296675e800a94a30d04afa9324949702e420f85390a7649b4330861c94930d047f14a47a15e487a522c2bb1f952906826902d19ba34c251fc6b50b0d28f697891d32e8d28e62a483952abe1d7a51bc4532946113a51ac6230c422e2a519c1e7285a17acaec4a318bd2162cbd64a2f8972046a516c5eb0b5128ae33e854f21d51e0e35286a717a504ce3c192ba824b04cc193812514f1288eb7492949437018406b80d91fb10496193812515060c9c5098323064e293c4f68327063e28fc514832b064e2a2c19381e722fa1d9c82c97151525285633d9460940b2bd465549dfa102491a4afcc150a06301a3fdc5f10c421fea4aac6790bde1a32439cf771f9a08647cc47d58be2519c995474985e6053239ac281038608c236dc70d29091b2e23d84228bdb4494a4245c386560b347db82dd0ece1dc43b4877322c620f43c78d8f060646041a7827b030a03940a080cb1f7a04b22aac5630b0909863b3858520b25a22092c125064e2a4a092c6b72d420c7c13081250ada091c2aa832f1ec6508442a80cb0efe170c166882d21b206140a09125243d170e7b188570eee21543b4912d17b515561938a2889af541c53a441999621884666433181b20172164d381287d099631c92c484c30c9c1918a4e83270984393418da112314c27d416f9e7e17fc69741258d6e04942c3415184b647a2092c151063e04cc193873502de04942b6832306823d347a4813b06461adc12386cb02924254783802f007a064c95a8e64824b1adc2c28125031a135c74742618e22487a12dc4190592294a0c6c12502a204ec2b68261031a42b490f825a84c30544092813b0e4e1c4490f8149064e1adc1988e56831b15b40a881250276063412dc185036a032c0a48e5704ca3c620c6c749024a15940a8813b0ada0c9c35b818d04c20cc418f8323048e06d40658e8704b639f4117919f1d2d09860c6813b0ada135c0da80cb1d0e096c1308e7d038239ba26bc3270d6e0cc64fa93b10ead0b2e0e081bf1f1104960928151027615b412382cb030a498495a872700621c4490f814b02923ac2165c13b059604ec1938247026a061495a802f0062048c772412582a20c9c18f9309028a1adc2c29309024a052c7a492252612052c94e8e8f2612052c09d856d059706ac78e42c98666286a0d5d21f0e221c9c9304151864e0c7c1918151142e2804501832d06820bc47f24151863e0c8c1a0831f02660c9c59386b70d760c8c36d895d048e161c0a881a7896641f426f41518aca05bc2a6811f02a228dc5178873302628d44aa85c3034e)))) (q (q (ReplayFast.packedGroup 6 0x2e9e31091c496fb18842c590a4964f207433092fe964b090c18c4af7809a58ba572c23b26060c5c33181a322ca4b8a54dc4b520ad2a16331865f0cca177cb1c965a94fb185430d82992f3d206665484891961192694682dd0c92193ca8745d78d5e52c22eac5eb209d17462818b3e867300fc03041d19b7e37820b2ca811c1903ee07d927b06720d7c07d927b03a21754bc185d101460a6c10785d714fa05922ebc6b30d760da219cd27b0eae028c15c978314a603ec84b8a81067209ac2eb80f9007e3b9c7f784e5269a40222ebc0a301f6074484b8a8130961754bc185d10bae29f487f41d1817e02cc40c40fb8ba2175407d801d03a25e0c10780bf14f92a06540968d1a6a17dc5944a819a7a496c599445188ee5f320e8c0fb00360074051845115025e0c0e84a818bae1af435b869b21a20b5c9ec82f283a303ec00e91330bae028c0e886b50d3649ec21e44518d725e0c0e8c5d10baa185a07dc0fb004e03e207dca530296018405985d501b2035c05780ad0eae174415c802d03a2073c54080fb04d617442ea935708a2434435d948f02f22a1401b94ab1bdd2a166e68dd50016374cbdb8dc89503073c2e885d514fb12ec9af4a7588c211b4233904294a70fdc1b98a53042e0f5c98f9083017e08440e9861c94b709247354a5394a60fdc02183730762175c2ea95f30966532c08790ff305600b2529c3f72e21290e092827487bf0f7c81e4a41a07241041ed9044801f61240079064945b01a40378e608a5b14b423c8c5293df2edc1538d0c93970c7c189494d854e2ed2490c3331941246e035927e8737134c01c839a9213130c260802c909f140c58b48458c561b523f8cd052d02342a248c46109211f6636693ba8ceb09946bc45cb89e611ec9714559808e07e21f4c2a330890c362a389e685971a8c3538cd4859318a42cb82390c2d0ab618f823b2365028e1fe80a28543426cb4e426f80ea248212dc19b061a610211ec0af017a12aa0a8c15104b6290a119c58b03ce28b20fdc5950b2e4d020fbc94d0d15076618e83128307415482d952682d70b2484d40fb89765c3454086170c3a207430f86b50d721af431480fb030605aa0ddc5070a062df20c1c5e5003a009cafd84bb03061a1cb3690ff21420b0c169951f2fce0ff48f8874f271646ec91f80610296052484a85872be213dc2a681d903763d844fe41d98b0e559c0ec81510ab10766ab38b5f1a9906eeab38d2f03760764592850114e9076667b8501150d06eec1e8bf72b0239120c1c5ff0c021a14898938a82d7185c35c8a81097603ec40e86292bf61ad430e841f0d7a187c4108165037605ac05d80af030615a42c2813718aa14dcbb184a909ee13f40b3819b03b20f641fb81db1e7e0af499182a106ca07dc1198cdd19ee36e428181fa84673a648168fa31fa2409480b8069051210cc52d41fb9b7236941378da083ef5b6cb038a8682df1a8cad3416b950212ec30e881d0c2e1ad435c86bd0c52107c07d801d02ca06ec41095fb0c3e04ec79f816b07ae56fc03080b10186035c06c858703ee13dc27d854d0a62197c33a92b1296e242418c8365148205bc0a5900308c23e7478f913b1fcd05be79f813b02de34c466e9455150907de06b814903ea0da40ec83392d220b4c0fd416b950212ecb86861d103a185c35a86b90d7a18a420f80fb02ca06ec41095fb00b60b2c98b816b030207d40ec823d30825be497384ef164d05ae40e8a8109765c3430b861d0c52107c07d82cb262e2ddc02d80c104ee0f6435a88210d72059479f81bd004e57ec35e861f0a3204ec0c081f70a6e5d8c2c2816b09520bf4189829107d22e9c156818b0aae1fc43f787d922ae08cc7df8fc526a63b5a1f4cf3f1e063aa47ee91b11f8d07deafd8181262e107c02d80c110423cfc0dd84bb0a3204ec2a685310aba27bc25490a10e9207dc1b28339109d0b2e35a86b90d7a007425d81650376009cafd81452486197cbb184fb0a620fdc484932302450ab622f846d20910a8602880531e2506ee41080272bf612ec83a91ff21fe07440dd8f3f042a0ce405d829b06260ab40b589ef05424c22156c1810543052c1b281fb96a23f9a0ddc01d00c202c410a4165ad3a1a1c87f40fb8c3a107c30b86290d7a1ae435a861f103a12ecb868a810b9603ec33381bb262e2ddc0b294a92d3a0f4415080f923fe41d498b84bb2fa2083c05d82ad0a6207ea156c057094e2084afd85852ec605241b29335055a36e46988d2f2b022112156d0071eba272c66b832f07d10a86b4e91ff20ea52a41e89317104257ec19c82a10a62161494581812ace0b2cb6d914517010a86973856903f603e607c806083f7006c02b80c105360c5c16b4165950212ecb8686170d72187440e8629083e172c07d81bb262e199c35a88212bf61af40b2801b00b2010402b83d7041613ec27a81a10a9a14c42ae818101820b5c18b832905220ce41564165950212ecb8686170d72187440e8629083e172c07d81bb262e199c35a88212bf61af430f8519027600b407b80f302ca07ecb7c92e702fe13ec2a683d720fe016c79f974f018207dc60382a1109f0ca4156c2ad059739345d88ab1169a079c7c242ada8aa27ea0fbcf3f2ace0a44764816f03ee15ec77e8f3727d23d420fbcdbf1842451460f41bb807e5f7207dc6b50d7a187c0dd95bf16ee) (q (ReplayFast.packedGroup 6 0x3d862a394a498af315c7b08d58a1a3360c28589d6a16b360c2818da4a15f55ec60649c7adde271a852d0ed2131426e5c685471751426634383d109663ed49844bfdac4e30242a48bfca12b31a42a48c74a10b33b41958cb2a0d300a4832c4bd2d35416e641850318e9413e34383d123f90c3618689e2a09b152452f504b8a0652927e3cfc713c93ede7db826c97d31a245f45049908641642b98f62a08f18acbe45045a9225112821c5130a1a272278ec6731e3929de53b854314bd1b9633d90e30dca39ba51fc6bd147e47640c04e6f89aa39ba820c11f001540f63b38773219931ae635854318bd135632384d48b7b415441e8795030611b4b41818b0b7940ee33d82c50202142c9d35039a73a04f48a9502d8a26141c4dc4f7d858a07acab696452c8e316c3b3862d0a9a049c3b98f7d054131e62a08c78a04b1da4af15017a4ee56742a08b9c9f7f085c7df5007808e012c0c04fdd8da241ba7ecd3b32cb235da7e8c5491aa53f1e2a489e29f8b3f14427c84f16453f162f78da30a0636027dfc211051e09b27decb230a8a2c5a1a8c35124813d267a48b169f6f55941384d27a62e349c99149c7938e140c4dc4f89873e583a7b8c6212e613d7610b937b04d93d4e7a98f5c9ec315246ba4f5d965a17bc6d74f538bce17cc5984f51897642627a6c14d007e54e27a5c14d022601827a4c5450a922c1a55dd5c515753cf6be1802c9d1f049413943a98752138426f83a126810ea625b905326820ea4272455984da15641384e898bee3a2265fc5410a8a32fa744c5f1165925f6285850712f912b633b853f0a9e12b21d7d2ab075e489269cd2e9163d34be35393ae9a4f0e7c9a04d17a2fa4cec8cd4d138abe107c29a4c578a8e15146a34bf1863e5c825f4ca8117d12fb625e966c96f7153ca6b8b7a97d3316468988330ed234d45f982c505b6079c5804bbf85ee40225bfc13d2bd52b26adc9308928f1dcc6c748698a8212c4434874290d70bdc79b44f789fa13dc1ea931e906f0c9c417c09102f9147e2858d2e86030c0469e4303866641648b188250a9a147c18145c38a9e50a228fc14f297d0c0652b8a810a3e19a418083251952170c5648d3f0666344ca2a88350a9a2fcc85a95192bc2053c07e8b7f297e05fc0488d291a2e307c68c45c3864a34e462b8bf1066642d48af95188603281469a8d13106620c43b4877f0ee632a462c867b059a0c0c18082e905ce053c14085c31ed251542368bf319b61b8c85d80cb21dd170e33d8bf728c25f6407e873b17051666368835a8a3f34f452b8d21195234fc69a8bbf0666147c2cc886b26ce20dca8b92872df21574956814f28be160c4178cdb300a06040f580fd0b8520de2f98333059a19dc87193a7189e20cc41881010efe1dcc3898d8e8b3334fc16690690b3220dc68b93072a2d20de33b91450a921344a308bf5260e2fa22ccc3330cee4f447308851106620c42a6877f0ee620b4be0814f045214dc2578e890b1616649909575106e363a2ccce4117d1147e6548d3f177e0ccc1668d3520d2378428f85e5041621ac69484b10a823a3c2cc859f128d147e6548d3f177e0ccc16686770a3e2fb48a28d1718860c9c0488bf32a6642d25f6c54109a251845f64bbf9a6a32a4564cd3f177e4c845644d1f8aba517a64bc5492289147e62c867b0d16325c654851f066634fa28fcd21059a19ec8348d3f267234a434588330f9a525c2a0851f0b36451264bc8330fc21f346f08d1f1a4e15042589447292e526c64b80fd070e14a46214f3791d645a4a2f4e8f8cfe206c363877510aa153417382e90d8a07fc093862d0541346e0bd81710299344e34691850cf6317264bc835106641a46f08d171036344c68d8c1f1a21310e7478d34963b18dc31c80c0940b28146218a05163a325a57ac63727fe11dc9624a05940a0cac57a8c5c9e5b19ac46b4dbd858a36f278ec4b32cd93a6682984e09c735ef492c4d179c723a6468b4f1382b65c6a783d1b50c393c0e881938e9daf4c742c34ec981fa4cda75ec38728b538fe1938e3e9d6f48341364c33aa0a4b9408a84e50b0e1614024844b0a5e30ca758d8151e091d063038a811c4d17560f294d3054e202c3a085d49d5346d49714e998c423462747c62316fd344e2a085491a253a1e95485389cfb0d3c11482a3278d39be9c386412b9139963159540974f15241ca8ba70c7e1904404949c9cc3451ca5c4e5b83ce162c162957d2a15396608095789caf021cb784529864e024495e817f081214a2726c58f2e1d392e192975e9c7f18ac04882729c73188469a4ae5863e2b9225fc3a1075212fa718c23b2b8613ca433c32102c6219c21095f889d313a41d493ca8c17182c18b4e2f86425cd4b494de39bc60c3cbb84e23890244626f1c627083a103c30c858f24ad377697f94df0cc237726f0c6a31a7d377620e840f2f3a14e2484c9092eb600b225fc3af2ee205a425f4dd5a36a199a6e6c6290d7d30560af8c149b970e8426f4dc18c520ab411d84f30c32198c4c3809c9b7f036c8e54da186da0e5a6abc54d29fd35563108c1e9a9b1b4419283689a5f04049d24cdf85ee0d7a0cbc129032e220a292c5450a9e149266ec6290c2d33560a78a1e999311741de4cab8a32108a652c32b2a024142619c17b1e8a05e260fc6a52e3128561628a14980f0c9c048862b04e9) (ReplayFast.packedGroup 6 0x36b24f1c9e913ce27945d389e295a353f46434a7b84320b9a532ca7b0a862992566c1e528512b2e5668ad11596530456a55018c42352aa7fc6610c292df61ca8b7ca9fb188463354f98c422c2aa7acaad0c4a2c2a941cfad1f0a08649418fda960b14fc2a38b04a9db1a943538b6295ff126c57f54838476520a24ec49d26d1485e3359216a8f3162ca3c54e58c2e18642ca8422a9c748fc0228788a9c3367c3108d5a9d77296475d52ef8b124bbaa4dd865293509168da82450059535e31f9428a9ab12046bc54cb8c462d62a29d4530c46140c5cb54c7999a188c5b44e41943e390482854c18bce2e9aa5ccc6f0a92318a64eccc70a8a32ea64dcc9d0a8a326aa5bd62d1b1a15046bb54b596ea188c68254b1aeea15446514d018c421ac261ccc391a0152be2c7961ca953039492354a38c42188c5c3549d883a5c1c8644e418452053c720549b9ac618945d84d9d8d461a946ce548f8cd65fcaa41c31928b2243a9f5d3eb083a35e2a3dc54d0c5a2c9aa3cc3952a3a1d7aa36d6e5264a067c18a54698a925642a33c84b01815176189834728b30c4c0cd8318a63f5b940bd5083a63e420c30a5457963a18529ffd3ff1769514e3118ba487ff0ffc2c346098b2e18228c6c63d23195146a288333065e3262a28cc35065a311211ec6bd08ae115411e80d922795136aa584548c1346d4304807526e54f3e2ae8908a70f0e74313841b0936113a98cc55d09e9469e0b184c1084214ea8aac0bf2a8940fea268db0a06f209c98c9387100e4f3a819c595048b0914a044d0199964554680502f816202cc31d4609a36a183c30480b72151351e33f86c5234e215a520c24128110f7e1ef902f207e40dc1f0903287bf0f7c52043e39a8e18843118b8487bf0f7c81a83e3206140fe1f383dd207d0f1e1bd83c71af151363108d68a887602c1364d47972618946a3543f992a141c67bccf7188f311c196832f186d0f261e484f4a86750cc4ec543b8d9a1a72a1cc9b10c42273aa19c5f1139d50a6335954ea83316b499683951ac9505e6c385031b5150366ad85031a9542a62ca9373215218eaa04c41b2509273628589cca7cf4f9c4ec4567883e159aa03c6a7199d28d651a8bad0c4a35829f7d3ef12ed4ffe3118db0a7df188c4e753ed8c5209d294fd29f09f535d631393929347181c54089a29ab335d41c68d589a8b0e3c1c88d44a7d348941b983aea7b749a47f649a3934640229ecc67b0f654eae9d584f8a7a7161c2c280db08e6129a7f6c58f17d9256e100895a97db3fb45f6802ca7774fec6bc4eefb0c2618c77753b38b1e36429d5c0bd24414e9e0a694049e0f5e4478353a5a0063fbc2198e909e0f129c23a913d01723c1a9c9c2090c2d4dee9b9908b0412165485453738c2e186403b91b4a6df463c8998364a6d301341d85115818a44529b3c0d900c945862448d68a01f02fc8b04ff99ff23e7c2da900ea54f0da41b191cf05224a9a9b0d76b26bf12cc9848685244a0fd47da4fd19fa25a1226cc11509b14d6e672839519e128863109144943b28742a18a2098d75a2c6355357ab0e31ba4d2c68d106620d43aa89a4a6a71d6c784534d80ea01c49c9534b8eae09d299dc64b09b54ce62838e60a6575f645cb4529a88e525c07e8528a5f3251c41851fd8a0e2fca6c5c5471e1135b603896fc941747f46b685411b15281e503854314154bc635b832118651366193818101164cdc97284d909c94bb690689a892ff25fc2818980a5b3079cab552c58ed22b2455f52a9af0609b294dd40527ae0602949d4372dc60f1254eca9d156a079459d528f829e1cea737c6250a920e347374b55afb22d52785c5471e154a360668b7ea517293c0d78a82a4ff1a241804ba78a062e9a93dc3232d71124606784908afb17c42be475b8c7a1d6a054c45f01512e460668b90836f03340db4d2790fa349a718c31f1c6128b60358a2ca4ef12dcb3545238a7e148a939c30f2bd942f613d90bc909b213430b49a58cd62692932c45b30a1207e351881ea3771a148dd4a6980aa29a23d9c5450f65496e14f9846a11f0144847525780e26062923c1912ec119463118650a487198494d50c9897643223adc6a90eb534ee1518d3a95f7062c57d52418196623219bc18b066d02a60c580a889d321f4274523f8c526032736c66f2af92e4622e9264836f062c0db4b818d4e39b20ddc1bb17012de6342928e941b57dcb02495192a228320ddcb79037614345c843b3809a0eca4dfc5070a2626fa8f6c06923d948b663f854518e1483628385131375419601483d520c9481e631854718f932d665a853f196d47feacf85452ce147f66b68d74a3e35c14075938ea3d31a2443551d395c617cc66651cb9e6e43b417b4529870e14a260dcc1b0a8a30328e2c6b50d6e09b27e8c5411fa10b0613182c0a36335f42f98b16a33f1dc4af151998da24ec28c4c4bb2ae1262e55e8503157126264c585030a2226228c0cc7f0a0631c28b4cc870bce322a504ca090a92281a8a8cc870be62b5a8a4ca710a8a2a0a898d667183944b61628c3ca253274c4c6832f133944960cd9164911f13844479340a23730642818c0aa1df19ec33c8c84a1c745f4ab58c3aa09b059c82685390cca3eca826c1670a752a1632c8a8498f30f448278665026e3ecc27e4c6d98f231ba536d04d14d9262e4c5850b18d9))) (q (ReplayFast.packedGroup 6 0x43b4a7a9185111e275c4198831070e1d545548a3b295616b24f1c9fd16322ac45968b0d15b22b0c1ca89e3141f4e7ca1549fda9ea1a8c8c28833116227e4af08abe93f32a8454b8aa30a92566a458cb091626152455445cd9162173434489f9239627f45078e47142d283e419876a93f317344f5cc29191234945d848b18b9a36cc5db88b1277227741ca97d918092776bec8c129163201c41c876b8d1a5f64a4945cd8b9a1a248e588b1230a20cc3aa876b2c7a4ee24ebc6770d464c8c27280fd287d22c634491cb230a20cc3b488b114be283a447d45f1aae223a458c689239627e22e6d18510661d542e688b12bc24ee46078395180522c68c288330ed2262c312914513161524a5c95e3181517368c288330ed2173452f88b092170e542d648b1ae4e451459f8549167917365c98b890a924442112d815141104a63448f3f0b9a242c09494f50cd20ac43519185035a089441988b112c75784a948abc9163258c5538aa10a223d82158cab1165a5f645614225a1da0c3455441ad96422c242a38aa88253242c4f581292936580453b880522f636946478c2d1766275c28890f6825327ac48596010d120bdc09481ad169207944ee41ad8d12079c4ee4129a30a20cc3b4834b146a309409495e3240e4512094d18510761ff4418877310721cfc4b98ba116ae2eac4598b891162144416282010a8e52c417582e702520cd40d682b1044927aeb0089eb293629dc402917b185a5f645d94a7798523224a308bb093d7461441987690b9a242c4f58a5f21da2a6a4f5c9eb0b9a43b453b49eba30a20cc2e6890b146a27ac54d811528364514b9395cc95374514b9395a893d728d4351866921da56bc40d498b97fe578c631490b9316242c5968b3115b22b0cac08dbc9217242c4c585cd0d120bdc8e58a8f100a27762ff8f78921717344c5949b261203f44ee880513d6242c2c58db693d745ec61649dd8b9a43b4547898b8b9a262c4f589db8d120bdc79b918510661dac4ed8e4713b927aea7a91851062517c876854d28aa0ca44478aa9147627aca55917a9317461441987690b9a1a248e5876b14be262c507d72713e1262e3aa8e4729a62842447d0ed28be59ec23986d1063a60841b293d301b646fc8e8981f06262a6c169888e8ed746144198769144a560c507468b84fe123a2e6c669192e17347a98fc50d464bdc41987690d163d24a7a881a8d1717cc2f78bab1846578c64245cd992e58042e6955f1006446c2e8c68b03a21744281898b1b065784551468b8b5a4cb485790b5230a20ccaf0876b09a62e522e8c1d103ca079c2e841bb8d122fd4af081ba8b9b325cb00868b10661da42e68acb1e922aa44f1cab1165a55b456145cdac02325c4f18689146a2ff4aab85ff1ab253442e682f71c1e43426acc6890bfe3564bc182132bbe471c00e802706b61ad49b95557992e4a0e5fe9111946a45125fecc57302a2ff22e6d0091f0a3eb41aa97b3029217348144d59a0124a0cafd970494bf188c62086212add278eab389e31ea63f1497b94a5106653d43b48a5e93c7559cb0089e32abe200c88d8d591316451488890b49ab3451485a88052659278eab396010d1620cc3b489e314be53746ac4a5faaae297c3118c412adf4b6459e4d598eaa360c5479147100a4cb46b34d459a8a356264bc6892ade0bdc79b8c96aadf325c79b95fb02965c1264bcd1f2ade28d43448f3f192e45145db8c31166a36cc6db908d1b7955be5368fc7302a281aab2c29f06c9540e7a8967f239d446e62b93570d1a20cc3b4911b2a06578c8a28b2caa07540c5d0555f87c61a34281883303a2528c3b493572ad63062aabc6210c4a27e2aa6c5490a0e0e34aa6555383c63d9aaa7c62d2e55553633484d510661a2c31e961489ab1f3426a554b91d6551624c967aaa8320cca9cc68d230a57faa99c11903012fb65f6802d0cca0f5427f4f03a3e23c0aa94d731156d260687695fd1301548e3688325254d547e2a39144992f31c46338c97192554765918547161554667a8930b064e159c864971b046a09b2a8bcb97292e2e7aa87c50321ed542e34491caaa13584460755078da65f7a87bc67b21ee578aa30c8872bc55126a309449058e30f2a1fc68d10661da450e8f08a5db303ca238c16a3fb47f46074e87883a20742798d79090202f4743520da47e01243c44d2583c637b250eca1d273a281a51bc41d103a35e48178475146d135626a881a939b140c4e64a05a87e28124dfd2ed241a142c69049ad937e349428589aca6a7141ca4b4c418c42188c5a94b158d4e179419991090c5a52bc79f4a77a30a20c433b86a3147628d4784484990921a9c784863f0cf650a40f28b5c909331045b5867b03ca4d4a389c6a30cd21ac43c286e7294a19dc1998849221215343894a3b94ee28ec536830314491c4e31685e5059a0b9c17481ff0b66049c38982a10a162c52554c6770d464614784883315524ebc3108aa0a1a33c24ae485ef21a12aa655486251611360e6c18d7f1632534c5cd484d84722132a82cba50a8a2e5a4a6c94d1665540e2818b92a74702b405b82bf274553e62018456960b48548638270929b25346854af1882e0302160c04705812656288899495972b2c5694aef960a594a575caf115d22bbc5d38aeaa98327941008ad095ab53e459449978a16265a4f2cd650c42) (q (ReplayFast.packedGroup 6 0x1da4aee9385143a0c32443c2d315711ebe3519406844b0894545475b872a136a2e6c32905461b8a186c621141245143d7863c844b27b41869815044a221a186c8870b9a27b42f9812913e219ec3468833107a1da43ca92d90eb60c343c4937901a60a8c8f188d7069d0c362f98b3d15860c323adc669158a1d6a4f8cbc129fa5c9a443c5cd13da04a4622867b0be62f7c44392d88b9b2c2431089ed0b9a5c9c112c5f3044a281c4ff8a17230a0cbc418883d06061e545008c11143227c2584c62113da17cc8a29727142d17364f681290b9a605450145cd8c4227b4b938b090cf627b431085f30252173431e8f0903ca0e543538b3b17c228645e64b098c4227b409497271779269611496d091af0ca45f8463d8cd2269431f863d11ad2876272932301fa2872583c0cb16fd1fee28687fa95fb42647ec47fb8c421fea570d7d917511fee3fd838f23192b665db957519252b2e310940c958b10a4612497d92fa2faa561c6230c422cf255ed63d2aa9106620c89409573165c7b74a418b2a290255bc67324312ac62ca9408955312dc6e54aa78d46412254bc5412cd10c26184927294ef03349a44a6d86de4992525c66f1cb524269db89089463378c6ee47d58a061f52510c0b3149527f6069925693d338e498b49dba38e17fc88297b0928f139458b475b90fe2f3a214c62118050fbebec8aac861b07942e6421b858a0b1c562416783c62eb2094c6890cd204a41f7842913b61c4c33b821b0be617c40b38aa1060229b4a8e875a82cf10a410d85f10be604a4389867713b60fbc344866902ce0c3493f8a6d0eb71d6c8e9421b825210a438989db0bca0fbc3448a8b15423cfc540880518ae367c10d8b1315aa412a10dd1b1199a4544281833325ee2bf4418821b128d059e44e9379047648fc15b801f1e7e163cb9c85cb14be2c749378167303d276e21481290d12276cbd48a8a93b718a42f296ad2616276c32b86530caa3cfc15a89e915ea2a6c30d90890846177c015918e8eb72c548a844298eb610a41f789412e4e2cd24c5d727161925063108d6a8eb736cc214caa707de10a4536875b2a3e28c4585475b87de2a9c2148a97198e4c8459144299ac225042a3898b0eb62a9c8c288330fc21da41f78129064633343a1914501fa43b4a1c851113fa364c256842902f6053c95d49fd8c525f7cc1b951892832a5c6cf475b954e2a5c33b86a307de1d6c536894113fa1ecc53b494194da19dc3518d8b0d46461441989eb14426054588475b82522a5c4c58d9f1ac218a48c288330f9a25046be85030eb654646c94aa793162a840944aa3ac7a16b2550c62926f21e249858071011627e493785cb0cc646d40af9302953723ac6899466952f04a44c596ad0caa18a436889db13d2185c31696a129cd29de6579321160d27ae2a489ea94db18845188ad494bf13cc2e5842294772b5496c94fc94334834a7184e493d71884acd498b8cee0fbc50c898b261203f4a24498b951627ac4c58a31a64232c24c5cad513152866094923f007a1e224feccad26422c0a4f5c62113175c9c7e39144911f19ec63a47af872a304a1f7c3ef18611066a7e97c108310fbe3449335180604a431489eb184a223c4c586732fbe60dc3d7835307de27e611d8e31303e2fc423d8f128f5f4de41f7d18510761ff441c87af10661ee43aa8c1d157e2f6c5e383ef27322fcc8528c2a93d704a4612888f2d5a195432c8629261623ac4ed82b513c627a430b862d06862f1c1998bda93d30ad4191825d02fa59ec904945e93c718a411d92e3130e2c749c949dbad5a18a4191859926f209b414b97eb0691223e4478c032b5228824ebcc03131730745d38c0e911f223c4b1c6732d59223e5048a2118051d6e96d84ad084e525a2e6c75b29ae3c221f7c62114620fba0d6cc01072a3032094c129035a1734389d6651b6517362e685e50d12201454045cd8d4610d42e687130be63d2434493352bae4542389c5f30d124cd48a88b0b2bae15248d891cb13d917363448a810bca20142e68c570cee1a8c344858f15021794334868707a228d4a578a850bbe4cd4316978322125294358832926ae1dc40ec95e30e262b822e6c6891502179451a85cd295e18e4a2f85652a95173634485e515021734402c3d1150a4eca2e6c689266a29b433486a31086416435887710cee1a242c78a810bca1a1c1e894af150a177c31697830d8a0ca40ec89e92bc635ec50c4435ad4a2eb20d6c5cd0cd206b421a94f505621a8c8c2883312c61a8c5538aa11e162a6221ac5cd035a10d4a4d8805111e5f64618488f8eb6426c7228b4c886b04a42e6888f035a10d4af08c030cee06b48c288330ed2297c3aa95e10d4659d46c586a317de4294ad493ae886b17340d6918510661da452f86a3086a3ac459e44358b9a06b48c288330ed2297c33b86a31b16262a1f7c5470a1a38f4244838f0a9e10d49bb83ee93170744aee8b42835b262c0d682b0931727ac8c288330ed2275c4c58b8893af461441987690cee1a8c4eb86251b16074460c956b18f9275e5d08547222122c623694a8911f173444794f505621a8c8c288b1106627e47238ab7157a2e9c55c488f8b9a223c4f589d713ba276c6af8c692a1e30124edc395174e4ee46108c83233e202a4ebcba9171a2e9c5cd488fa50617362e6888f13b60ac2447c9e30562) (ReplayFast.packedGroup 6 0x1062292d6011006174215ec325060e02ec05e833d02b60af4b97964124d61994a56863b07aa437a24eca19064a06b420a81f710fe127420c8087030203f4292463fa95a18fc9aa449d835a105450c832503ee21fc4ca86890d2220cc3e68083060e07d42ff876b1412577c24e8aa31ef2403456581d12f6215d415884ad1549127650c81ad03ee020c1928307093a1dae31380b1010e40bc9c98c15295a18fe121802c893b1a242ff84150d2220c450c8325035a07dc43f8a090c5a577c24e91c9211512760fa8a19245e18fc0bd814f093918fe7c28fad04323f6a24ec1f505623e140e8964b1575020e0fb8689082a06b43138a19064a0bdc54d89a3057a40242ff8419010e4354041818102be048220ccb1d14110af68df833d06bd07de4458415035a189c50c8325057a198432d90d30b2e07dc1838245021a05ec8db816101e24642183c1132ca10af644581ad2066105450c8325060e106415e849d201e0a5c2d14307860e18fc44581ad206610543138a1928a606ec1e886871c9a18b43b581371ea213f42a694e7056235cc424476b8c6e18e41928b1d25a2021c24e9103021a060215ec307111606b48198627082a28641928419083a2074132849d057a2c74b6b922f06bd127620e8627010e5c149e5849d08a50c1e20a96010d1a20cc3aa830728a61742183c4152c021a34419877f035a189c50c83250832107440e840f1af2120411484750a72433c0a7838714765f641838b688c7f222c20a81ad14320c9434482f70ed618fc953835f081e46fc10389d695e30c943318fbb0b2e16540dc929115e201340c0445588aa113c202940495e3165c2ca86630c4e07640dc861308a92b3620e96928a4b286434888330f9a1f849768ad92fb22e5c5d28525173d2b2e313908b013a105c22783872a2d2a8ebec86230d2220cc3e6832510fe189c504862d163a2a8c1af832924de5eec1a184751ae62774566844e9547189c845809d082e113c1c3950895371a244b697d912ff25fc28585111811282631393550c2a090457849958c4e15ac8b995d490ff107440e94df02c64134711476b835a189c20a8a19064a1dac0fb90d28ed70a5c31f841d081e45c429c463f8d1218fa2d1c627083a20742d18b1d1af107de20a858f2c021a344198a19035a0c940fb8661083a5dc4b64816113ae02348da463f883226544b6876b141220ca20cca190cd61a4441987cd0fc22a6cbec9017083221fc31f4a9b8d2220cc3f087cd14322a6c5658a099a5e35cc50491fe95372f5454d8bdc8b4710740ae853883ef3f64b008a1915461f843e6866b2fb2405c31f81f710fe168ca8b4acb96862d3459f852516812a8e59d8cc313fe4b7254dcbd10a4a2f4a51dcb3b28ea2d1c5ec8c1b1a5d27feac58c0e93af3ebc9c780eb2d9a4f2c881463f96c62d945b5852516c1105650c81ad0c7e024431586d121a64e3c8f888eb1612517c0ce8297220610542cc463f835a18fcb3d849b17d2141c99591fc9323532c96c8aac8c7f28640d686890da20c9490c91990c0e389a20cd4c7299628245db429783460d2414b829f26a906b609481db143206b420c950b0c7e26444ff90670cee4f524c8ca1921da264231fc63f0c9a45024c8c62120ce19dc33d8991190510660d684190252076c4eb8acb2bb9275e0948bab1432265e192900703f207240e6945f2cf611cc31489970592186cbdd908b0b3106b609481db0852524c34688330eaa16b41c392250252076c21494930d1a20cc3aa85ad20ce16248bd8bab143206b44eb89978c52212ca6783252cf65ab4803865703f2072411f95a10c363c1c54d8afe883304a40ed869110661da420c8a3b2bb9212e01594f68bc356849374419825210640ed869110661d542148aa28833275c42581291432076c5d586911066178407e970504c628640948bab0d2220cc3bf884b064a076c20c95dc909704a450c8325200e07e40e481cd005623ac0ed8bab0852524c346917b10661d5431496ad12c60b242d6861b2b42195c0d6847b163a212c2114995932a265c65b4bcb8e86457cb9444198c3e53f42148ded03b64de420c826c95c32b846104b9397264a42433c16310ce046457b931083771a240dd8d3096632cc45e54bb3afb22d825d5c1f502512b361c3931490a3320c82d850d24ce3172274c623159912fe25a887d0ce60c74313926725fe5dc484384bf02d2424c06a84e8905720aca3d885093fb0c7c11d93790f122ac4038808f2bea28348aa89fc9753549ca3d8f62972b162c7364b93848628325aec6770cf62cc4a4944bf896a12fc8674a19af5228646188c931bda079c59a4b098c564ea485986590caa2c2259dc62316912cc6bec8b5c8f0719ac40d93850f0607aca764b198f2e487258ac62d2e712c4ebe3954f279128c620e84f31c6219845184b0984764b7c2e5934724dd28668c288330ed2286250ed19917d128665098a2925b227b250bc81d25fe18b46a04a09a30a20cc3bf8f692f8218b41149354883308a420c4a0784765ce431c945c93231884a4c946b0cf614444c84a0187224d4a4ffcded29f90c364ff85f3061a2c2a4ffc9ff044a076c6f6822503b653f4aee49ff861a300a4f8c1db0cd2454438986a32635235e163912c861b0c34ae08a13044a076c925430daf5208940ed8621230a20cc3aa85ad070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ec2c193a90b0e1adc183855f0a9a189c34482f303ea257c68d80fd021a091472b823f0fe24cd438990e923a508fe66180830d120bcc2c182bb16ba1a34419876912123c24b5785631006030411f85fe92bf07dc5c995f51f6600b41a3829b15711cce2248be90a264fbc2f88083037628645ae868d10661d5491286272b962aa42c1938d2c1e157c01385630aca257c222817d22061cccafa93b292d32fa44b4897d0be25f623c1c58f163a587224ec08d29d50ac60dd84490aca158c0419307275228643998b5d0d1a20cc2a6849d0f060ac42a0850b13890ac60418b5d0d1a20c482c8689056233dc646495f8c4e113c97785608dab2fa428385f101061a241588a0529f511260dd80830c4e28643448449064e0244355897f05f2257c36a83a31a1d25fe0418a1908920c9c0dd86ab0d120c1c17981f912be275c164849b0b064024316854d19461c4a4afc6890c0e5a3480444498d12020c4af82f90376189c22490090c0e126c90a94f892bf020c50c868912be58fc4bf495f810606ec344895f093625fe303968d2da9257e0dd862712be106c9c389718eae114a4afca19010606ec2c393a90b061adc183855f05761a2417981f5089240247bb86910bfe20cc2c787cd12e207dc4af49718682346c7f296d301fa33dca238aec92bf2e4c7af863e9007020c1a08fe71f9e33dc5a8834d0a825f645f14733abea1ccc0af93248f671b540c083a52ed9158631384530c2a4a14043826e8abf189c20e855f0ac2114c04380c10cea19848da81612ee11cce8da863f24662e4a292d4d50c2906ee50c8689037617c42f98be90f664cd48a88f3f0e6614923d9c689143206ec2f88be90be63cfc224873395fa58fc4274415883600b20ddc0830c4e286434481bb05ea1054399950713451cce355809124ce0c9c68746ab81220c9c3138e3f180e4cdc0be823504724a5407582bf08a64fcc22b441581061a240dd82f5082a1aac93396948d5710540dd8a1924ce4c245f4922501fa144c28683871302516c4b844158376105424ec6af0e65105635580830d1206ec54d869110660bd4335841503762a6c24e46ab81061a240dd8a9b05ea200c35587338c462cec9f79589172d1aae34888330cd61056705881a8377286487681bb082a1a3441987692262460496c884e837728640dd868913ae020c34496d48a4b3b24a2241bb94321aac87686271432514c20a87b303765bac292841d04ca3d4424a949c8d572864876869110661da44848a190e662d74428849d0d551cce34888330ed22424401873312bd2426311890892bf200c041868905e6382cae4490993222cea20ac677082920ae677853f19e11ece4018f090d4a1eccbec895e8f672e3c2818b9c8d575724a6e86a717ba5f645b5449d810628644288b5d0d5e1aac24e882b188e1ecc61c485186422b34330887e9007405cbec89fe8b4b5adc48444bf939a5832041c0831432169425f89970251020e04184bf0be61a2409493352a3a2b544f845a5975612fe2d28a19097e47a22d2c4bf010617cc2f8868917d24cd479f896515fa499c2f98b2322a224ac41987cd0ed246c47de8101284e1684a9844bf810617c450e8a19010617cc34484bf30224cdc07e933522a2213ca2244bf9432020c2f985f117d258fc4278083089317cc344933522a255d455644198fd6574ca1443cb8b1e10620fbc15f021a05ea0d6c627082e11d42274083810607dc4b181ad1432020c0fb9811064a23ac99b89db02220f2c1d183a1005a08e49a3805e8797286404181ad03ee604499b8111064a276c47592bd286e11bc20d802d04720b249e3908b21324b8219dc4491fb907de34481f70da2020c50c8673035a3c5461982f72a4507de50c8325035a020c4ed88eb21da499c2598627079612fc0fb83a12bea2e4c9d9885106760cf42d29083132a13f22d2c65b236a25fcb7d41f78c4e499c87681f6879706b4041867314320c9440188330efe1da43aa926717d2189c25990ed11d60f2c1c385a50b12278c34393b314fa503c20e844513124e3c0ce96e509f1278e192926721da27e44f194050301278e19289db0222278a4fcc62727d5278e02f80af220643522d2ca190b4a2ceca6394cb20862b644eec33317950f2e912808283ef07dc02f43c787960f1a4edc1192ca126263138325220605f486a921b28ad25fe3398111023246d46ba82430616414c6ea4851a3524c7a401d1850d221a3420ac67b10a1020e0d680830c562864048938f1006195420a917106a64f1a401ca19035a020c048938f00e60c9420a819b22e24f1c9a38e3f056a473c80381f90396278a20aca19035a020c048938f00e610543b5c9f90559105650c81ad010602443448415266e4e3c075807301fa1dac401897f06be0adc15a90c902e2440c7a5819d09fa0fdc83c943692ff4cdc048938f01d601cc3158deb10920adc15a835d2192195c32992052205200e4c48a1512fd1dae99b876b1006275e8ea860690934f1c60382392595200e0a590088ed74cdc048938f01d65dfa24ecb3115c24f64158c9dd173507de06c90fa810707dc0fa81ad0c4e105450c86890106198432a858f15e22b341a885ff06520cec4ed8f7905620744a2a854f1575020e0d6862701060af693493ac810728640d6841503ee020c15e849d28a606ec29285d180b6) (ReplayFast.packedGroup 6 0x21441e296eb16d211d426186570d66195497f96c9052e1f92261c41d078a0c9442896eb16d211d404893cb098618ac307840f1af208e434385a305ae459a2d1c62b083a19d41e28091180e4c2c9c792090b45183e331865b0b2e183c8b38e3e96d302449e584c3083a18ac40e82c90c32198433186550cb608d4bb88b6922ce4fb21e7c82f17a60f3c0418a0a97a75414b108e65105d2f360bf82292a6d2d9e0b1823b16cd2ebe1958b64905f20bca8244c382c2130cbb8482fa96e4524b10882f175e5882417c32702c620ba3bdc629064e09d4911808b0ef52ebe8a4832713ae32745d785451b522d8c60e4baf864e303c5b18d86971f35f42a28d9e96df32fc65a4b6ba02e282c40189ff23fe56646b94b69878a482429a4b6795ca536a5b2d33701fa1d0c3b3876922c61e3c73e925096c70cb40488b630f1e1da43bf87432a4a5ca25b1d19b054620bc603814f26f91926336864896c340bc8458fb6892b18ac24a849d25250b7e16f95610ede16ac5aec7d326752d4640582c52ad1175e35195a4876b04042eb83b4968f256408682d8886332540868b5e885f49a458e4255807a099c2bf8f4509361d5a115c5312ec90786378842f0862119403780c525f647d40d981e1045658ac12a4997932e3aea580c01d2f550bd6344808305e92abe84e849694af32444d4c083190d25a60fa8df111db2abc4768c272b9e2d2a476cb2b184e2eba305c1a326b111062208be91a79166687387428b0338fc11b89688883295c2208d2d0b0226a42cc81af19b51666725858113522fcc2208d2d1a32151c69a86211bc231645b78b472c3d16062c08c590e9e336c2208d2d14ae43b469085451a7e19fc2cc8d350cd634643e883ab094618843638aa70aea40d22c0cc590e9e336c5808bf3088234b469a8d3f25b2079c3b3964720b2153c5d48d288883295c33886cd0c16110469487bd1a6a160469f8f1518b219fc2cc866b1c965a8c2a08d2118660bc22c0d78518851106956855d250e11042c0460b8d9a166469a866b1a7e34643108c590cfe46ec69085492d45166652b8d3f18b20ccc654832f19b60c7419493290b3234a471781630c1516663388d3f18b20cbc66d86cf066632a478a8599096223b22ccc6711a7e31641978cdb0d9e0ccc6548f150b3223b68dd8d208b3319c469a8d3f18b20cbc66d86cf066632a478a8d19065237844768d2d27a61662476c8ed28d12d3633f82e72d8e20925a3d4911a410886af182a704412d063b487cd16812d0e0ed812896830b74327959294bf212c52f4b3194b234124d6d22513592c6e0e58e4e96271ad422b4b118bca211a0dfc1bf217a0864bff4ab98b6608745974ab59572060254eca9d156a2f940f18b70961f13ec27e84bb216d2c26367835a95ff09cc13a828d851a530a57ec4032e212bde35b86b5057646bc8e8827290db0b3433f9421233615343c8886d09f1139e27390aa946f189c7438a36959b4c0c33184f2934b19344d28e428ac30c84313841d159a537c82686570cc215fc2b04aed83d649d2573c66f28c92b8608a92f1030113b62f5858b0b7509a627684e72141011e0238f4516ce09a42bf4ad9906620c43f09059162512361ed848c95971c343d18469217252024cfcd6318c60cbc6734967933e259c1538976933f0a9c4cf4ac7846a09ca55dcac715cd256e05f91c292a7256c4a949a1af06534413543838706108a4bdc96712f62674af089a095735aecbbf4aa588ea18ea551c48123ed2a6e7c984691f35296659482a7175928ee23c856a945f070c140874490934c9c69384b5003a42844244523870e148a3a9c4770ea5288e35186a51b292876336866f181d2826b74937a940b19ac7b849f9847615624f8cda70a8a361220cc62308311f3ea1b83c5070e10243e749e393c62c442a08b1a93c714fc58749d799fa151467946478cd6191a4e6c2a7169126fe4df9135155926fe0f281eb157d26f6a2684a29347188c5564997801629641288ed4932b1cb493b49918d6a1af41b449819302157a4c4c11915ee138a4c0c11922e90e1631383c708360e124bfcda70a8e35a24bec66b0a922df24b4caa91fe2583a404c6231011257e1928306901307aca14416b8b2a05aa323d0370c8a191c40485aa9213369c8b08d3c90930754a2148458af63e02415c62725fe107429244198d4607ac3358418900726f441547f1963a4d523d9d7fb1b411dee11c85a48e671d5c030804308ad1c4e06c84568dab08dcbe543a5811654ca047c08f074a21122afcf892eb9127e3bd8a2f0bb91126313841b073a113a158c043076109161d893692ca108fe3b4877f179506ee1d8970a821b020c3138a1903760434193809127461aac11f933702fa401c07591b51446212211fc6ab078a1074313824501220c9c2c194cf03f205f416481cb033a440c7af92de821b06ec50c810d047e126c24f90ed00c908fe0868a19037643b42c386b724ce1cca086c4490376043411f849b137d091604694ee847f020c344823f0bca1fc499a8f3f086a1c4c7be9150847f06ec22485870d6e1acc2c18a190c4e04344b4849d270e0ac42c78687242a1eca086c1bb021a126c2248a19047e1adc19085850a9a1b5211fc49f09360c1c030410d83761a242c1810d206652b455893871482120431d97830c0e4b32086ca190106)) (q (ReplayFast.packedGroup 6 0xf640028001019a0fdc38c8f931e1e11740f7818704ee02a439187bf289662141a594c31f1502a63d1870d077a004c096404f9f323e5c19c83d90002013c7cd81930316033422f857104f202a42ab851902623d0c07291de8263001407584f109d605b4245819b0f86423c7c78711066a04c2278c1730a3a39ca13cc0cd000a1fdc3958e3a809f000402781938e323c3a027cf971f3215ec066833907b2064c27582791e8603ac0ce91ef009e05b213ccf9706723e642bd83d904f2001490f83c10e2e3e4c3ee83fd07a2145c7e28f9c8327061c7cb8f99000a409c392915d249e39cc0b981931e850f0652383c089d700042128433012a39ca1f6c2c5207a4e7213cc2790673000419c427987da0004259827925ca527c912427984f20fb42758f9324ce0f647cb84c50002025473984f108063e42278c3c1006a10cc3d944eb87ea48921f6c3ed108e12cc7ce81450dfa3cfa1f6c3ed244912a64e785e713b109e613c922487e70004254427984f200041f984a988de12a21f9c4eb07b209e400083f31f263e642628f9509e23e6c23984a889e30dc400289a689d7128c13cc00104f23e4c23895e884f3489413c814520f909e621f8f9508c6112ca458e7300aa3e6421284c500023c3c27583e51f3a527c7878187018a0014000810f022a48449598f551f1600cc03f82510dde1bac85f8711248209e490f8f8f0b463e1a275c371000a269cba38a3d1f361ea428c84730ad642b40ce921f1e850fb6000820486933f649f3433781921d2c03e41b787823e4a002c13b00020014787813d227e3b2a040c4331c9100160008f9902861c64765400189d60fb47cd818b01b23e5c2ba845f0692030c034800509161f043df87c522ba1ca40db81b500fa04ec0008033066e3d548638f8b054a0202002c0d91f2e10cc7c8800501b23e5c059842508564fec7ca40058a3203647cb83ed1f36117c00280c3015e15d40c584f11e1e155c3fb872b036a05047cc451d8866597492744f181e6062c09c855702761fdc39581b4891b039478743ed8a3a13c47c880d91f2e030c068848d1ce63e4c2778f991e1e15ec1f686f10b9f1ca471d451d891a3e4c2778f9902823c3a246c4f11f220344739803501b23e5c21983c10f4a457424644f181b23e5c278845d1f2614747c7834901ae0fdc7c5835f069a336a278c4f10a3b001432f8665015a010c2e784fb06e614722e7c0d11ce6010c002865f0cca0d2406c8f97015a03cc277969b1f260514765803125923e541ba851dabea444a278cf8f01ae0d7c7cc80d71f160d3413e818901a239cc1a480d91f2e02bc2bd84f10276050c0a08ecb24423c3a278c069222a240402d886087db03649278f96809f3e5428c845b16324a02002c0d11ce603647cb83ed1f2210cc0028f931f3215ec02783490186493c37886f50e521f2424580a7204e0504247c4ef1e1d0fb60028f9306920fdc220400581a239cc7cc804f01b23e5c0568df707da3e440218005084a10ac7ca83750a5a5e6c11585191e860614247815501ba03946ea84f11e1d123e39087c9265d001606c8f9708ba3e641a48b910f861f043d3915d000a12360688e73018601f21f6c0d11ce603647cb843331362e421e7c48d0f861e9c1e0404f81b23e5c7cd804f0ae23e62027cf9b009e3e4c0688e7300d2015406c8f97069229dc1e780d91f2e117c1a480d71f1609e47c3848f0f861e9c30897471f290f3e7cf8055069203647cb83cf10a61f0c3df83ed0fda18c405443ed86921e9ca0943cf80d203647cb834914ed013e7cd83ed009e3e5406b8f8b04fe09e428e8f9e809f03647cb845f0fca1f048ae804f01ae3e2a027c0d91f2e37dc13f82791f3e3e1c0688e73085601fc7aa81c9249e3e4402783cf016602b41b983f7005a0f5c85885cf2d891f961a480d91f2e030c245842b1ce6034cc428f8a87db0fb4275c0d11ce5123e1a480d9310a3e5a1f6c0d91f2e3e6c22f8349018601a41f68f0f00a2065424743ed9f36062c03480d91f2e117c1a480c307da123e3ff80ab0f7e1464245842508561f921f6c34901b20fb402d8f990b06218c0a192d51d950fb62c18914869303647cb80b31bee0f647cc83e707c20fb47c88f931f3a035c0688373014a3e2c7398f9f0af609fc4018f9b0692062c855848f09d60144787480381b23e5c7cc80d71f160f847c983ed1f3a0f9c7c880a51f3e09fc230857b01a239cc03480c309de3c3c0288141030e48d21a4c0d91f2e3e641f38f9100860f847c98373015a57d42bd80d70b060d241af8c391f1d123e06c8f9708be01a4061848f0156109421585190fcb42247ca4349815e02c405695f50691168e9b58f428497092c28ec6111f0d130e2b98f9a879f43c476542979bb21afa116d1492c4208b442894b6845b588491683cf1416130c9168297048e168c4018d7316de1f94be08a1f00da08b40c289ff16d607ac154964718b659142b7846d0a3a014405547e58986200c91682970efe1e3c29e89e28b4748b4b1083cf89860a5c1e789d727ee3ef4720877d0a790f3e916962109860a5c64d83cf0b4614f4a0e8ba88c1f1074313881d105614946bc86570a7211d48d692188b47332c2a28cbc8987130c0418b8e8987452419284c3265227c2261c6272c410f3e56f854515b90a5eb109505229220bc19283cf083a) (q (ReplayFast.packedGroup 6 0x9045c9926d26e504761f380211d96134c01c836b06f60e5c7c981058f3a1f0c5c8409f810239cc7cc80951f2e029c7cd857b0a6211e49fe8f9107ce008476584d3000a5d949f8836b013e3e4a053c0951f2e3e640028571031603340da872b0f92029c7c8811d10a5029e0668571000a062c0da872b0f920f9c4294095820a14cc6fb8001010239cc0538443012a31544fa4095800202047398443227a27d40828df70002020473980a71f36110c7cc80772d6e062c0db8277007a57ec0168247046a06f41648f87046245b404a41b78ae60084765800506d60dd41bd8f911f26134c1ee809e820b37dc00080811ce6029c7cd844308de3e640108ecb000a4ff484484231f223e4c1b580ef89a60f744d340a7888614c40ce822b2e7600a400f859502ea440c04b862925c615fc8b940819f32008476580790062031404080131f36029c7a1853120f63e4426980ef1e1e2dfc2b6920281df14c40829742814f02047cd80131f3201f40d080930e0e03ba049c727014d02060108ecb00623e640028001018a062c2b9925d002606d421280930e4e3e443d3974d1f260fec23b84a68027004c00098790101064e1ba947d211102067cb8f9300263e64040837503250206009800101020f64c1c40818026008476580311f2e3e5400092c930f23e4a009cf971f22004c1f38f9880273e5c7c8800500423b2c7cc924f0dde1c1c06484d32462004c04041ab89de05320c9c45d00423b2c01883e1066e10ac7ca8425019200142bd932f0f8a1ca40da926103163d0c1158f9a82ef008498480492ff104761ec800130710416c368170802f3c3c0c380211d96037c02880c5006201bc00280011bea37e4a4285ed0e1e1c44856856d22ba1c1439390f1020e0414212842d098a3e440218401075a58dc1b58f9b03c2005a077c0211d9603840028f992462024c7c840a7800244f423780211d961c748f280a71f16474414882fe814f008476580e1030a1c740aa8519000244f404a8f9f000a032c0da8f9920f63e440108ecb01c2001403e92310ae61c0c7cd87a309de09e47c94095800a0a4c14f8f8b009e3e3a049c37500861004a3f407d804205347878ecb01c2001483e8f9124624934381404f81964782023d74d2c6648c2010c0a7012a0084027824b008e3e5c0668f9109d601f40758f430ada001490f87170f92124a010c09501da00a400d8021004e024c7c98df71fda41fa03ec0ef01da00a40498f9304963e447cc8df707b20f9c1f5807c812b092c023803f289d024e049824b2449024e023811d1ce6024c0f78f0e8127049c04a8001008e047473980930c560edc1258f91009e00146fb84fd0aba159409283bf0afe3d0c1e08f96823b0edc023804f0ada001408e8f0f09fa15742b2890f03563d0a04ac1771f2a118c0008047012a39cc1258f91085a00d41b68f9907ba013c2b6800524c61e943d4879b0fb60e6450c851682ef000402380951ce60edc027856d000a04747878177153606acbf08f42823b011c08e4177808e3e641258f9107ba013c2b6800524c61ea485687db243e145c7a1822501d6531203ecf971f3a11c485540479f32013c03e8e7303e200141258f91008e3e5c0b98f43030a15b406681b50e4e1cac3e487a70e460f9c2c18193036e05dc844848b084e3e520c9c005008e3e5c03e8e7302e63d0c0c2804f0ada03340da87250e36000428c97a3032505de230845b1f3e05dc7ca41f1800a092c7c880471f2e01f473981731e860614027856d019a06d439587c90e4610947cc8583246e0f9c24584611f3e05de84e86111f1e49c47c3404780fa39cc0b98f4302ee01140278001008e11c41fd805f028a3c3c25380e50ada37dc221844d1f2a15fc7cd852108ca491a023c07d1ce605dc022804f000237dc7c980470936113402f857f028a13f2023c24b1f220db47cc805500fa39cc0b98f43030a01ac0bb8045009e00046fb8097008e099c131936d0afe3d547c38f9b00760704ba687a50dae1c642464047848e15b400280011bee3e2c06581b50e4e1e9c397974d1f36011c239857f1eaa129c12f803b080a3e1c7ce97b1038207c2125d0811f2e092c7c9845d009e15b400280cd00023e641f0833484970004c3c407d84963e5c027807d1f2203140008f990ada0014c3c8f9307c2117419ac1930153061c71d80a90e45092e03e81319f220004200983880fb031403e8f98825b422427a407d80fa029e78780010e3101f60278f37006a04b43d486f1014e493c03e8f931f2e1094238800107f6129a096c04f0ada00142e740a786da0f7401a856d000a5d2c1de97471f2e029c2358f951f3e4ad412391cd04963e2a027c00500020ce41ec804f02623e440968335084a110c739803507f61c647c98f0f07e601f437786eb0e222b2c90f8f9b24063d0a1f9c04f066a04b422180c51ce50cd602783f3025909e6235940a83df03a4c29412d80021c647cc8f0f1f2a04c47c8804f06720f6400283fb1f265d1c3d287a922ba42b490f8f43025a05cc7398035018a51c2096c00506720f6402783fb1f265d1c3d490ad243e3d0c0988f91030e04b400181ef084a10b44fa8e7283df0ce41ec97470f521f6c3d2879b02623e441b78005147a0e6428c8a19121e145c0ce84c28263013c2008338809f3e5c7cc857b009e3e447cc8f970672) (ReplayFast.packedGroup 6 0x554876830c82ab05d40aa89830a2642642204175825a300c6158abd184905560aa8c17096a30945e3808314322f9c82a883310621dfc82c8c311ec60cbc2a692fd297e4f745ed4155825a300c3528543186219dc56295c88263273455f412d821a309208ec04501d605cc08d410784020002082c4b10a5103c61938091179a38fa054d7cd0259029e0458270813f19bc2e94095865e507a049c09f012a024c5948c25175a078c6f68c868127027c04a89bf01262d246f68b588127025404f80a7137e07d415d80a917ce273404940a9812a027cbec40a787de2afa04fc0952a7a07d42f284351e7e2a0499a82f322a2027c311956d021a17cc0f58771161637a43588549100a2c5a04fc2bb1662554c5944095857625340fa88ed01270bcc7b3408184360b72023d56d058a1d9c3b9865102de59149248c5b2c8e433414482a9032a11b42b780aa807b05240a5874880431af435a8991256e0d8a00bc47f08ea101a003c0012eaa3fe2002c03f02960482000c00500020202002c00700023e5c2ba80cd008e3e5423280211d960f640028f9100720dbc213848b0f861e74b9e8f98800b00141fb8f92800b0f6400080071f2e062c0238f95000a0dc47cc8cc90f521ca48134013889a17e498e4011885a3a0a000cf9921023e440238f9500423b2c269800700223d0c00b801300021464a89817109ca00f41f58f9d06424b0c0c0403d800e3e642b98d1d0f7a2fa46914017808e3e548408f91000e008476584d306de00141ec83fb134e3e4a000d0811f22001c7cc80211d96134c2b98005002e1f5c00083d90a2900067cc80170fae008476580471f2a001c8408f9108ca134c2b9836f000a000457d85150fde0f743da8f93081611c48ee4017808e3e5400387ed15f5004607085211c6651ccba240079f36011c7ca800708c63e4c22d8f9700420fec0088f9109de004e0108ecb1f32134c0238f95000a3c3c0a680df280a029c7394011835641f2003cf9b000e00447cb8013012639ca008c1311f32001c7cd80471f2a0f747c9809f1ce613bc00b4007800e3e7c04a8f8f1f323e6c0238f9500423b2c0008df701e2041401e827d05063e2c1378295033a06847aa8f43029a0384008860520fa3e747c885a106de38cc1cd87a10e1500460108ecb1f36001c7cf8001012a3e3c0788105007a0a0c137819d1e8603840d08f0f03123e640028f97002615ec5558e7301523e440088f92820b3e6c02a8f9300a2123a078cf9b09023e640108ecb000a37dc06680c501963e5c7398f8b00e20274961819d03423e748ac814d210209547aa94051f224dd42d085dd09a626e201ec0071f3e02547c78f990312011c7ca806f0df245743ff872301e239cc37d879d000a48d402790270ada3e2c7cb92e1258610047ce803d1f2103c60c480211d96001400992fb009e06cc1238f8b06964732003c0071f2203c47399081002503c60038f91012a3e3c1458f991f3600840008df700223e4c02a80f11f2e11cc8ec929d0896100419385f90afe1292078c189008e3e540378005019a15ec91a401187ee13bc9d340079f32011c7ca80211d9600141c384d30022001c02a8f93014e39cc04f80f1084e3e5c27283fb122103c60238f9506de00847658039000a0e5c3cf8709020d029e216946e8023011c7ca806f012a3e3c0c4828b00423b2c008809f1ce6031421697fd0df1027e1ec875680233e6404a8f8f00423b2c26983870022033406280cb1f2e39cc7c592c31f3a00f43cc87a323ae3e4c1fd90911eaa1394c1f403d808e3e541b780211d96134c01c839b072e168421282c11ea900460238f9500de0624145836f00423b2c2698039000a1bec37c92d30e0e1e748ab8723072e10942168e73007a57ec123804f24623e2c008936d153e3e1a04ac0211d963e6404f8f9109a63e6c0238f95000a000404a8f9f213a49b47398073085a51bc0708f42812b0084765809f1f2200e47cd81a30002025423993591f0e011c7ca8285014e47ac03980711e8605e4739885f085a427a053c0471f2a3e1c7c880011f16029c20291431eaa4d143a687b723ba2be2053cf87050a3e647c88f9d07d6029c7c983fb0881029e8eb85b12b29027e8408095802639cc7cc8f970af603347cd80471f2a00847658093012a3e4c04f8f91084e0414053409f9f323e5c0008f9b002639cc038926d1f3e024c066857b012a3e4c0238f9506e2027c7ce84030101029e213973e813f027c9a140818026020204fc7a70f864cba04ac00100e249b47cf81a3008e3e5423e80c104ee0a447c584910f8e29b43fa8f910c660dcc1fb925e81273e6401083d907c250140d58f9281031d5c739407d87b61174a4087170f5a498a023c021010239cc01e804700fa3e4422283f7032501f6023837b08ee02547a1807d1f3606440108ecb01c202047398f99000a48c438186f702aa1464211844315563e5a023c07d1f363e647c980211d9602547a180e1010239cc002804702ee3e4203ec09f1f2200847658f99012a3d0c070800524621c1c0c28aab1f2e024c0d0807c813f02040bb8e72812b02547cb8f99010239cc0538f9b08f214c49fe8f9100423b2c2698039013e3c3c2bd928c813f020473980a71f365d0c0ba853102e203c423c93fd1f2206740008077018202547cb8f99007a027c2128447023a)))) (q (q (ReplayFast.packedGroup 6 0x15d6769813d1e225b94950456189663ed2299c2c52c8e0cbca108219169914c635892170a531dc44a74521a2fa331a28ecb5701062d6a28bc15f156246d43138a0d224a185a28ac2c522b64e72022c9f5008a047c24f94048a17162c4044475864e3732221c58b25b2079c2f593a0884f079c17087f316ba1dba20cc53f0a9e588a200c6210a8e3c12195c75503ce4952150c50f0a1235da126c5072379011e0238400810327b4023cad7157e2cd4351808115aa011c07e82a12a3a587a0b7c0810542547402380fd157e0b1c3538ad52145020602380fd157e0a84591816f15ae09344b280810ee220f44958b33035e2bcc19282a1164625940d7975f15e509361508b23157e011c07e816f022a2c5ca538b33045a2b5c57186a701021d9c3b491630f1e1d3c579832b175e4144b0f834f049a2ab20b7c04701fa2afc1508b2302de2bcc59a8ad7273a0cbc3b390591ec65c542a68d3882df0a84313832126522ccc59a8419109e05bc97b44198542189c19093291666011c591811512ca38dc0b7c8330ed2011c07e850b157d011e98482a1162e08b40238b33109e2b5c82a883302de2c2c5948ad5072a11d20b7c10d1651011e023874f0886011c3678b35054208b458b8abf1646259408085051042484c59485e5165e162c51c841916163994556404793da110c0238b2f0bf62afc5798b3515ae05bc5948f7d266e2ab2023cb29162e2b5c2c58b35084e4cdc55f8af31136226455689a3137e011a213cabf15e62c2c56a84268a174e7456b444393da110c1508b23162e1104280822d166a0a84591874f15e62afc3428441113622640d481b115ae0cbc2858b1f0976506c57183410d9221b42a6853520463a2c25192b9024e2ebc74b8c5b04a22ab2285c32f0cfe0b14337854f2326170cb239421169a121c12986e088872c5c1508b230ce208b455f8965020206bc57989ed0d9e2cd43518abf20de187c22144f18cf6586a027c189009d0956c178254814f0c9c05344eb8c462bb226ac629158d130ea6489a0874b0c9c1d2416b8b1e05aa0fbc32103ed12962a4875a89270c8443344918ac22142247c175185d055e31b8156891b1a1c5f6448b8b1e42a223cc5071cdd11d633684d488cb18a4426445b897a4a7a223c8a3279d10ae0a59396878f16541e3440b865e53ea19dc58f0c110a864f6801388162c5c150896500262bcc2158ad685430cec3de8b3308162c5c59a801315e62afc56b832f0cee19b435182c5054203f40a681271106316c17484d3098e13443ba86e71ce21ac42ce8b2885432b5c162939d142a1d9c82c87731ec60a84a93440b80262bcc59a90ed12ca102c56b433b966a0cec55f42a18bca1534316867f065e433417481ff024e16cc1508b2e8677004c5798ad705e65e14b8f854d2c8e26fc594401393da004c876833a8027004c4f6433b86762c5a009c96500262b5a19dc33b1666020c594433b86761d3c4b2438d871a110219dcad7098a04ec009811f0675110eb0f8ad688032864594433b95ae4c2458b86ff157e4e743b6876f100e1f4cbb585e51a3e2c7ca238509088243f46b88b2f16523d0458540138276004c90a9704802704ec07e833b162e004c599840105ee142c3e98d4d0c6a511ca818b1e802703f4192976b2912347ca2f85e508e62c7c2a68541096254ac00990fd1ae22cbc59494791615004e25885410882004c284814f2ced0cee368813b0ce64894bf685871e6e488419d82f70d0a4d849f49422881710ac58b840b1ec64b1442a442b835e2c8c1a5813b157e0bc481d87bd1665102e2a681af16464894840858285db0d2c176440190762ccc285905482df2cd456a8b0b1652226c351832f157e100459790fd1646547450287610eea2154065816e88032afc351834b15aa2c2c5948401084e0bc42058b16884f16bc162832f0cfe1a8c335897d0a921d8440d910915721dd4173440ba1da27b2200cad516162ca433587bd108e54742f2961f16fa5fcc07e8387128d0fce19689a482df0b14a938f6302de4334236818b282104163e687e102090fbe0658a2e877f48946bb43ad896626021cdc52730110e664f78b34872f259c4b2436ba80a0194b8887128673075c13943378ed24b6219ac979169604045cc430d85b228644ac42ff884a0892160c2c90b490a7e8ed95ba850b183c51b4283add2482a13cd783221e09b2138c13d0bd909bebd98ab3153207ac569425f99fe2cb45d881e31851095693781d8849723b47bc423195523cf210dc0371bdd07c61d4899483df2c74b9c41e185b24102009c17d229a035400941b7abf62ad20dad4051569064e5e38201157d05d66128175183a4ccc0db8441036a30acaac8c2502ea307499981b7088206d4615858b025a303c41987550ebe064a0dbc12d181e141c1c8869110661f348a39509260e300a0dac3d10d0e05d460e81b5182e12ec98c41b5984a4ccc3349699021a1a346018ac5106a307a0bac175184a04b46079697174e064e0868c0282eb04b46078503184a06445f381750bca551ca578bc70c5a060c6184175825a303c2818c25174e1a4460188330f9a163c0c983872a1212ec0ba4193825a303c2818c250d2220cc3f087cd0d122e9c60185450126284c08280912796305a0c8c083184905de2588ad882eb285c61841558da63732096cc25025a) (q (ReplayFast.packedGroup 6 0x2b1428884e528621b82290d0ef1e1113a68d58274823b13a42af811d0a41157e274848b0abe04760928629261248941d3839f082a499c088833b04d60eb411c82c90746186c23d908b2df204748d9455f94322a42290d309082a122c9338a8d10820892274c48b02ab0494339815489cb430463195ad1429122e912841509660a8434293091f6a0fd4178869e86c3123c46b8360882b1054912443b80560e8a21ac6b11e121dc48b4956b2b6d0e8e314859707451056984810f073e12cc8bb926704d607ec20a93b484d718a40118075016e21f4245826a882b18a41cf90ed24ce049433982390592186c135841f10921a1c5b041cd8c5207e40e683a3847209aa1d0c02d2bea5f4a1b4c1d51d1d0d864bf90a286bb180442343358aba4f7a198c629061a186c03a802d07521cb41d092bc861b01dc20a42798c521b4c4848a8106ba181c801426b8c2e1b2c30d420d805a4e3408d420592a2280a0f0c9bf1759074e1fb9758839f50cc22041b78a42307202ec58b0bd613a2022c05d04f20114438860505720a84bc19215234206dc0e781d3040a2bf405680b1015e0604aa2830d0b6207844cb843483a7181490a887106be26448998457003a0cc20e7d2152e224d9c5898368836f13941d1971080bb01140db805d041e02dc0e7405d808a4c5c43897830c0a007401581d300ba02cc21189910c3506de43882b92f06485413582a10c0a04a421d8279008a0cd400e8023041a017403180af036e55140f0433585420ae44388605008a5e0c90a826b02520cd413c913306c21b441a441e1861a078476c8ee51d7e09444b6451d9ba21afa24fc68720c90cd677296dd066910ee1098215003a5e0213cc323063a10ec192914f008a21c430282b9069609e400e802700ba02bc09c94ab1eee3d9c75f8e6b1e1a34ec09f8031030e4b3a13cc8710c0a44cc1af41cf89ca010c74c404590e218141af8045064a1b22022c8710c0a0d7c4c8827910e2181415c83690da207fc1af83290a3a19440418045271a0a6c4c88635039e5dfc55a81b7138e009c06896dd2d9610ec19e815726c9073e15c849f007e04442af81d3039e3c749c9449fa80a1b5a022c045093e1b5e69596e68d932c048994651854236e4438860506be0ca41508c9101fa07fc150867f0a2a30ba28ec0fd054214745ad8b4b177219fc28a451d8542020c368851d17622e844b98b4525f238da24fc49f044918d643886050cbe196433297d106bd181615082f68bf315cc42245278a4e5f0ca9f84e08bbb49bc18a45bfaf0653441364575823e125e90a8ab48783283cab643b58bf215d2177d39f28790a8604082a114260f0436786830d3617ec150938305de0ed422085bf306a5c4403293d700c61eac9b380b1003a1774107849704323b8476d83e71dbd16fe9c182ef01fa4c244ac43b587820a849c182ef0d061b3c34d85fb0ce20ed425993090ac25f0c2df97a6876b0ed4220839114e10ed69c182ef088225740f38a710a120ed22f6d6c52bea0b5a2cec1e70bd63d9224fc11f007e127a1e0c59d27060bbc3678685104217b41e044c383ce078c5c443c18c6a167436788210d0a0a849c182ef0ce2047c1e0921515fa10141fe84c325461b22261c59d0d9e20841fe840527060bbc57e92150542047c31a84c28327064c61543c1a7060a84177811f0c6a1b3c2ce88210d0a485457e840507fa002c32884c303ea52ac7608ec71d863b147598eab29420f02261c2470986181436b820114511b863108c868daf29bc5448a2714220b1416f8e6514c11946b7286508d93002c0fa94ab1d723b1c7628ec11d8652844a94651a2de13f231ac2a127060bbc07e930914b9183e25d90568bf31cb408f83d7270212cc9d545758ac2047a24bced11da60f9c76642df8a92079c310839505bd0a862ba860f054218d2228c4bb08a2329a1adc4970c390a86367921327060bbc150945f2cf6158c68f85651c9646ec25380db01aa0d6cb828f03271e125ca9a822b061e5002150ce4b0d9e484c220938305de46ec25183ab054217e44d896b1137517e690984a32376110428786511afa352cb1885f88ca3110428783ab2d6235840f387d107690a864e48d9f1aee351415081e7076918d62ba86cf0d0a1a6c3008e4b0c1e1b3c342869b0bca4e0c177935f191627546d68d8113ca079c0808b512831183e615938305de1b3c1929213253517e69098425071e46ec25183ab206915d62ba85af0b3b1b3c34286010d3515d62ba938305de26149e185e526be16745ac8b97175a17e44bb4609858a1a043b9880d1cda0bac2dd84af024e41722ced3830bca0bbc0f185af0c1231c44c78e590b3918260f182012882578a302ced100163b3c94c8ecc8bf3080416281e7020260722f4d215244e09d22bac5f91c9616bc2f486cf0d0a1a6c9c182ef032615d4bc28c2503ea26fc7ab45759806064c3428c1d0c0a15d430446058882128c2448fa88aeb064c2f28983184a162c51c80fd0ae917e636786850d364e0c17785f90c0a30722fcc6850bf2260a304c5ed181d18169c182ef10f659ea2fcc50f0a0a303c22085eda44a12cc27083f50ac117a68e394d116110e763168cdc870b0e741c245dd9d823b1c1f38ec48ba717a422045cfa4da0d92254c4a913a916c617b8b471dcd168e05c94bb1545167664394d31915) (ReplayFast.packedGroup 6 0xdd48818171046a09742038699029a17a211ad1af238903de07b91c5046a16944ad8422846b021404883a30592057420f842f211503de04583270ce208e412e82350c2600b4a9d906101ee199c34986830d2a085cbd88abb20450b2e338847480275e14135801329121014bb540138026233204cca1f1175004ebb585e5002654ac04c86cd00d201b416584250a9246ec49288ab12260e3c3ac42cb923e1b343388f15116a0b2c47d401386425c7c2a6806b00da004c45488a71172229433f96d8802701ac036801311de234c47f962911210b2e035806d002753cc0f18012853f18a411d85e084f34c14a6c426b85422512007c689010604340c7811902da2e94135816d031e003c13c857d17d109e62a68a1904f249fc5bd8b8284f3151c2f887fa84d705b40868b8b031e099608680830d120462126c23b0c5238c456691250c31082625c84b5096e10ec1d2802c831f003c086822d031e35dcb2a82091a2a53840fd4209821a063c6bb800f2caa08b43108be903f717c4126418f801e08240fd800f17d20824281818f045a043450c808302da17c43ea83910d22192c25891bd106620f430f87550efe1e542d481db18ce354c5c58b67064e558c6584231979e2cf45b38bfa8413003c08682091a22317c28690551066317c5fc83371605082611885f1041108c60078be8841308b43fd418f801e020c0c78cf3021a020c67581fbad1a2e9a0c7c00f01061a2466b822d021a33949ad8d7719b218842f891bc801f003c310818f045a07ec0f9914483f7324c6c3822d0c420e54a0b86e4831f063c0078621143205b4876805f244a42940fd838728ea06bc4ba418f801e18840418a1902da063c02f9225214a0e1ca3a8b72831f020c686808319e608b400786210106412c67e400f8106043450c816d001e33b46728b6d188a03ac670850325ee20c482c818f193251449a897150a9a338c8c48ce90bce4e64575418f8c520c9c5b38ce30a9e05dc3318a96801f043450c816d0412003c876805f035e25aa007c20907b204340b6822d0462003c6348d672ab220cc3b48c0525b22c32007c083143204345c5800f1a92317c2f39559065e20cca2a877f0a9a153c6a18b6725ce5c94656400f821a2864041850325ee20cc41887e120b2003c63288d911b6179c1328c612f8e22dc2568a2b0c62063c8e04265a5ee20f43ca8b6728a230d41a194f1233618b42a682a305920992007d6010a06060c31682c925ee20c482c8f630aa6153441d87fd2eea0cbcb8a883d0f2a1dcc41c8813021a28640d89683035e0a8c13f82651aa2246448b9107040213b400782e484cb0c9c3bd90070b4908c6086816d1716163c104810d0c5208c44a094fd281a352c19792f702ee53c46a9854d231108c6116810d04625034a52423193163012104c10d1ab507ee086816d170e2e8ca519475070e0e541df41f38be6011a046c627089e115c046830c82db020c0aac247023b1a24049408980ea01dc05b80b924f101c6038807702322aa498392ab2612489409284b30ce60224343858f276604742f64089a44a0464038843f01d6486c03b8aa900be4c1c31592ab261204942fe820b0b0615944878a5115ca07cc04483a909d24244232408985f210c47f34071823218ac984805f01d60554038808902da158c2b280c10cea09940f9c65b03f60ed20b6c119244a112c2c14155823218ac092867308a615fc08c862b08a6017c98392ab261248940758125096621dca66862b02aa0cec0f9861b047208c20aac4f30cc6520a08cc2f32612017c07584b3244a5b3cadd82092b7a0de40aa826b207e05b408c830082db4ab40928d9d14ca03f413c979102da4c9416190a3091d09e62c1856502da4c942c9939a82330d0464a811884d72864279844106822d7c08ccfe11fca0f8408c8fe2841b10ec0fc420986e656ea08cd717028a03644c984a680bf049408c80eb096643b44c4805f01a205f20e6d22521da4c2425986851f6a0dcc0888125023226240758673023660c410683a121ea075471f829e823343b4259867300e65b949848119022205cc0e68685244a13ec1b9811b005a43d435a836881b7036c251862b13790736876820905ee0732104d309022201cc08c91b50c5243b4b728673244a264c104823b04720b5c0168331088e59849dd4209a1da5b94984899312c604440398119236a0494314817301d612cc8d9861b26e65ba4aa484f7224a5f2c2b28334839b4c240888073023246d433981251b9a18a40b990ed2dca12cc36981cd2366186c7479373056a480c1048687214212320e6c673024a37343699309022201cc08c91b501d645c411c835f06620964251812904f10476850859708c9046e092904701d646ea076cda3040231fa075c415213248941d3841524ce122c08e81cd010609ac98480fd023603b40758963260640fc165836084d70eb425984e1022248941d3839f24ce10ec135960e875b0474245841510fa0eb47a8856705925c6c21a41cd823a122c91283a7073e105493384b30c520734270811104d60cec1d682390592186c23d908b086b48cc66f41cd823a258c245841524ce12cc0e6931713d2496429380ed26061ebc21a8db0839b489424583a7073e499c54681cd044910d6ad784a92a7a43bc11281db086912a625489d12872148221ac43529c2))) (q (ReplayFast.packedGroup 6 0x3fbc748847708e23ff480193a506de493c3758797081901b6274978680d711cc67a40698a121102033c5eb2ab5013607e80f0808f04143e787f925d5004eb5a8bf6801b004c023894900260574026883311ce19ec34685f312aa250c2c7800d10aa1e3ca93853d0c5a4b8c459400d91f62334036815d11ce41443c090d7002643cc02688330cf61a343ba9723043a026c00680a100ce5564ab6923880cf01b4009815d11ce0134419867b0d1a43cc3ba9723043a225a026c06903b60734033878926f20564009806b044a022c099815d06962d9c21d82a3063e08ec026862d0526517433184f32a92237404a892680d705741a589fc80cf1dfc0ae806b00ce026445e406780d2076c0ac81cd0efe1da4009806729b223cc469939d01fa05840868209143101a607b8069039a1da4009815d06960c7c03788bb11b60b6c47282c32496281c8b4406f8ed201bc0c680132ad605bc50c88ca82df017c0e6406980de004c0b78069021a24920b7c769002628640b7406981ee073411d876902ba0d2c009868900d201b4048825d15c20be473b4133839a004c33d886f00be237207bc77f0ed2057403580f704d501be0e687b902ba0d2c037813302e22d9c43c817f110905c609987b90efe05840bf8234826709140e6406f80de01ac3f092d7098a1da4099956b11c1056626281cd02ba0d2c0e5817113fa05620e5c06f00d61f8496b81cd0f721dfc0ae834b002608940e5817f047107360e688b5119a07ac49f41cd8ea201a403681cd04ae188c49f41cd8ed20732135c8bd2ad6234a12ec013001e05ba0d6c627082e06b430a424594621dfc009810d02c108e648c8b67046b23c4a6c88c082e305741a5841d146208d40b88091180e0c9c1e284d5252908d60ba8012839b2284ab588a4839705741a58013044a24b45b38160831b2314ab588dc809b05741a5862904762fc45b3804c82bb004c0ae890682ff01bc0348621262505c63bf94d910e905be472956b1195058646594d911f105663f0877f00d601bc099816129b205620b0c7e10efe23cca6c813282bb020c49f4159a5ae23d2099c06b00de231496b88c682371df48cd40f7a9b2026206dc6cd023501368aa94e4809719ac6804013911225141358013120e012c0268939115e238c60e832f058a26ac44a404d8096241c02680f7115a238446380db058a26ac44940f791ce2524197806b00de4aec8c1971481b723841978932809b01340258491120e019c07b822d126e036c45a40f782c6469c19084b5092626247a88a5081b7036c4a488cd123e1a8c3378625104d036e03780690f76252447388cd123e0cbc33f866f0c4a10e4363404d809622d447d804d1292241c035806d060a1dfc3c78d5d02dd013602680db065e0ccc47740db91aa0cb4469404d809622e447f806b00da234456d889e80970c9c07b806f00d2012c026806d1cf65c0411a8e928097036c026815d009602fc05e847b068a04cc20b81708097012c026834100d203dc036804d046a39e2025c685009a0574308867100964bd4099934f29664f8a099c0db009a057407b806b00de01a47338e691cbe1b040e681328097036c026861101ee0c9c0358069031a5c040258e671cd205fc72f86c101fa0582025c327295a0b2407b806702b20604016804b0d5506360ae8c532112543406dc15d01ee1a1406d80bd033a068451688370319036e0ae804d01ee28ec3428671145a440c9a7852f004e199c2b5806900de02fc240847d0b1e072c4a1404d847201340ad8836809b08e441b8239009a0c3c95293c6809b1b5411c804d04824f1c1498bf0809b057c07b82390ce23c5406d9437252601347d740db80ce057c24a8245087e036c15642458c4e019c6e08452847303dc034806f047201b411d8e7a847308ec0ae80f72562056c11c92a5055908e63c48bf10c1a297a0e5ce9d042239d20aec0f7064e05740b1817c82bb07340ae416191fe09e4468415d839603dc193825d02ba0584315832700ce01bc034806d083a4f2c5b484531cf60a6404e8239092a09d4425824484bb01ac034806d1cba5c0472f8235846a241a0e5c0f7064e01ac034806d120e072c72e9701046a397a0e5c90701ee01bc034806d02ba072c73d92f51d2608d64a4832d11f5072e90192c10ace12ec07b862902c2073403381cb046a08e430982d720c508d6193827326ba06020e5c535084218a419386710302044c2d284e904720b2484582730d0643d2099c8ff1266249c96b87e90f0a536446840f781ee01ac0378937120e252449792bb0a9e1f9c42d81ca81ef03dc4a4890700d601b45b388fb261e1e1442e92e70a9a4d4447340f781ee04cc0b1890711f62524035806d261e1e1442e92c10a9a072e7b188e68267072c49b806b00de01b4483894911f624bc099930e839703dc16586b50116057c0b9c33b09e503de07b82cb24061ad4045809102e65adc2d2841f0676072c8314173a40602440b9920302e305c484486710d0a518c27f8383017a52ca0b9c0910876022c033815f16f200b207bc2cb0d6a05cc048806700d601b40f780f7120624e4a708935198e1a8c335930f0f0a1ac41168209841213820f7c085011602445b3815b02be08ec9bc81ef08760cec50440f780ce0b2c90192b90d6a05cc042808b01220c9c3ab80f725721ad401483c70842) (q (ReplayFast.packedGroup 6 0x380c70483fd080a381c32986bb0d6619cc35c86570af635dc26992010a39029603282951c1a0ad470382b71c0a029470442b79c0e110415b83db1c050ade33986b900860eac1d8837512e10ad606c910a852b110414a8e0507ca382214ed485258e43c214ac4410526380c1f58e08852719ccbf44065b00e1954329867102ca10141fd8e0d00ca05942028e0d113a0a74bf8849882cb19c4303867102c9029605283fd1c060a2e1f3844082cf123c04089bf02cd063e35986730b0e063a12cc037052d07662da8db4819b377c70e8dfb1c2238646eb82e3019a0a1c22e823480cb177c79f403384b200cc32a8671111601948df91c920ea623c14997e680cb096401986bb0ce219cc15b806500f60bdc2ba984c80f7195c37e814930b501960328259056e222c3388607150201ecb8d97f10956388448486b90e6501ee01986530d722bd2032c259056e222c01986530ce21ae404181d9025201ec032860705162bd4b8d428b8ce2181c22086732fe208e4713406584b200cc35d86b30ce2195c1e88065209e0bdc8a5836280cb096415b8083056a222c338867327c2019417b89c71c11019612c82b703b204a4445808300ca5e0c71f8a8a80f719c432b85e515020af43c19783209e38fc17b807a83b30964041828b0066195432c867103b60c6c88697e70c5a0af41a1829506522f140ec833317ad0af632a86710bca4f045404295810619641a196bf065207646f68c3a8517096414580831b650a2e3388db880cb096401986550ca6195c8278064850b37b4614425984b2256c35c86bb269a46bc32a96e9311d09668d7867105e607d46f38a9d04de4a9412f832f1c0105de21290f0806719c42ff803280f71aec35986730d72256408f851c806719c479f82591c1a0d5470981890ce205dc6da86550d720a1412382b500f602f484593931af238ac10b8207052a37f46e38df100a616dc01980c51c360dec145862f1b710a2e14580bd217e05bc21287f7084614642b4855b1c5101ee12c8177050a0ad41238e0d06aa384c0c482bd0caa1ae4b8d84592726085c10382951bfa371c6f88053050e00cc062815d22ba01ea142c67112d109663388f3f309505de0bb82bd2fde09640078dbb0caa1ae4b7486730d6619c4a9c88330f9a123c6c089eb1a6e359422082851402365a12ccdad02ef19c479f81770caa1ae4b749393042e37f46438201165105de32a86b92dd2194c32b85e702ee38ac31d933123cd05de32a86b92dd24e4c0bb86730ce2556441985e7091e391c12c8b9682ef1ae432a862d0c2a179c33c86bb0d6619cc0bb84251cc20e5401b8e17052e0dd41d941778bce55042f386b90caa5ba49c9817704b309646f88671091e079c04041778f9a179c35c86550d6619c42478e47176e2e2c8c28285173e05dc5008ba52762110215ec6550d720af21d3c8ed1b91011e2a78046874b206c358885503550e8e33586232b45038e33586b10ee2206c42a87750cfa162c8359527273a454c2eb80e30c6218bc09e818c80cf1abc03381e728490e7e8ab919c87075acc60e43798962153c291949686df0cb45e54369864e2d8a1b0c2bb1ecd01d603a807725090d161698b2482db2e5c0b68d7c8473141c11c433bacf22e5a19bc1db0ef50cd652586a908850cc67ad801114b63a02186c2010101092e0fa824a860b016c17b41b783a206da180d6731b3d0bfe149956485bf4c2481642cb8d122efa13ecbc904022b020d5d5271ec611b419782c50f2a1dc4373834f2ad64334065818b035509e61908b9284d707ac017425d8ae640aa0b0c18904fa013c394816084af11840e6424f8a86299c87689b2848b32e45d98bd0847314346bb400d801a491211ac00d22710826006868a83fb00342de41cd801a48d2055c00d0155072e006912683570034a08418d801a521a0bfc00d227505e600693f482e30034890416f801a1c020b0c00d23e9057600686f882b3003437d414d801a1b62099c00d03f903de006910681e3206466340ef872a079c31082df0c9a193c2d5951b09490286a6485be81371a1425e84fa813324846864065ae362a8cab84057a7820f4469994ba805f188c722401982022d02008cf5b1a76093c7b340038eae3a4400880c301b2035c8018fcf013204ec02b802f028a006478f90090af63a440c392b51c76000c91d402f8022026402b806501ae03643ab8e911dce00bc97d86ef0e22026ca428f1e81373a4477392fb0de21ca480190091c6a062c277900c8133019400880d71f9e02cc05887571d22018c3d5801d003e3de41eb85af037e083c00040659fee004406c9003201200fe1f08440805f3f3c7488019848e09449de91a51ef100460328061307200fc7f78ee7013240340088ff720120db409d80ee802302648068061007e60e48fd80650eae006409d8fef1dce40242698e91031615cc7418011084a4e9417f8ffd211211c4350931114e5006604c8061007e47ec017801f00ca1d5c00c83d701f640247bc8e910b5e00040df8fcf201a04ec0a6818b0ae604dc95a91d12ded0266030803f00ca02640d58ff6813360e47f7900900df0f74220401980c200fc3ab8179017e018401f8ee730723fbc00c87571d2201bc7fb8099200601ac237900d1ffa10b404d86ef21e1026e3d3974d20110266c1c8fef012b0f6c220406f88b2) (ReplayFast.packedGroup 6 0x364c6cd80e31b26188453c832718f602ac1a58d5312622ebc660823b106e0c1c28b40e38d4619bc07141a9a1da29e20b8d0ed045902ae4e281af18f602ac6cd82251b1a1b341308ac8815702ac0b88d6e8157366c0558c7682e305c414b81e3159e089436689c50352366a14bc2250d9a27140808d9b05c2098463d41b184c255b20b8c1b102e10a56287844083630bb411241a984c254b20b8c2951b3629e463d805f0155039e4d58080815708b4162832f015606bc4da81710eea1e3c42a9153219a0d3c7b1827b0aa215cc0c680e701be53a20b8c32f0d4619bc53c87690efe206cab5939d0c3e076c07f8171069e0a8c129896f064e09b4ab1823b133105c60d881a9058a1e443c687930eee41643fe9153219a549c7b191df2eea0a240b840ab865e24a46bb89c12a5a04043b3876907da41643c795271ec60d3c144818b08da032c055429592de06bc5ce429380aa16ea12cc411086d08e60ed807ba6f2173403d42259b3202046c9810d0cba5c9c60b421b8c421a8c90b85290095076633f833326a220b436288b105d106d631193be831f0e442204179907a1e54419877f2336617cb6840e381c60e920b2c66b0c42012c83b8f2d214e1b9c3268a7a827f165c013824305a60d142079550823f5f942c7942e819b032c052c6330f161fd40b7817900a60b9203eca19151501ee11d8629063e0c5c4fe878903de089201ecb5f0d12123c66688d702aa2eb43148c871a0a00f42d797ae80cb032c022c18b01ed00f633b8dad0b1e011403292510b32436c3c087850eee21746c784f10d8a43e413d813f01be00f2032c2290c2e18b4a8a98751a8d011633b941f1a2e43cca10846d03824f9201bd7832fc900ce052807d0d761acc33886730d72195c01980370aea011437e818e808b00cc05286530cae4c0201bc033014a194c32b9301008a052c01b80a50caa19c4066961d1e7d011605280370ce2011420283fb2b0a0192022c0a5300e01ea019c0a50d66047c20280330292161c14a40338caa00dc052811f07fa194c33880330d7217fc2f182b90d76485413a80450125047e052807d006e1aec35986710ce61ae408f857502ca0fecac2818f9e7e09620b2c673023e01f433881651e7e383417d967b0691059601b97cf0149047e01b80a50caa194c33881491c1a01ec79f8763300d0296338896115020594052923d019b01f435d86b30d720962052c44100fa19c4052829312c22a0470b83e71c41029601b844100fa19c44b095850416386c1f08e2080fb19c43a080370066195432986bb0ce21ae403e83fd091e17fc04085e3057237bcbc181e303ce09b45d6407d8ce2389c79f8037006637fc71386550ca6176c15c8def043e0202032cf3f1c1900f6236818c806f1ae435d8065006e07d402081f90cae00cc274916b0ca613e403286b90d7600dc0fa804103f20724582814b056e029201bc11f006e063c01e811f111a03f4052806500661aec33886b91bde389c20283fd0806387470c8e1511da09d413680d1242a45ac14c813b1bbe061c06f807d1c4a49b406685c71eb9063e01e80330d7619c435c85e5036a07646f7818f255223b20ecc037023d06d608f80a5007a0fdc01b86711bde38542d08db0831f37ec71386550ca619c470c85df03b1047e052803d00ca194c32b811f07fa44bc01986bb0ce219cc35c92150aea09d41d3411f8d7619cc08f85750d7200cc35d818f04ea00f433883a6831f485408fc0a5007a019401986530d761acc33886b90cae05240a58dc91b9e0a5c10f8b2b0b42255c6e940a580661aec35c89c326961d5c03280a5029600f435d8181023e063c10d803d0ce223b20c7c0331b92373c128800a823f19c44fd40a5807a019401986bb0ce219cc35c87ab280a06d413a82d9023e0e9a01ec6730c5a02942a6803d056a539c11c818f09ad08e6052803d01fa08e415bc05b00ca052401986bb0d6619c43a4888b0b9d0ad611c80a500ca00cc35d86b30ce22274182926d087908e601e80a50a9a18b422080370472328c7444239807a00dc01986711bfe389c3018757138616bc2e38dc51bde06fc6fd403d80ca1aec35986710d7200f422082390296375c28382b50c0e0a5a15ac6730be235f211cc6bb0ce61ae43d581b506d6089201ec0a50a9a19cc032862d0d761acc35c803d023e375c15a8239056e0a5ca7384050b0e12fa15bc1a10ce2179444e893b060a1e0a11cc2b500ca00f408f8dd70cae08e437e893a856b019401e811f014a00cc35d86b30ce2052402d8239113a49b41b287488473019401e811f0ca61aec35986b90cae4c0414b403d814a019401986bb0d6619c45578365007a063e35d8673092d029603280a50ce61aec24b86530cae0ada052c6530cae08e488e8065023e08e405286730c5a00cc0c782b5057a37fc7128e1d019e117ca468d770e3e2204543816129290af633984d31c3e35da15ac11f0ca6195c15a82b7829213e215acdd70ce60bd44e3418f831e0ad401b8dd2823f19cc0a5811e856b194c32b91f2831f3874a46818f1b3d08e605286730ca6195c2208239056a0adc70a8043237213d215bc67304723874a468d77072229fa052c6b30b09019603280a500f70a5415b805b1c1a19c403d8f3e856f3824338867306910a5632986730cae0ff414a84fb309a03a4bbf42958806))))) (q (q (q (ReplayFast.packedGroup 6 0x32ca0c8c67b14320c9c9c685f12a0206446098cbd047257720c8d5010be219ec346883120b2102ca9381910a9a18b41604191981e3f44071417994320c9c9c686290be253f40b88bc318ea57748c281db106607bc3b4877f06de30da0b8ca1929fa0c9c2f88507072207ec348854918d642544198bc116ce1da43bf836f186904062f88101025a04340aac5070be23104aa681712a2104b65aa8bc28203286409d85f10cf61a340868833106220f43aa877f0ee61e54080812d071e5554bd685ad0c9a04cc0aa8067283633dc122834f05ce61d482841338be24ce2096c5f10cf61a3441e87951062416441987cd0efe1d540968391140251d42d68067283604cc59e8ca5179d04ce72381ab171904b65fc8e4717090416197867b0d1a20f43ca88310ee6056459e88bf069e437406582a5039904062f8867b0d1a20c43b9883d30ca0f8c561850702b1012600c800f1432040408a80488203040c00c84410be22864082810100be18848c28833021a05c40bc8ac28203110400c85f1020a4614419810d020604cc0808171025a05e68c288310ee620cc3b48e4722a64e7409e896a82e32f047238b528267110400c85f1020a46144198755021a040c50c838f2aaa5eb42d6864d0b1a0554033963b00be17c48c2883d0f2a20cc3bf81332f6605c47238179169d05c659b8bbb23360924b6841338be2461441e879510621dcc82c867708160c0cb4181ab065e549c1738b3913320aa413d821908da144c0cb813282ab17c41c785430c7904160aa806700320434344800305f211042f88a1900be4894c328105070e144c127863c82ab0064086800f26124894ade92ac8207006422085f11432000c344815502e25bcc17c810d02065bcc082410380be040a0b8c4410032000c67983910a0e003c0aa8171143217c408683ab1cc233b4b3f834128a240520bbc2f92cfe0d04a288fde82e319dc33d8c5082ab110400c85f10006019c0aa8cf30a0e28043e9883b27a24d8c6284155803211042f88a1900061a24984811505f204340808103020b4fa41d790690d0e2a52081c51312f50406132801880934b9457095db25e24e3426c8a3f0cc2486c02491d902f6186c74c8583048614ba00cc10100fa006402f8bac8203000c0aa40ff9bda0fa437140198006110400c807d02760414679890518962f946838507058a078ca228833106203fc08187690efe1f343b9810116be327c6c794f1292a313c14481c50a9a06540b841018a0e078c418905910661f3468386a30cd204045b8847919ce12440338541296a206a0b8c62d02e2525c1c5800c82e3019c2c88b2708f2339a082c13b020a23245e28c2918160cbc283957329e25254419883d0a9a062c236877f0f2a5a0c065827f039a153c03392e925ce33545eb4105820a04720acd445058a19ecbb9879503060cbca788c4f2d0611b413f818b019645e40ac416d88da0732082c2470c520c9c0828b5f0366078c4198831107a1da43bf90590ee61e54871834f03b60a8c136822924a230ec47b8ccf0cf606ac6c794f121c2080c0fe41058366091c0f18833106220f482c87730f2a040463789231afe19ec162915303565a0ca938f63065e43340ca90e1040618bc07bc0cb01ed04063e68b671446019c11d86290962150489581051ac6318c4cf8e4325e500660018441205a05d40f188310ee620cc3b4822502da19dc08082470032078c41e879510621dcc82c88330ed226344329129133a3d8cab58d8f2d0609ec10c81fc820305b433b86a303c620cc3b48225107a1e544189059020226344329129137225cc4ce8f632ad60d3ca4a818b04a60aa4152846d0f960732080c67703c620c43b988330ed2006600c8cf3207231ba00cc1e310661da428f80192a5a30ec2a48c6d0922318a001c441032205dc00181cf010604040b6cc8913a640ec6bf41018066020c81681e310661da43e68225064a1a8c33b8101137225cc23c89af27de572411686d12431040633b8083205a0404033868f02e1040604181e310661da411288310ee641643bf851902da15b40808c6f058a51140ec80fd283632e2080c101036108964ac939d144905b604181e3106608b400c816c839f000c0c880830d121104112851305be263407e81cf142908960c890451351078e97b8e508367141c6be41b18d12511452b41a99912097c6f6417782ee020c545417782ee04a43d580038d122a0400141778d1205dc0d4933682ef02ac04186891a562a0430382ca815700ccb5640038d1206a40bb813b0eae5e5c0018149015506a60a58a810c0e000a0bbc083088214340bb80fd029605147a6967b164231f460e85f7142905de22093090a0e05c60418d7c81570d2c7538f391e0200c40628187259e06cc1238725175645740bb406780ce0a84112406799f6305c0f180671b26366c63d80ab14f205c407181a921da06c419d41a99b26366c63d806702e2038c0d480aa83c7019c1128d931b3631ec05586cd02e2038c0d4c1a9045905c63118b9e80cf08946c98d9b18f602ac53c81e300ce0a5c0b8832f058a04ec2b6971f04c21534ab592d9284243645a680cb1c761cc4c00406783c608946c98d9b18f60cbc33f82c5015619bc53c858b00ce0a5c14c971f04c243b42a6939d103e132c6b74299845a4b948398aee852f1b340b841e398f6) (ReplayFast.packedGroup 6 0x66065827f02d9003e2b99646800705d4047800300fa006400786891e7e36cc666811d091d05d6007800300fa023c19380190d123cfc6d98ccd091e3414a9c832d047e20ca047c019001e023c6148f530351023e00c800f1b5a05d404780030102003c4aa9399106640945eb417580060064040800f178a30ec1378c850bde5afa094c2011925000e001807d0032060c0cb817505764e248e4908b03ea01f41908129110e073493394ad06b206e413c8307156905d600c807d032e1a242ff8183000602040c281f502ea189c0e680892f620bdc1ab805903ee09e40548af10c7e29045524197af06084c8e397ca830b1a240498183847618a403e801901021a2479f8089053254e441c873f03062a840c293c7014e08320c2c1db0546089a0c1c68900323cfc00795391062416441e85ff0c5201f419080a101020bcc0d593c5190d0586065816080db1d5c848806c827f153c07f408f801e2eb201ec2a71899006600c803d02e900660078019007a1a24047849b2cf6024a047c00f0032499c180808f0c4e00f4343800f00320f44726862d03c620c482c8db3001e328ca4a854d14aa39fcbe380668153189c24e844904f1023e01e8689012602a4047410d8b1e01d405880bb04821fc2054c00f0032189c0d8831d0b1e21fc20e881d081e46243c386870305023e00780190c4e06c418e92670b1e01d404789c718f21742047c00f0032499c033862703c620cc41d87cd0fc21ff46d98d9f06f235f201ec03d0476163c18f8687011e061416997870252020a047c58f007a13cc18f982d001e006420d80a9011e04b4afa8a06815300f411d982d0d1202a40bb8091278e1b4c1ac876a815300f451880670b1e003c00c97390c5a0c7c09f810d2782179454794e70a9e367a01ec00f00320f44343803d015204b4933858f1b66367c0cb8d7d20be140cbc1839d2929065e6668333190d02a601e80a90252003c00c858f0d121a1c25d83d10092004c0868a852fce179431681970a9a539c6d941978b1e1a1c25d801307a22c6c27f40a9807a04a40078019064618a42c7868900ce10ec086868707a24f04bf385e50c5a18dc0cb905f29ce0ca42a6854f198a1b4405497130c35065e0078019007a163c21d810d2782179409481db050904362c79783041e18e466e403d801e2d7c0cb862d021a00f41a141978d0e163c66e9783001e00641e885e2830b004c2e584f318a60c7c279823b032d05d63448bab012504768c288330efe1da4b5f804d168504360078db281ff39fc03340838c5209b41418272801f003c132811c801f07cc007811d01060434123969918ce35ac48e8ceb0d1a0cbc4198831107a0d0ca2a877f0ee61e5423680ff1962287cb919051233606141f740ff81fe05d2007ca19023a18a404486690c420b7c14c80670d4a150c16c81f32316003a16fc2d905be020c67b81f3010633cc334800f106620c441e88350efe41643ca8d55069e019c1518d8714320474314867707e650d4a4c854d066d0b7e65d82d98c420e542a481f30c7907ee19281fa859714d4033411d81060472160d45121090af6310890a856f13f41fc8582835732146118d03035636ba142c28519110ad63c7878d0fc24164aa1882285531a8c29f854f0b86210c32087df104505ce0af823b02e613cc30c80a70b1e5dda152c66f10850a660b1823b16ce607c93d8a2124dd046e08d96f4825b18ac09642978fb2019a134c1e70bd60804111404da2fa1d0c0ed804c806700cc1cd4253806611d2127c03309cd09260198268848b00cc6e6423980661232118c0331ba908a6019845a844b00cc2e441fd80664f6a0fdc03324310766019835083ab00cc7ee41cf806629f20e6c0331e29071601991a2836700cc1a941b1806633e20cbc0332aed065601997a4832300cc915418380660c220bcc0332fa105de019907082e300ccba9415980665d3a0aac0332e3904ce01994bc825b00cc8594105806643fa081c03327f1040601981d480f700cc1bf404980664282009c0330ccd003e8c2888f0d19000e00c800f088217c450c80030d120124009810d075604048c288330f9a01ec1c8911f140205dc033407b888200642f88101230a20c482c88330efe1d5433b810d000601240818105025a2f0c46f8c5f0c525eb492583f303b601ec61b4105888200642f88101230a20c43b988330ed2040c007856d02ea0cbc33b956b273a07b48a98b070dc504060248019002604341d58003020611042f88a190cd226b43488833107a20d43bf8795020231d46098d4f2fb2492c3108c1f1736076c0338629064e2d9cab18cbc82031da48a38c69136654b460240138092040c22080190be2000c09d810101fa04cc0868105002605540964105821a003c2b685f1230a20c441e90590f2a04140969683142a102ca93827f167e230c23682a903160732082c00f0ada17c4283911f02aa060c205846d020904ce024800300321104081810101fa17c43448133230a20cc3aa876902b24e742474159821a17c40b88bc318be0b7432697ac8267006408680490206000c220801302e231d2009c4410be219ec34688330ed24e746028c1300263982080c033143204ec2f88101048e11d499b873b1f5e053c04581790cf61a344198831107a1dfc3e68773143e06442838133140208c4033815916ce)) (q (ReplayFast.packedGroup 6 0x6e3038f82802305b4040809f091d001e04983210022001c0b180a7068a4e3c8a68d6c800f022c00d80890d0e163c00890ed064201d4bc1800700ee31e404686b526de0074011802b020a023c30e8cab0a5a02cca9780f50041023e02d8b1c811b5e0c343858f023e186c31c86372f9a040a003c01b2f061a942c780290006188c3358627250a001c0ba8409029e023203ac08b003602242c7801121da08b40fa8029110e023c313895f00ea001cb7e81fd06222ac2047c58f000601dc9e085e50d4a09ac247407784e62a0403b40898036022c0cb8285002243b4116816703ea000c0148f3f0bfe37cc7ac850b04f9004604580111e7e17fc043c2f70495004600d808b012e189c003815b011200a408681570796021c0fa816705ee023c73581b3061e004204bc2f70116025c24f80ab21320eba055c08b003607d40b383491eed025e79f85ff0495023ec47835e8037022c04786b50c4e024c064886b0b1e23ac190945f1e6e006c08981471dae0c140be96fd045609e4121835a811f0754049408d8a8241b203ecae709a60e9a03bc6070946059c0fa8f828053022c08e4007811602ac190834500ee1a94044807d016602340be817b229a4f340ab82850422025c18a81d91336001c08a81f72dfa08b48da82f9011e082c1c3800304da523a003c1572352001c32d80d50a4a13f2003d1a91336055c14280bd016a004c014811124b602dc003845503a6501205bc3cd037502d68da802d04620ddc0d6409782ae199432f866301aa149427a408d8166022c1908417279901f60458321011205f48a6807d2572034419083450256025c18d82d5011901f6190808b011245340be807700fa0d5c057833d0342025c5788279060a35e203ec321011205ec8a6834500fa266c055927906160c848a6817b068a022405a80e903fa29ac6bc40b5846246d43438d7880fb0c84044817d02f6453403e80d3015e0d1418a835f0cc60b5495782391af101f604580890156030404b831b24de198c16a95f51af20c0c0d2812080ef01f403b80ad016a02dc05c927d040e0754c21407d80fa0d0c1038351090253fa055c32104820c6418b86632fed01f60538321068a05f48a692912bea00b418c807d01a2182a053c24f06760d42049c09301170954055808b02b6057c0b9933d0c5249f49529165014d05ce12a80ab00e24b7c12a808b02c6053c055829f0fc6215c314817317e2102431692d7035233cca9381f2853f435c12a848f0586022c055955d0c5249f40f7878881170c84045823b062d022e12a829f106e0954055832102fa02148aa808b094e160a045c25506424534154808b015649f49928a510cbe0f22154c2a9017602f40cf883705a632ac56642d3864209548a680ab24fa00ac01482390c763aa2045c4bd04aa02ac93e832102fa022c83083a085530c840be8255015649f404582a900fa019c12783a08553095414fc0ab15c9095612a8163064208ec5668253062e01dc1a1829f0da509560d886a3000619ac1908255055208ec98183170cc60ca497181e304de18b420c42a9906e095612a81e284cf2c541424255891e14fc0d8814f0d46095413782a917e218b413342a984aa09bc0d8814f000619ac19482a8808f14fc1ac804684cf592c15240a7814e3aa212ac23b0c5202440e693c70da606cc17a420782c60d4a0ced2670c564e542c08327033a276c0fc419d838a1b3c3158091064e0b4c11b84e92f965164952412d847e2d9424740d5817a02cc05c8752819303540968f3f050a000c00f826d01910356001826f01020a1400f859d091d03262c5811d2d52123a063c58b05da142a035c0c9018e3b7a00fc01f0542083200fd45f01fa006e192817b033a5c1436885552cf6035403582ff07520d9410381d504ce113400d801f04560cdc1aa82550cc618721d4d7052cf603543688555064a05ec0ce80ab11d649bc1d4849b263a006c94b43a9ae0a59ec06a86d10aaa129c22681d484a33a347e582511ee90e9e3358530873b000c0f3848e8737322c1c9c0810bd6321a165c07b05950e461ec83bc871f0f641e1438b87e211021c4c3b908810e161dd844087030e24220437f890a11021bcc48708810dd61f2844086df17d4220436b872611021b1c3eb08810d66280844086af14642b543558a32440a033c53700cd0d4e29c806686a314ec033434b883a019a1a1c41f00cd0cee2108066866f1574033416982d2019a0b1c16300cd093e260806680f712ec033407980f6093a008c07900210c761c0845086370c742ee4209819e0822062c0c504e10c263358d5483e31a048704025804a07c2182c6870e6d01ae039806a860712dc8724239a97608e2180c577154d0036028800c8413118410442fb863e281a17cc59507090bd6c10876a85e71a9c8ca413f8a9a04fa176c6af2d510b7e1c78440858f101c1ef844083070b1c162818285b3122422041f1805607c2001c0031b6109f6001827c8497000c125429980062762142c0031b690a0e001967c84e7000c484426f800640fa136c00327fd09960018c94847f000c6854227800635a2106c003152107ce0018c7283c7000c6d341b9800632020d8c0031b7106ae0018daa8353000c6c44185800633420c1c003187d05d60018d8482db000c648411d80062ed2047c3d308265b0a03ed6b700cd) (q (ReplayFast.packedGroup 6 0x34c055856d040a000c12d819b0ada1a14307801302d6000c043805903360d048aa825b00e61a14307822909f201d40b4800681a7034c50940bf810e02fa069c0b7010e51dc1a040c9810e032205bc087016e032609d80bf85e2007a05bc01f0296260a05ac13d1df102ae02d8c1c81435dac001405ba912000a01dcbc7065e00d60438be6805b1af49c9401f816e00d47ba801f130602040f380d2803f00d47ba8081003e00b40f38db2805b30c400fc003010e020405f80490bf600d47ba801f03ce00ec016805b200900ee04380351eea0aec54e89cd1f9500b605f8049006a3dd4040801f0c5a07a40ef81e5005a01cc31482c901420004029803b1f72185c02c840307fa1cd48da8fe91fe61d1c06e836d0299028600180bf009217ec01a81251f7d007e0018087010202fc02485fb006a3dd4050908d184a34145d682c901563f2c9bc8219003e000419696cb1fc502ae00180bf009200d47ba908d175a18a42fd8dad0b82041c64340a18006021c04080bf009217ec01a8f7500b75ddc7e582192bbe0002024c847000500d600180bf222e000c0168073017e533c0fa82470092400401a8ff3008213f4a86846903f2066403d81bd0392071c1aa8fb900020bf40558281233a1d1c3d38391071e0dc42db8ffb2f76401201ac0bf006a0ff4801404980061ef4342802d24063fec02482492f0d01260fa8247005a02fc7f9804108c60dc40fc8391037a07240e380490f4a3ee4000852f22ae0a04c3440359622000a016c003108e021c0168f75006a0aec54e8fcb137e296201ac003005a02fc88b80351f72085c00080810077021c7ba8219051a3f2a01ac087048e00b47ba80bf016a3d1c0e08081006a000402982191f96016c20183fd298603547f48ff3052200ec1b68fe3029a1d1c1174035800602fc88b8629024a0282016c087017e2434a67884b019200b40e3800100a607247dc81bd03ea0e8412380b51e8e016c20183fd1fd23fcc1b680d5006a05343a3822f149100d67a380bf016a016c06a8281048e02dc01a80391d1a3b8c13181451f963c6c06589b7123606347f1900108d6427480240d581ca038478d87191dc5032605f8059016b02dc4c18081019202d418f80d303ce3dd4865978681a702dc4e740c9810e02dc1b38a48817f000c04380bf0d061a7435a86b70eae01b457f8003010e02fc341869d0d6a1adc0368f750eae50ec7ff82bb03a209441ac80c180362e5a036c06d03e902fe1ae8002817b11fc31d40b98036376a05ac0b5016f04ec7ff814102863c6c8c38ee2816b021c1cb8a44815700ac053d5f5046e272a04bc08707320d82049c08703ea097c1cc82bb1bc9023e14b8002811b0494122408b831e109a044c7bd000500862a6854f0041021e150800280ef0b645d2404d864257dc314823b0f122a840f783168053183c9924025946a30740e88e44803f02040f38ccc80230b7c2a3821a800f57d411840038036009410681850d4e001c116801102ea19b403b86b10ee21e14001804d091d000e0038003030a08b403b848f05062e02003c0110006123c00386d1003e05d4012818528be0cdc43493b1031d004600880070646091c0ba82270a9219b403b81b10d461ac43c28771091e0834014818513ba05b2008c175044e152403b81b10d46004408e4007841a001c0ba8265091e060c043823f01ce0472043c265030a123c03b866f02da04b41138549272203f494782f2810708046a3407784de06c4247816d0cfe0204136817500064b643b687670e7e416403b84b101fe15349a886c304d2099c0c24077810205b400192d90ede1f4c3b382c50cfe09b40ba86af0d521ab436e859b09b603f499b820c80eb068c1ab4071803608b202fc559038e4712019d46d01e604e2012c007041900860b18066803700840128a81004201d417b802100e200cc01280750532017c00d930903c6431414a93b3152901d601980750966138400d80250066049403686b5085501c6019801b004212cc984807101921a1c0ca401b8042006c02f820c8037008408e848f04da000c2598077070e138c07e96a90b16006c1424077823a123c1e0816c80371a1c01080250036120c03b967b091e09cc13680030966391cb54808310aa16241068d91000e0c942bc940f03f6189c16b81b9198e06ac0eb83331c85020e0f5802f0c8a5aa203ac02100e901de010803300eb046409280710da62ada019c033004209b4b1e8003000e0a0c2478e2d0309006e019801b21da069a00dc02100360e74040401b804a008400d4025804a4294019c0210419009601080eb0bfe3cfc010808721da0832010d309004a008425997c300c5009603a80db00ea0494087811709664b940108685054202249d180832a42437c944813727161ad40ca8077244a009488c96e324360ce2012d4bb024a1a1425992bf006604cc0129442810712cc34282a100ea02249d183d52682043c08b94bb024a065408080828113045c25992e500421a1404480252e124a241ae408980421a1479d835c80eb01d40404077817e040c2d1407589664b9407e8077295601d40a581f50542211c7b385e5054e2cc49128ebd17cd01de15082ba80eb07d408b80210d0a0a8425981450296018427d88472d22028c2508b58804348940108403108d00860a586850542158491283f53065) (ReplayFast.packedGroup 6 0x483ca0a4023805a036400d8005009e00a4005801300620074031813b016202bc068802726e200e40c380df290a0314387835924a5004e00980d90052006c002802b003a008cafa805b045a179406880b301620f5c03c822500d601ec08b86a5014e02ac0fa816b295608f47bf85f9004a367a016c0d9003600140278029001602c405780d1004e00ac00e80232bea0bf400980b31caa5214387871b23ca398c01683d7044a00fc307402d81b200a4068801b00563a9474f806f05623a6a014c0b1015e0344002801b009e009c01680b101a20364002805b00d6045c055816b047a05ca013c02b003a008cafa8027027203fc0a480b50d6e3ebc01481010285013e013801d024600fe08b80aa805b00b406c803f022e03d201fc02b00c100b6013801b003a001419480d900b602ac09180d101ae00fc06b80d1009e025406c80c30266044c03f802c809f3f5c1a680e0807f0a2c01f857b03120ca4013801d1aee01a40558123010e028c027807f1dd902ae0158023003a09e2051c189010e013c76e8ecf069a0b8c055404f83120314bfa8e85232e013a043cf271ca63ab4b0b84251d0500b60168f3102063c62016c051005a3e3407d8fa6805b062414382e3005a3a8477a883f06fe08d2016c45d02fd003606c800b003a018c09d80310312035c06c81bd005a1094b0b80392fea037c006871107021c9c0278fd280733ccc797806f1e5100b60c4829d1d063ccc78b8359069a03ca002c02d015e02c406a80130036034406b80d9018606f40158027003a018c09d80f1000a0524158812d0146500c0438121025e002c7918e950072061c06f829d07020032097c28b1e4a3bac74b84330539048680990151f423c8480c80530512061c2bd8256810f04ec09080870b0e05141ac90351e563e941bc817e825b04ec07a8121010e044c1ac85870289044e81a90311faa040e02a80fb88ba058207ac0f5203a408404a901481eb03d480d806f202503d6145803f202103c6086802d8026006c06880d701b200ac35a86b7020a041c274822d003e0ac450e8b13146a03c435386b10ee206dc16c808101d22e2c09b83a31ac1004e02480b300560074031814900260f5c020810502062c3a009c013009200740318117004e006c00280d901a2035c05980af0056008c07c94bb0232042435a86b71f5e13a401680fb022603d48119243039e09240b8835706964dc447e817313e6404a07accc7183a279c4fb900b01e9044e7d7812e805b0ac4163401380920074013801b000a0344057802b004657d401680f92976042400986b71f5e04b4089402d822e02c4016417395060b64531402d8056007401195f5004e46d4121802d062505ae015801d004657d40588243028504de0b5813718d104b6057860e810f04840c7812c807b021c01e4029810e00a20b6c0871d6d000e0ce800282d7021c1604099810e02620b4c0870499059e909800282c7021c952415f810e2bda0adc0871661055e043895a82ab021c8d74151810e27f20a6c08705f5052e04386aa828f021ca5a4145810e30e20a1c08728b904de04394508267021c945412f810e0542096c08716bd04ae0438a9c8243021c67b411f810e5dda08ed78500050466bab8002822f021cb484115a1fa000a089c08726490446a868002821f5c7c001410da716000a085d0970005042634d8002820f1a6400141058d9a000a081c695000503fe342800281f31a0c00140f5810e2932079c08719e503ae0438ae881d3021c67540e5810e2782070c087149d0376043834081b7021c68240d5810e0cfa069c0871a1103262fd8002817f021c62640bd810e0aea05bc08705e102d634e8002815b021c5ba40ab810e312204dc08719f901d60438d0c80e7021c65040419042000a005c01b003e01cc77e80751de6010457e81491d5e061c3ab800b25663b7c02a807f1da209ec6ed8ec5043206fc1c291ec80ff010c9b880f880eb0104035c37300c3006c15840418006007c0398efd1df23bc40378ef301463b4403a8edf04f61d5c005806b00a61a5c020806300c205240588eaf030e026c1be837b1dee3bbc03f8eff0b8a02f203fd2d308ce1bac751807f048e0644762409b8006007c0398efd1df23bc403181491d5e018405980af015a04ec0378ef301463b4403a8edf04f61d5c005806b0d2e500c1eb8eff0b5e06fc76281f5299e07e4092815504920604159831d0c1e29d48918eb4808301d476f80731dfa3be4778806f1de6028c76880411d8a08640404075810e1d5c06b909105760afc09284d480e701d40398ef080eb026c03a983b1dbd026e77983751df101d60398ef1010208745298ed080e70d8c77c40338d460a943b9866f065e07c41d240078156001c05b8ee900663c8c064902101be01cc1ac81090db61c0a039c003000e02dc77480331e46032481080df290a1c3c38b87050f5a042c80983f72036026c5bb8425053a3a5422297a1203d00ce00f8149017d001e5098087003e001c0cf8341064205240194007816e02ac069800700e6021c001814f065215b41a091551786058c2a780752e2a21543f0868509f212bc4114073810e066c99e814f065215b4039813b068245541a382fd02c609dc14d854f00ea597c15a8efb1e6a3eac7e18bbd156604bc60881c3073e1c3a039c9830a0a02d47994007810e)))) (q (q (ReplayFast.packedGroup 6 0x2401a4007800e002404085d51849001e004862d000e2d241648c250c520cbc2d780810326084c2f58fa3000a037418f89f8800f002461280810b161794197867d0402001c02880550bb1001e0068201065e001c17281270cd6162c00982cd05a20b3c10085e5065e18bc318867d003600b42dd880f102e205440988110f9a1e543d88859069e3d8c155818b031a15340b7813d028206bc3fb85570612511c1048d77056e0e2a016c1270e2a17941db84fd09f6153403d94211ec6061c155885510ae05743f0873d04461c6c0f4815314d214aa003c66b0b16003400982d1059e080438a85e5065e002431786310cfa1dd43bc86e70eee1d54409885d0f2213b47b1834f076e1534155818b003613d403d83091456082400384050712072c0f4836b0b51004e33e86a310521dd4b12400d8b161c54197862f0c6219f4257864f001a0804b128b4d0ef21534409980309d9003632785e5065e19f400682e90ef200b4409805305250036257871500a2049c8bf803e801318bc318867d0d4619bc16280430b16011400485e50e2a004c197800d00a608040169153024e00fc018854d0f1e20a425784f88027010c00983350101004e00984af00121c542f280450086162c162867d0d4618b42588063076e16dc27a84fb0c120cdc09388010ece0bac373885d00be011c027405f8bca3d04162805f0b1608cc2d48061098e4e72031c5e50b160b1433e830d0b76205c373804705cd018626e80fd025603ac99b80e480bf1abc26584c905de0b72004c30d0011013e00d80f3072a03a404d813f1049012639c956a8013011402182c50c5e18c4024832f219a00343ba87770bd61da43c8956b00120d3a024c04500860b1433e86a30c5a006c07980a1008e026c1738b4d027e1dd44f580e8808f0ca40568bf10131011602182c50cde1a8cab6862303d61db43b390d7100e1dcc5ca84eb265a12bc1c385b3219a1fac26484df01e5010e06d832f00860b140734043858a18bc318808101b60cbc29996250eea1ddc0c587690efe1e44ab5834f03b60774155815b008624f40228ccc808718b402140458e8a5f02021d37917e24b8c11d81630cc6261a018c031069d00fe0189420807304ec0124031830e03da016c6e70eee21743c890eb00ca0d3a006c58b058a0cbc33e82e7169a062c3ba87790eee1da4409879125b216ec1a7805501ed00060838000800728a405f88e9023a024463f8bc706d230f40068003055a31c40aa8005008e2fc404e80a880572b445ac8151187900262c5802b03da032c01681eb065e0b1433f866f0d4600c4029800900aa5dcc28a87750ef21ee44148813055e1bb42dd875d0eca1b7c2cf85a10ba61ed43e480e30ade132c28d854b23f20962018c0cb008a00aa016c18b08da1544a93885510ae1da43bb939d04e2454a015c32f058a591c7b18b4d21b207ac42a8203030e032c3b4939d217645e4bdf40298c420e5435183a68033591c62d96452492062c0288018804f0cb417e802703ea002c0148ba501ba2d640078f7a8053056ca168105004e09845ac4027854e0202012c0b70001007e1298a34803b0b6407440158d6e1ad4bc1805f051e44340b64013803603ca005d08d03c100160aa81628003043435a86b700020014bc1800b00be055c861801480170004bc18089017a002c00e801306b20ae43ab83311749004e00080bd2f06004c7d891372db9004e056808900022e9407f801301022d645a48533065e153c7f2807b02f1007600d8b97003603cc00081ff009217940408c710442303a005c10d000203fc01281590d6a5e0c0248dc30cc2185a002c0af017600040248215041e032499f4001800a020400580250002055402485e50112006c1168013080a0ff42018027003d002e0028155015e043435a87573072002c8fd8a42800b001400d8089010200040248405003e100c1fe8025003a17941168013004f009ca60842501da15ec7e68feb1fea033c1e740278326020401481e7004d00a635181930046009e06d8033190d008ea148f050b1630aa002c01d021a1ad43ab80050016290c35b806c801707d400d8089021a1ad402489df003e002c3ab8b1300460e0a005c2d900ee002c04d8081054e3f22011c08110e6130c1458f72800b043435a80890036012407f875700d6277cc1c97110086001458781352dc6114c1d5401d821a008c0ab801c804702040118001040202fc0148023002619f401582a30092004c17e832d2336473c7f2878d004e1ba2015c081004600041008025023e02f40b18bf1187900a60408023000208040448c7e804f15342a7857100f6007c1fc8110804702040128dad004a0a8c00980d31856079c9248c8a802702040098023004a05540ab80bd021a049435a8027000204a46db4027a1864dfa011c0810056006c6188d871b66079c0c78f7701723faa009c0270216032407c80b5020a006c35b86b50026008a013cdb7010200a410b810d0d6e1ad402f80268057006c0448012805304a4000402783ea097c04b40258192042a011cfcd0eae01b47bb8275137e056a00ec0d721221d5c0af40139b520d646c3400d869605a2005c38d05b235da002c01301b2006c002804f0052002c0168031003a018c09d80b1015e034401382fd018606f400680232042286c79986f31f8207248b88f7f1e9e) (q (ReplayFast.packedGroup 5 0x1d9c3b8873f20b2012c13480e901a6163c09f930d2d39003e0fa8004801b321c00281db184a55ac3b3877301b60b14040800503b6011c19796452492316cb23962508da09fc15581870149001600d800f001a001444e80470d4602041b7801702ce04541168019002a008401280bf015a051c04f40258102011c35183a3004e2d62010c01b001e0014040836f002e059c44e811500320054116800d008e1a8c01a83a31691005e04085eb008e0e6c615802701a5003e00780f9023202040068005008e309464380db1b3e14cc2a785731516153403d80670042053c06e8ccd1ef6087c08d400f810200340238c25190e36b416280070105003600680db00360034002800f0cde011c3518081005a02fc96c836f0bd61dc486b80d3022a08b402587eb01d205440a3400d8062011c196832f001a188c015400d803600140128047065e00c41cd808106de059c35b800f03ce03e408c802d07260034638822d113a1a8c1d3807d070e57bcb31801718f236fc00c4031808e0cbc6434019804a016402b400f8076011a002c0a1000a321c00d8005178e0204007822d008e1a8c782826b29fa052c5ac40058036003c00c8081045a011c351867f00720cbc0188c0f184a0e8c5a4804d000a301c601839502c9013600d822d001e00640238039065e00c404086a3184a0e8c5a4804d0036303c467802501ba010400a90291f460d6402c8057032500c6023832f010214cc2a6854f00f6008406e80308073006c040800f045a011c351803501b63c140a3814b006d006604080470072307463f809b0032079c6cf400f950602045098a8b03ce3e1402380e1001e28a2023cc31008e024c35386a90c8a324c0408db319a6079c96c84430eda36dc403814d0b4e2a141e8836e808f006c050822d19260b1404080751b66252c0f381b52b4e2edc4a0804f15260c9c5d7804719a5013e0a58a92808f0094425862b266e024418392cb04f2001427440458036361a021c0a1183900b601691012d7900fe0508c7e807b0dbc045403781d2188406d401d803a026a018c25d205100b604c80be804f079cb22832f000e4b640f385330ece49242368773031609fc066400d8d46322c0068c8701020dbc5e381e72e7202f40fa801b16b231c401e826b1eda063c268945a801b03e406481090d6a00dc06492288013079c5198d1729fa000c0134007800e00342f286a30102321c5e381e700122d6400d80bd03ea00f402e80c718e213447b640098d46006c638897d0011004e00d8c70801b020400985eb0019004e0038c86801b028400d8081000e1a8c116805d18fe2d645e384010013000c6334007800e) (ReplayFast.packedGroup 4 0x38407e8073101602fc19087710b0e1554ab68181094e0214056400980360eac06d80f3031e006c079809b003a128c1ac9034800f002400380da8033006c6be40078032002400185e50102001c6434019801236ca00bc01b1a95002600d800901e6005c04085eb000e31c200bc0090089000600080028013005c514800f010217ac00b8003000202fc64980090d4625f461e81cd18cd005e00780810b1617ac0f38049066a08040f385eb058a1334c0e400f801e0202003c00704020cbca938d4710ae19342dc400f984a30c400d800f002a2cec05e81f5006a04c400180010bca1a8c0058f6d002e059c0c78359214e3dac60e85410756016c21f83370595005e00d8003006a005409880bd03ea002c7b686a3001e2cec00085e50c02008c11684cf07fe3daa00ac00300020232007c01b181d00360648002800b150404740038006010c00d8003006a303c5e3800d143a00140ed80470a8a003c6018429072a0c04323400f8006284c00d8003001e04946078bc7008e00d41978005012203fc0c0817d032a053cb2f807a8007006c0068081008e000c079802718e1000e001803f001a020402380270142026a001c0150a8a003400281db008e000c0148c668007003c0018046802b003c0068041002a151402380810d4619fc01392d90eda))) (q (ReplayFast.packedGroup 3 0x202c0fa80bd0a9a1dc496c82db05c2324c32184d12bde43aa009c00f0012007400880030102179401e8f0504d603f43108013004e2d640108c668027250499b8bb68023011400c800f010200740048011021e153429980128023079c35180030bca01c400d802f0022005c01080c08003000400f40258002094a00dc01b1aed008e00081c4804300040bb401d9516003c00480811452009c5494009801e036c0048081003a000c00d800103ce03cc2f280c9031e03840e680731c5a094c0a3401d800e034a004c0070012000c06480d28013006c00080db01e6003c0c78009000600dc07485e50102079c0778e2d057a) (q (ReplayFast.packedGroup 2 0x3f46d98c87058a00cc19789ab175a4cdc000400b80060014008801d0012003c6d9801314b2002a009c0170026358200bc02306d23332009c425071a0004324400b9b660204004800f001649246434005802200140384003800602042f28011003a003c004818f03ce0cac42a80130d5e01c42d68025021e) (ReplayFast.packedGroup 1 0x1001a001c001800f001202046d680271915000e0038db680030004351801501250006040801d0012003c00180050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35569 : (runProg 6 (evenMask 217) (s35569,get4 s35569 0) p35569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h56 h64 h68 h80 h84 h90 h91 h107 h108 h110 h114 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,(R Z7760 u28 28),(R u1 Z3 1)⟩,⟨Z926,(R (R Z4938 u14 14) u90 90),Z926,Z926⟩,⟨(R u68 Z1857 68),(R Z5368 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6534 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4093 u14 14),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u7 Z1141 7),(R Z5037 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z5492 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z6982 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z456,Z4421,Z456,Z456⟩,⟨(R Z1469 u30 30),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2253,(R Z5637 u127 127),Z2253,Z2253⟩,⟨Z3390,(R Z7168 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4792 u90 90),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u65 Z1703 65),Z5256,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5780 u56 56) u120 120),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3593,Z7558,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,(R Z7787 u108 108),(R u65 Z28 65)⟩,⟨(R Z992 u28 28),(R (R Z4958 u14 14) u91 91),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u117 Z1914 117),(R (R Z5402 u90 90) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z2789 62),Z6682,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4191 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1177,(R Z5062 u84 84),Z1177,Z1177⟩,⟨Z2074,(R (R Z5518 u56 56) u120 120),Z2074,Z2074⟩,⟨(R Z3123 u108 108),(R Z7018 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z490 u90 90),Z4563,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 Z1536 126),(R (R Z5172 u84 84) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2310,(R (R Z5669 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3449,Z7257,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z749 71),(R Z4837 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R Z5292 u114 114),Z1743,Z1743⟩,⟨Z2576,(R (R Z5842 u114 114) u127 127),Z2576,Z2576⟩,⟨Z3641,Z7597,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3868,(R Z7828 u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4977 u14 14),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1953,(R (R Z5430 u91 91) u127 127),Z1953,Z1953⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4271 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5086 u84 84) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R (R Z5563 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z7087,Z3231,Z3231⟩⟩,⟨⟨(R u16 Z553 16),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5200 u90 90),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u62 Z2354 62),(R Z5707 u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3515,Z7320,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z817 1),Z4876,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u43 43),(R (R Z5316 u90 90) u91 91),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2643,Z6055,Z2643,Z2643⟩,⟨Z3690,(R Z7678 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3997,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1113,(R Z5007 u14 14),Z1113,Z1113⟩,⟨(R u7 Z1987 7),(R Z5456 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z6926,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4339 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5109 u84 84) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2185 u108 108) u110 110),Z5598,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3328,(R Z7124 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z632,(R (R Z4750 u14 14) u127 127),Z632,Z632⟩,⟨Z1654,Z5225,Z1654,Z1654⟩,⟨Z2431,(R (R (R Z5740 u56 56) u114 114) u120 120),Z2431,Z2431⟩,⟨Z3548,(R Z7508 u108 108),Z3548,Z3548⟩⟩,⟨⟨Z869,(R (R Z4908 u14 14) u84 84),Z869,Z869⟩,⟨Z1823,(R Z5342 u90 90),Z1823,Z1823⟩,⟨Z2664,Z6226,Z2664,Z2664⟩,⟨Z3735,(R Z7734 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3782,(R (R Z7764 u28 28) u108 108),(R u1 Z11 1)⟩,⟨Z942,(R (R Z4942 u14 14) u90 90),Z942,Z942⟩,⟨Z1871,(R Z5375 u90 90),Z1871,Z1871⟩,⟨(R u117 Z2746 117),(R (R Z6554 u28 28) u108 108),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z289,(R (R (R Z4111 u14 14) u56 56) u120 120),Z289,Z289⟩,⟨(R u7 Z1148 7),(R (R Z5042 u14 14) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,(R (R (R Z5498 u91 91) u114 114) u127 127),Z2041,Z2041⟩,⟨Z3071,Z6990,Z3071,Z3071⟩⟩,⟨⟨(R Z463 u14 14),(R (R Z4460 u56 56) u120 120),(R Z463 u14 14),(R Z463 u14 14)⟩,⟨Z1481,(R (R Z5142 u84 84) u114 114),Z1481,Z1481⟩,⟨Z2257,(R (R Z5644 u56 56) u120 120),Z2257,Z2257⟩,⟨Z3417,Z7203,Z3417,Z3417⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4803 u91 91),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1713,(R Z5262 u114 114),Z1713,Z1713⟩,⟨Z2507,(R Z5788 u127 127),Z2507,Z2507⟩,⟨Z3610,(R Z7574 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R Z7792 u108 108),(R u65 Z32 65)⟩,⟨Z1023,(R (R (R (R Z4963 u14 14) u56 56) u91 91) u120 120),Z1023,Z1023⟩,⟨Z1927,(R (R (R Z5407 u90 90) u114 114) u127 127),Z1927,Z1927⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6702,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4203,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1196,(R (R Z5067 u84 84) u114 114),Z1196,Z1196⟩,⟨(R Z2080 u120 120),(R (R Z5529 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3181 62),Z7034,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z499,Z4621,Z499,Z499⟩,⟨Z1553,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z1553,Z1553⟩,⟨Z2320,(R (R Z5684 u56 56) u120 120),Z2320,Z2320⟩,⟨Z3472,Z7267,Z3472,Z3472⟩⟩,⟨⟨(R u16 Z768 16),(R (R Z4846 u56 56) u120 120),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1756,(R Z5297 u127 127),Z1756,Z1756⟩,⟨Z2584,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2584,Z2584⟩,⟨Z3647,(R Z7623 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,Z7848,(R u65 Z68 65)⟩,⟨Z1077,(R Z4981 u14 14),Z1077,Z1077⟩,⟨Z1962,(R Z5436 u91 91),Z1962,Z1962⟩,⟨(R u57 Z2944 57),Z6899,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4289 u90 90) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1244 57),(R (R Z5090 u84 84) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2141,Z5570,Z2141,Z2141⟩,⟨(R Z3235 u64 64),Z7093,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u62 Z2365 62),Z5712,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3522,(R (R Z7358 u28 28) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4886 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1793 107),(R (R Z5325 u90 90) u91 91),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2647,Z6114,Z2647,Z2647⟩,⟨Z3696,(R Z7689 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4056 u14 14),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z5013 u14 14),Z1121,Z1121⟩,⟨(R u7 Z1995 7),(R (R Z5463 u91 91) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6931,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5116 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2228 107),Z5603,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3341,Z7140,Z3341,Z3341⟩⟩,⟨⟨Z644,Z4772,Z644,Z644⟩,⟨(R Z1658 u80 80),(R (R Z5232 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u107 Z2440 107),(R (R Z5750 u56 56) u120 120),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3564,Z7513,Z3564,Z3564⟩⟩,⟨⟨Z880,(R (R (R Z4915 u14 14) u84 84) u114 114),Z880,Z880⟩,⟨Z1830,(R Z5352 u90 90),Z1830,Z1830⟩,⟨Z2669,(R Z6363 u28 28),Z2669,Z2669⟩,⟨Z3741,(R Z7743 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,Z7769,(R u1 Z15 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z4947 u14 14) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1897 u53 53),(R Z5380 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2761 117),(R Z6586 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z293,(R Z4135 u84 84),Z293,Z293⟩,⟨(R u71 Z1163 71),(R (R (R Z5054 u14 14) u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2055 u56 56),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6999 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z473,Z4473,Z473,Z473⟩,⟨Z1490,(R Z5150 u84 84),Z1490,Z1490⟩,⟨Z2261,Z5653,Z2261,Z2261⟩,⟨Z3425,(R Z7223 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4812 u91 91) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z5270,Z1726,Z1726⟩,⟨(R u121 Z2547 121),(R Z5822 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,(R Z7589 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R Z7799 u108 108),(R u1 Z40 1)⟩,⟨(R Z1046 u53 53),(R Z4967 u14 14),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1934,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1934,Z1934⟩,⟨Z2843,Z6887,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z321 71),(R Z4229 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),(R (R Z5072 u84 84) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2089 57),(R (R Z5539 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7049 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4640 u56 56) u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1562,(R (R Z5186 u84 84) u127 127),Z1562,Z1562⟩,⟨Z2336,(R Z5692 u127 127),Z2336,Z2336⟩,⟨Z3498,(R Z7274 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4856 u56 56) u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1762 u114 114),(R (R Z5302 u114 114) u127 127),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2619,(R (R (R Z5860 u56 56) u114 114) u120 120),Z2619,Z2619⟩,⟨Z3658,Z7634,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z4989 u14 14),Z1088,Z1088⟩,⟨(R Z1972 u110 110),(R (R Z5442 u91 91) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2948 57),Z6906,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4311 u90 90) u127 127),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u57 Z1251 57),(R (R Z5095 u84 84) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2149,(R (R Z5584 u56 56) u120 120),Z2149,Z2149⟩,⟨(R u126 Z3306 126),Z7102,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z615,(R (R Z4735 u14 14) u90 90),Z615,Z615⟩,⟨Z1633,(R Z5209 u91 91),Z1633,Z1633⟩,⟨Z2409,Z5727,Z2409,Z2409⟩,⟨Z3528,Z7390,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z851 65),(R Z4892 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1799 107),(R Z5330 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2655,(R Z6130 u28 28),Z2655,Z2655⟩,⟨Z3712,Z7703,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4064 u14 14) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,(R (R (R Z5018 u14 14) u56 56) u120 120),Z1126,Z1126⟩,⟨(R u71 Z2010 71),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6957,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4379,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5121 u84 84) u114 114),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2234 107),Z5610,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3376,Z7147,Z3376,Z3376⟩⟩,⟨⟨Z651,Z4777,Z651,Z651⟩,⟨(R u1 Z1672 1),(R Z5241 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,Z5766,Z2459,Z2459⟩,⟨Z3570,(R Z7522 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z887,(R (R Z4921 u14 14) u90 90),Z887,Z887⟩,⟨(R Z1843 u4 4),(R (R Z5357 u90 90) u114 114),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2680,Z6394,Z2680,Z2680⟩,⟨Z3753,(R Z7747 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,Z7775,(R u65 Z20 65)⟩,⟨Z971,(R (R Z4952 u14 14) u91 91),Z971,Z971⟩,⟨Z1902,(R (R Z5397 u90 90) u114 114),Z1902,Z1902⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6638 u108 108),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z298,(R (R (R Z4177 u56 56) u84 84) u120 120),Z298,Z298⟩,⟨(R u71 Z1171 71),(R (R Z5058 u84 84) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2061,Z5510,Z2061,Z2061⟩,⟨Z3115,Z7007,Z3115,Z3115⟩⟩,⟨⟨Z484,Z4523,Z484,Z484⟩,⟨(R Z1498 u125 125),(R (R Z5156 u84 84) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2295,(R (R Z5660 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3441,(R Z7244 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4823 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,Z5275,Z1735,Z1735⟩,⟨Z2561,(R (R Z5835 u56 56) u120 120),Z2561,Z2561⟩,⟨Z3632,(R (R Z7593 u28 28) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R Z7813 u108 108),(R u1 Z44 1)⟩,⟨(R u117 Z1056 117),(R Z4972 u14 14),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1948,(R Z5424 u91 91),Z1948,Z1948⟩,⟨(R u117 Z2864 117),(R Z6891 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4251 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R (R Z5078 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5545 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3204 126),Z7082,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z4671 u127 127),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1579,(R Z5194 u90 90),Z1579,Z1579⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5697 u114 114) u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3505,(R Z7288 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u16 Z783 16),(R Z4862 u114 114),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1768,(R Z5312 u127 127),Z1768,Z1768⟩,⟨Z2635,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2635,Z2635⟩,⟨Z3672,(R Z7647 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3884,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1103,(R (R Z5001 u14 14) u127 127),Z1103,Z1103⟩,⟨Z1977,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z6915,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4325 u91 91),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1296,(R (R (R Z5101 u84 84) u91 91) u127 127),Z1296,Z1296⟩,⟨Z2160,Z5591,Z2160,Z2160⟩,⟨Z3321,(R Z7118 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z626,(R (R Z4745 u14 14) u114 114),Z626,Z626⟩,⟨Z1641,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1641,Z1641⟩,⟨(R Z2426 u43 43),(R Z5732 u114 114),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3534,Z7499,Z3534,Z3534⟩⟩,⟨⟨Z859,(R (R Z4901 u56 56) u120 120),Z859,Z859⟩,⟨Z1818,(R Z5335 u90 90),Z1818,Z1818⟩,⟨Z2660,Z6162,Z2660,Z2660⟩,⟨Z3727,(R Z7723 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z247,(R Z4079 u14 14),Z247,Z247⟩,⟨(R u7 Z1132 7),(R (R (R Z5033 u14 14) u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R (R Z5482 u91 91) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z6973,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4399 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5128 u84 84),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R (R u107 Z2238 107) u108 108),Z5625,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3384,(R Z7163 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4782,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1695 65),Z5248,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u16 Z2469 16),Z5772,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3577,(R Z7529 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4931 u14 14) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1850,(R Z5363 u90 90),Z1850,Z1850⟩,⟨(R Z2689 u56 56),(R Z6411 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3759,(R Z7753 u28 28),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R Z7761 u28 28),(R u1 Z5 1)⟩,⟨Z935,(R (R Z4939 u14 14) u90 90),Z935,Z935⟩,⟨(R u68 Z1860 68),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6538 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z286,(R Z4096 u14 14),Z286,Z286⟩,⟨(R u7 Z1143 7),(R (R (R Z5039 u14 14) u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R (R Z5493 u91 91) u127 127),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6983,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z460,Z4443,Z460,Z460⟩,⟨(R Z1470 u30 30),(R Z5138 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2254,(R Z5638 u114 114),Z2254,Z2254⟩,⟨Z3412,Z7170,Z3412,Z3412⟩⟩,⟨⟨Z705,(R (R (R Z4796 u56 56) u90 90) u120 120),Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5257 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z5782 u127 127),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3595,Z7559,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,Z7788,(R u65 Z29 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z4959 u14 14) u91 91),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1919,(R (R Z5403 u90 90) u114 114),Z1919,Z1919⟩,⟨(R u62 Z2790 62),Z6683,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4192 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1182,(R Z5063 u84 84),Z1182,Z1182⟩,⟨(R Z2077 u120 120),Z5519,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7026,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4565 u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1541 126),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2316,Z5670,Z2316,Z2316⟩,⟨Z3469,Z7260,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),Z4839,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1749,Z5293,Z1749,Z1749⟩,⟨Z2579,(R (R Z5844 u56 56) u120 120),Z2579,Z2579⟩,⟨Z3642,Z7603,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3873,Z7834,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4978 u14 14) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R Z5431 u91 91),Z1954,Z1954⟩,⟨(R u57 Z2941 57),Z6896,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,(R Z4273 u90 90),Z334,Z334⟩,⟨Z1235,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z5565 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3232 u64 64),Z7088,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 Z559 16),(R (R Z4699 u56 56) u120 120),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5201 u90 90),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u62 Z2356 62),Z5709,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3517,(R Z7322 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),(R Z4877 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),(R (R Z5317 u90 90) u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2644,Z6079,Z2644,Z2644⟩,⟨Z3691,Z7679,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),Z4021,(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨Z1114,(R (R (R Z5009 u14 14) u56 56) u120 120),Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R (R Z5458 u91 91) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z6927,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4343 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1358,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1358,Z1358⟩,⟨(R Z2187 u110 110),Z5600,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3333,(R Z7132 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z635,(R Z4751 u84 84),Z635,Z635⟩,⟨(R Z1655 u80 80),Z5227,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2432 107),(R (R Z5742 u114 114) u127 127),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3550,Z7509,Z3550,Z3550⟩⟩,⟨⟨Z875,(R (R Z4910 u14 14) u84 84),Z875,Z875⟩,⟨Z1824,(R Z5344 u90 90),Z1824,Z1824⟩,⟨Z2665,Z6239,Z2665,Z2665⟩,⟨Z3737,(R Z7736 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R (R Z7765 u28 28) u108 108),(R u1 Z12 1)⟩,⟨Z943,(R (R Z4944 u14 14) u90 90),Z943,Z943⟩,⟨Z1893,(R (R Z5376 u90 90) u114 114),Z1893,Z1893⟩,⟨(R u117 Z2755 117),(R (R Z6555 u28 28) u108 108),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z290,(R (R (R Z4112 u14 14) u56 56) u120 120),Z290,Z290⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5044 u14 14) u56 56) u114 114) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,(R (R (R Z5500 u56 56) u91 91) u120 120),Z2052,Z2052⟩,⟨(R Z3092 u64 64),(R Z6992 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z464,Z4464,Z464,Z464⟩,⟨Z1484,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1484,Z1484⟩,⟨Z2258,(R (R Z5650 u56 56) u120 120),Z2258,Z2258⟩,⟨Z3420,Z7204,Z3420,Z3420⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4806 u91 91),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1714,(R (R Z5265 u56 56) u120 120),Z1714,Z1714⟩,⟨(R u57 Z2509 57),(R Z5817 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7578 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,Z7794,(R u65 Z33 65)⟩,⟨Z1024,(R (R Z4964 u14 14) u91 91),Z1024,Z1024⟩,⟨Z1928,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1928,Z1928⟩,⟨(R u126 Z2818 126),Z6710,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4215,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1199,(R Z5068 u84 84),Z1199,Z1199⟩,⟨(R Z2081 u120 120),(R Z5531 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z3182 62),Z7039,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z514,Z4623,Z514,Z514⟩,⟨Z1554,(R (R Z5181 u84 84) u114 114),Z1554,Z1554⟩,⟨Z2321,(R Z5687 u114 114),Z2321,Z2321⟩,⟨Z3475,(R Z7268 u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u16 Z775 16),Z4847,(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R Z1759 u114 114),(R Z5298 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2585,(R Z5852 u127 127),Z2585,Z2585⟩,⟨Z3649,Z7624,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R Z7849 u108 108),(R u65 Z69 65)⟩,⟨Z1079,(R Z4983 u14 14),Z1079,Z1079⟩,⟨Z1963,(R (R Z5437 u91 91) u114 114),Z1963,Z1963⟩,⟨(R u57 Z2945 57),Z6900,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4291 u90 90) u114 114),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u57 Z1245 57),(R (R Z5091 u84 84) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2143,(R Z5571 u127 127),Z2143,Z2143⟩,⟨Z3237,(R Z7097 u28 28),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1606,(R Z5206 u90 90),Z1606,Z1606⟩,⟨(R Z2370 u14 14),(R (R Z5714 u56 56) u120 120),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3524,(R Z7360 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z845 65),Z4887,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1794,Z1794⟩,⟨Z2648,Z6115,Z2648,Z2648⟩,⟨Z3707,(R Z7692 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4059 u14 14) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,(R Z5014 u14 14),Z1123,Z1123⟩,⟨(R u7 Z1996 7),(R Z5465 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4364 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z5117 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2230 107),(R (R Z5605 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3372,(R Z7141 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z646,Z4773,Z646,Z646⟩,⟨Z1659,(R Z5234 u127 127),Z1659,Z1659⟩,⟨(R Z2451 u127 127),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3566,Z7514,Z3566,Z3566⟩⟩,⟨⟨Z882,(R (R Z4916 u14 14) u84 84),Z882,Z882⟩,⟨Z1832,(R Z5353 u90 90),Z1832,Z1832⟩,⟨Z2670,Z6379,Z2670,Z2670⟩,⟨Z3747,(R (R Z7744 u28 28) u108 108),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,Z7771,(R u1 Z16 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R (R Z4949 u14 14) u56 56) u90 90) u120 120),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1898,(R (R Z5381 u90 90) u127 127),Z1898,Z1898⟩,⟨(R u117 Z2764 117),Z6594,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z294,(R Z4159 u84 84),Z294,Z294⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5055 u14 14) u56 56) u120 120) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2056 u56 56),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3102,Z7003,Z3102,Z3102⟩⟩,⟨⟨Z477,Z4475,Z477,Z477⟩,⟨(R Z1495 u125 125),(R (R Z5151 u84 84) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2262,Z5655,Z2262,Z2262⟩,⟨Z3427,Z7225,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),Z4813,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1728,(R Z5271 u114 114),Z1728,Z1728⟩,⟨(R u121 Z2548 121),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,(R Z7590 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,Z7801,(R u1 Z41 1)⟩,⟨(R Z1049 u53 53),(R Z4968 u14 14),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1937,(R Z5419 u91 91),Z1937,Z1937⟩,⟨(R (R Z2848 u53 53) u56 56),Z6888,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4231 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5073 u84 84) u90 90) u91 91),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5541 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3200 126),Z7054,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4647 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1566,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1566,Z1566⟩,⟨Z2339,(R Z5693 u114 114),Z2339,Z2339⟩,⟨Z3500,(R Z7283 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u16 (R Z779 u14 14) 16),(R Z4858 u127 127),(R u16 (R Z779 u14 14) 16),(R u16 (R Z779 u14 14) 16)⟩,⟨(R Z1763 u114 114),(R Z5306 u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2620,(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),Z2620,Z2620⟩,⟨Z3661,(R Z7639 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1089,(R (R Z4990 u14 14) u127 127),Z1089,Z1089⟩,⟨(R Z1974 u110 110),(R Z5444 u91 91),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2949 121),Z6910,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4315 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5096 u84 84) u91 91) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R (R (R Z5585 u56 56) u120 120) u127 127),Z2151,Z2151⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7103 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4736 u14 14) u91 91),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1634,(R Z5211 u91 91),Z1634,Z1634⟩,⟨Z2411,(R (R Z5729 u56 56) u120 120),Z2411,Z2411⟩,⟨Z3530,(R Z7393 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4893 u114 114) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1802 107),(R Z5332 u90 90),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2656,Z6138,Z2656,Z2656⟩,⟨Z3713,Z7707,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4065 u14 14),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,(R Z5019 u14 14),Z1127,Z1127⟩,⟨(R u71 Z2012 71),(R Z5471 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4383,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2235 107),(R (R Z5614 u56 56) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3378,Z7153,Z3378,Z3378⟩⟩,⟨⟨Z683,(R Z4778 u114 114),Z683,Z683⟩,⟨(R u65 Z1689 65),Z5242,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u16 Z2461 16),(R Z5767 u127 127),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3572,(R Z7523 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4926 u14 14),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1845,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1845,Z1845⟩,⟨Z2681,Z6395,Z2681,Z2681⟩,⟨Z3754,(R Z7749 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,Z7777,(R u65 Z21 65)⟩,⟨Z974,(R (R Z4953 u14 14) u91 91),Z974,Z974⟩,⟨(R u117 Z1903 117),(R Z5398 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6646,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R Z5059 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2067,Z5511,Z2067,Z2067⟩,⟨(R Z3118 u108 108),Z7011,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z487 u90 90),Z4525,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1499 u125 125),(R Z5165 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2296,Z5664,Z2296,Z2296⟩,⟨Z3443,(R Z7252 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),(R Z4825 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1736,(R Z5276 u127 127),Z1736,Z1736⟩,⟨Z2566,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2566,Z2566⟩,⟨Z3633,(R Z7594 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,Z7815,(R u1 Z45 1)⟩,⟨(R u117 Z1058 117),(R (R Z4973 u14 14) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1949,(R (R Z5425 u91 91) u114 114),Z1949,Z1949⟩,⟨(R (R Z2876 u120 120) u127 127),Z6892,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4255 u90 90) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5080 u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5548 u56 56) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3206 126),Z7083,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z546,(R Z4676 u114 114),Z546,Z546⟩,⟨Z1581,(R Z5195 u90 90),Z1581,Z1581⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5699 u56 56) u120 120),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3506,Z7307,Z3506,Z3506⟩⟩,⟨⟨(R u16 (R Z784 u14 14) 16),(R (R Z4865 u56 56) u120 120),(R u16 (R Z784 u14 14) 16),(R u16 (R Z784 u14 14) 16)⟩,⟨Z1771,(R (R Z5313 u90 90) u91 91),Z1771,Z1771⟩,⟨Z2637,Z5947,Z2637,Z2637⟩,⟨Z3675,(R (R Z7648 u28 28) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3885,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1104,(R Z5002 u14 14),Z1104,Z1104⟩,⟨(R u7 Z1981 7),(R Z5452 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6919,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4327 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5102 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2161,(R (R Z5595 u56 56) u120 120),Z2161,Z2161⟩,⟨Z3322,Z7120,Z3322,Z3322⟩⟩,⟨⟨Z628,(R Z4746 u14 14),Z628,Z628⟩,⟨Z1643,(R Z5220 u91 91),Z1643,Z1643⟩,⟨(R Z2427 u43 43),(R (R Z5735 u56 56) u120 120),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3545,(R Z7502 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z864,(R (R Z4904 u14 14) u84 84),Z864,Z864⟩,⟨Z1819,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1819,Z1819⟩,⟨Z2661,Z6178,Z2661,Z2661⟩,⟨Z3729,(R Z7728 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4081 u14 14),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1135 7),(R Z5034 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6976,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,(R (R Z4411 u56 56) u120 120),Z436,Z436⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5131 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z5629 u56 56) u120 120),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3385,Z7164,Z3385,Z3385⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4786 u90 90),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1698 65),Z5250,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u16 Z2472 16),(R Z5773 u127 127),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3579,(R Z7535 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z4935 u14 14),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u68 Z1851 68),(R Z5365 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2700,(R Z6434 u108 108),Z2700,Z2700⟩,⟨Z3760,(R Z7754 u28 28),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,(R Z7762 u28 28),(R u1 Z7 1)⟩,⟨Z938,(R (R Z4940 u14 14) u90 90),Z938,Z938⟩,⟨(R u68 Z1863 68),(R (R Z5372 u90 90) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6542 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z287,(R (R Z4099 u14 14) u114 114),Z287,Z287⟩,⟨(R u7 Z1145 7),(R Z5040 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2031,(R (R Z5494 u91 91) u114 114),Z2031,Z2031⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6985,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4445 u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1471 u30 30),(R Z5140 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2255,(R (R (R Z5640 u56 56) u114 114) u120 120),Z2255,Z2255⟩,⟨Z3413,Z7172,Z3413,Z3413⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4799 u91 91),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1706,Z5258,Z1706,Z1706⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z5786 u56 56) u120 120),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3596,(R Z7562 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z7789,(R u65 Z30 65)⟩,⟨(R (R Z995 u4 4) u28 28),(R (R (R Z4960 u14 14) u91 91) u114 114),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1924,(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),Z1924,Z1924⟩,⟨(R u62 Z2792 62),(R Z6690 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4195 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1184,(R Z5065 u84 84),Z1184,Z1184⟩,⟨Z2078,Z5522,Z2078,Z2078⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7027 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4567 u114 114),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u126 Z1542 126),(R (R Z5177 u84 84) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2318,(R Z5671 u127 127),Z2318,Z2318⟩,⟨Z3470,(R Z7261 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R Z754 u80 80),Z4842,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1751,(R (R Z5295 u56 56) u120 120),Z1751,Z1751⟩,⟨Z2581,(R Z5846 u127 127),Z2581,Z2581⟩,⟨Z3644,(R Z7608 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R Z7844 u108 108),(R u65 Z66 65)⟩,⟨Z1070,(R Z4979 u14 14),Z1070,Z1070⟩,⟨Z1957,(R Z5432 u91 91),Z1957,Z1957⟩,⟨(R u57 Z2942 57),(R Z6897 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4275 u90 90),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u57 Z1239 57),(R (R Z5088 u84 84) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R Z5566 u114 114),Z2136,Z2136⟩,⟨(R Z3233 u64 64),Z7090,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4723 u56 56) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1603 u127 127),(R (R Z5202 u90 90) u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2360 62),Z5710,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3519,Z7337,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4880 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1791 u43 43),(R (R (R Z5321 u90 90) u91 91) u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2645,(R Z6086 u108 108),Z2645,Z2645⟩,⟨Z3692,(R Z7683 u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),(R Z4025 u114 114),(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨Z1116,(R Z5010 u14 14),Z1116,Z1116⟩,⟨(R u7 Z1992 7),(R Z5459 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z6928 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4347 u91 91) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),(R Z5113 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2188 u108 108) u110 110),Z5601,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3337,(R (R Z7133 u28 28) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z638,(R (R (R Z4765 u56 56) u84 84) u120 120),Z638,Z638⟩,⟨(R Z1656 u80 80),Z5228,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u107 Z2434 107),(R (R Z5744 u56 56) u120 120),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3551,Z7510,Z3551,Z3551⟩⟩,⟨⟨Z877,(R (R Z4911 u14 14) u84 84),Z877,Z877⟩,⟨Z1826,(R (R Z5346 u90 90) u114 114),Z1826,Z1826⟩,⟨Z2666,Z6359,Z2666,Z2666⟩,⟨Z3738,(R (R Z7737 u28 28) u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R Z7766 u28 28),(R u1 Z13 1)⟩,⟨Z956,(R (R Z4945 u14 14) u90 90),Z956,Z956⟩,⟨(R Z1894 u53 53),(R Z5377 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2757 117),(R Z6562 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z291,(R Z4116 u14 14),Z291,Z291⟩,⟨(R u71 Z1158 71),(R (R Z5045 u14 14) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2053 u56 56),(R Z5501 u91 91),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6996 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z467,(R Z4468 u127 127),Z467,Z467⟩,⟨Z1485,(R (R Z5147 u84 84) u127 127),Z1485,Z1485⟩,⟨Z2259,(R (R (R Z5651 u56 56) u120 120) u127 127),Z2259,Z2259⟩,⟨Z3422,(R Z7205 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4807 u91 91) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5267 u127 127),Z1723,Z1723⟩,⟨(R u57 Z2516 57),(R (R Z5820 u56 56) u120 120),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3614,(R Z7584 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3841,Z7796,(R (R u65 Z34 65) u67 67)⟩,⟨Z1025,(R (R (R Z4965 u14 14) u91 91) u127 127),Z1025,Z1025⟩,⟨Z1931,(R (R Z5411 u90 90) u127 127),Z1931,Z1931⟩,⟨Z2825,Z6884,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),Z4223,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1203,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1203,Z1203⟩,⟨(R Z2082 u120 120),Z5532,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z3188 62),Z7046,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4627 u114 114),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1557,(R (R (R Z5182 u84 84) u114 114) u127 127),Z1557,Z1557⟩,⟨Z2332,(R (R Z5690 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3489,Z7270,Z3489,Z3489⟩⟩,⟨⟨(R u16 Z776 16),(R Z4848 u127 127),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1760,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1760,Z1760⟩,⟨Z2586,(R (R (R Z5854 u56 56) u114 114) u120 120),Z2586,Z2586⟩,⟨Z3651,(R Z7628 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R Z7851 u108 108),(R u65 Z70 65)⟩,⟨Z1080,(R Z4984 u14 14),Z1080,Z1080⟩,⟨Z1966,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1966,Z1966⟩,⟨(R u57 Z2946 57),Z6903,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u57 Z1248 57),(R (R Z5092 u84 84) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R (R (R Z5574 u56 56) u114 114) u120 120),Z2145,Z2145⟩,⟨(R u126 Z3302 126),Z7099,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4732 u127 127),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u16 Z1614 16),(R (R Z5207 u90 90) u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2401,Z5715,Z2401,Z2401⟩,⟨Z3525,(R Z7366 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z847 65),(R Z4888 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1796 107),(R Z5327 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2649,Z6122,Z2649,Z2649⟩,⟨Z3708,(R (R Z7693 u28 28) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4060 u14 14) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,(R (R Z5015 u14 14) u114 114),Z1124,Z1124⟩,⟨(R u7 Z1997 7),(R Z5466 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6950,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4368 u91 91) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),(R Z5119 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2232 107),(R Z5607 u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3373,Z7145,Z3373,Z3373⟩⟩,⟨⟨Z647,Z4774,Z647,Z647⟩,⟨(R u1 Z1663 1),Z5236,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z5762 u114 114),Z2454,Z2454⟩,⟨Z3568,(R Z7518 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z884,(R (R (R (R Z4918 u14 14) u56 56) u84 84) u120 120),Z884,Z884⟩,⟨Z1835,(R Z5355 u90 90),Z1835,Z1835⟩,⟨Z2674,Z6382,Z2674,Z2674⟩,⟨Z3750,(R Z7745 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3791,(R Z7772 u108 108),(R u1 Z17 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z4950 u14 14) u90 90),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1899,(R Z5390 u90 90),Z1899,Z1899⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6614 u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z295,(R Z4163 u84 84),Z295,Z295⟩,⟨(R u71 Z1167 71),(R (R Z5056 u14 14) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2057,(R (R Z5508 u91 91) u127 127),Z2057,Z2057⟩,⟨Z3104,Z7004,Z3104,Z3104⟩⟩,⟨⟨Z479,Z4485,Z479,Z479⟩,⟨(R Z1496 u125 125),(R Z5152 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2264 u43 43),Z5656,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3428,Z7227,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),Z4816,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z5272,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5827 u114 114) u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3619,(R Z7591 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R Z7808 u108 108),(R u1 Z42 1)⟩,⟨(R u117 Z1053 117),(R Z4969 u14 14),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1945,(R Z5420 u91 91),Z1945,Z1945⟩,⟨(R Z2850 u56 56),Z6889,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4243 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1210,(R (R Z5075 u84 84) u90 90),Z1210,Z1210⟩,⟨(R u121 Z2115 121),Z5543,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3201 126),Z7063,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4651 u114 114),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1571,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1571,Z1571⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z5695 u56 56) u114 114) u120 120),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3501,Z7284,Z3501,Z3501⟩⟩,⟨⟨(R u16 (R Z780 u14 14) 16),Z4860,(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨(R Z1764 u114 114),(R (R Z5310 u56 56) u120 120),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2623,(R (R Z5866 u56 56) u120 120),Z2623,Z2623⟩,⟨Z3663,Z7641,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z4996 u14 14) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1975 u110 110),(R Z5447 u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2951 121),Z6912,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4319 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R (R Z5097 u84 84) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2157,(R Z5586 u127 127),Z2157,Z2157⟩,⟨Z3318,Z7107,Z3318,Z3318⟩⟩,⟨⟨(R Z621 u14 14),(R Z4737 u14 14),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1637,(R Z5212 u91 91),Z1637,Z1637⟩,⟨Z2415,Z5730,Z2415,Z2415⟩,⟨Z3531,(R Z7491 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4895 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),(R Z5333 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2658,Z6146,Z2658,Z2658⟩,⟨Z3715,(R Z7708 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4067 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,(R (R Z5020 u14 14) u127 127),Z1128,Z1128⟩,⟨(R u71 Z2013 71),(R (R Z5472 u91 91) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,Z6965,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),Z4391,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5126 u84 84) u127 127),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R (R u107 Z2236 107) u108 108),Z5615,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3380,(R Z7154 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z686,Z4779,Z686,Z686⟩,⟨(R u65 Z1692 65),(R (R Z5244 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u16 Z2463 16),(R Z5768 u114 114),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3574,(R Z7526 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4927 u14 14),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1847,(R Z5361 u90 90),Z1847,Z1847⟩,⟨Z2682,(R Z6409 u28 28),Z2682,Z2682⟩,⟨Z3756,(R (R Z7750 u28 28) u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R Z7778 u108 108),(R u65 Z22 65)⟩,⟨Z977,(R (R Z4955 u14 14) u91 91),Z977,Z977⟩,⟨(R u117 Z1905 117),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6674 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5060 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,Z5514,Z2069,Z2069⟩,⟨(R Z3120 u108 108),Z7016,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z488,(R (R Z4541 u56 56) u120 120),Z488,Z488⟩,⟨(R u126 Z1530 126),(R Z5167 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2299,Z5665,Z2299,Z2299⟩,⟨Z3445,(R (R Z7253 u28 28) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z746 71),(R Z4832 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,Z5285,Z1739,Z1739⟩,⟨Z2567,(R Z5837 u127 127),Z2567,Z2567⟩,⟨Z3635,(R Z7595 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3864,(R Z7823 u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1060,(R Z4974 u14 14),Z1060,Z1060⟩,⟨Z1950,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1950,Z1950⟩,⟨(R u57 Z2938 57),Z6893,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4259 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5081 u84 84) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5550 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3208 126),Z7084,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u16 Z547 16),(R (R (R Z4681 u56 56) u114 114) u120 120),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1582,(R Z5197 u90 90),Z1582,Z1582⟩,⟨(R Z2347 u125 125),(R (R Z5705 u56 56) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3510,Z7308,Z3510,Z3510⟩⟩,⟨⟨Z811,Z4866,Z811,Z811⟩,⟨(R Z1787 u43 43),(R (R Z5314 u90 90) u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2640,Z6030,Z2640,Z2640⟩,⟨Z3677,(R Z7650 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z3886,(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z1105,(R Z5005 u14 14),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R (R Z5453 u91 91) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6920,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4331 u91 91),Z387,Z387⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5105 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2162,Z5596,Z2162,Z2162⟩,⟨Z3323,Z7121,Z3323,Z3323⟩⟩,⟨⟨Z629,(R (R (R Z4748 u14 14) u56 56) u120 120),Z629,Z629⟩,⟨Z1650,(R (R Z5221 u91 91) u127 127),Z1650,Z1650⟩,⟨(R u107 Z2428 107),Z5736,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3546,Z7503,Z3546,Z3546⟩⟩,⟨⟨Z866,(R (R (R Z4905 u14 14) u84 84) u90 90),Z866,Z866⟩,⟨Z1820,(R (R Z5339 u90 90) u127 127),Z1820,Z1820⟩,⟨Z2662,Z6179,Z2662,Z2662⟩,⟨Z3732,Z7730,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4084 u14 14),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1137 7),(R (R Z5035 u14 14) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R (R Z5488 u91 91) u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),(R Z6978 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,(R (R Z4412 u56 56) u120 120),Z440,Z440⟩,⟨Z1447,(R (R Z5132 u84 84) u114 114),Z1447,Z1447⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z5635 u56 56) u120 120),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3386,Z7165,Z3386,Z3386⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4787 u90 90),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1700 65),Z5251,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2475 u64 64),(R (R (R Z5776 u56 56) u114 114) u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3589,Z7537,Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4936 u14 14) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u68 Z1854 68),(R Z5366 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6442,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3762,(R Z7757 u28 28),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R (R Z7763 u28 28) u108 108),(R u1 Z9 1)⟩,⟨Z940,(R (R Z4941 u14 14) u90 90),Z940,Z940⟩,⟨(R Z1865 u108 108),(R Z5374 u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6550 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z288,(R (R Z4100 u14 14) u114 114),Z288,Z288⟩,⟨(R u7 Z1146 7),(R (R Z5041 u14 14) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2035,(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),Z2035,Z2035⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6988 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4459 u56 56) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1472 u30 30),(R Z5141 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2256,(R (R Z5642 u114 114) u127 127),Z2256,Z2256⟩,⟨Z3415,(R Z7184 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4800 u91 91),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1712,Z5261,Z1712,Z1712⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3609,(R Z7568 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R Z7791 u108 108),(R u65 Z31 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z4961 u14 14) u91 91),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1925,(R (R Z5406 u90 90) u114 114),Z1925,Z1925⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6694 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4199,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,(R Z5066 u84 84),Z1193,Z1193⟩,⟨(R Z2079 u120 120),Z5525,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7032 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z493,(R Z4587 u127 127),Z493,Z493⟩,⟨(R u126 Z1546 126),(R (R Z5178 u84 84) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2319,(R Z5681 u114 114),Z2319,Z2319⟩,⟨Z3471,Z7265,Z3471,Z3471⟩⟩,⟨⟨(R u16 Z764 16),(R Z4843 u114 114),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1753,Z5296,Z1753,Z1753⟩,⟨Z2582,(R (R Z5850 u56 56) u120 120),Z2582,Z2582⟩,⟨Z3645,(R Z7614 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,Z7846,(R u65 Z67 65)⟩,⟨Z1076,(R Z4980 u14 14),Z1076,Z1076⟩,⟨Z1960,(R Z5433 u91 91),Z1960,Z1960⟩,⟨(R u57 Z2943 57),Z6898,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4283 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z5089 u84 84) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,(R (R Z5569 u56 56) u120 120),Z2140,Z2140⟩,⟨(R Z3234 u64 64),(R Z7091 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z575,(R (R Z4724 u56 56) u120 120),Z575,Z575⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5203 u90 90),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u62 Z2362 62),(R Z5711 u114 114),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3521,(R Z7357 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z840 65),(R Z4883 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1792,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1792,Z1792⟩,⟨Z2646,Z6094,Z2646,Z2646⟩,⟨Z3694,Z7685,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4052 u14 14) u84 84),Z194,Z194⟩,⟨Z1118,(R (R Z5011 u14 14) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6929,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),(R (R Z5114 u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2226 107),(R Z5602 u114 114),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3339,(R Z7135 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z641,Z4771,Z641,Z641⟩,⟨(R Z1657 u80 80),(R Z5229 u114 114),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u107 Z2438 107),(R Z5746 u127 127),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3563,(R Z7512 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z879,(R (R Z4914 u14 14) u84 84),Z879,Z879⟩,⟨Z1829,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1829,Z1829⟩,⟨Z2668,(R Z6362 u28 28),Z2668,Z2668⟩,⟨Z3739,(R Z7739 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R Z7768 u28 28),(R u1 Z14 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z4946 u14 14) u90 90) u114 114),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R Z1895 u53 53),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2758 117),(R Z6563 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z292,(R (R Z4120 u14 14) u127 127),Z292,Z292⟩,⟨(R u71 Z1161 71),(R (R (R Z5046 u14 14) u114 114) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2054 u56 56),(R (R Z5502 u91 91) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6997 u28 28) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z470,Z4469,Z470,Z470⟩,⟨Z1487,(R Z5149 u84 84),Z1487,Z1487⟩,⟨Z2260,(R Z5652 u127 127),Z2260,Z2260⟩,⟨Z3424,(R Z7217 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,Z5269,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5821,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3615,(R Z7588 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7798,Z35⟩,⟨Z1044,(R Z4966 u14 14),Z1044,Z1044⟩,⟨Z1933,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1933,Z1933⟩,⟨Z2842,Z6885,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z320 71),Z4227,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R Z5071 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2083,Z5535,Z2083,Z2083⟩,⟨(R u62 Z3191 62),Z7048,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4639 u56 56) u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1560,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1560,Z1560⟩,⟨Z2334,Z5691,Z2334,Z2334⟩,⟨Z3491,Z7273,Z3491,Z3491⟩⟩,⟨⟨(R u16 Z777 16),(R Z4853 u114 114),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R Z1761 u114 114),(R Z5301 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2613,(R (R Z5856 u114 114) u127 127),Z2613,Z2613⟩,⟨Z3656,(R Z7633 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R (R (R Z4988 u14 14) u56 56) u120 120),Z1082,Z1082⟩,⟨(R Z1971 u110 110),(R Z5441 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2947 57),Z6905,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1250 57),(R (R Z5094 u84 84) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2147,(R (R Z5576 u114 114) u127 127),Z2147,Z2147⟩,⟨(R u126 Z3303 126),Z7100,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,(R (R Z4733 u14 14) u84 84),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5208 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2404,(R Z5716 u127 127),Z2404,Z2404⟩,⟨Z3527,(R Z7388 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4891 u56 56) u114 114) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,(R Z5329 u90 90),Z1797,Z1797⟩,⟨Z2651,Z6126,Z2651,Z2651⟩,⟨Z3710,(R Z7695 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4063 u14 14) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,(R Z5016 u14 14),Z1125,Z1125⟩,⟨(R u71 Z2007 71),(R (R Z5467 u91 91) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6955 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4371,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1439,(R Z5120 u84 84),Z1439,Z1439⟩,⟨(R u107 Z2233 107),Z5609,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3375,Z7146,Z3375,Z3375⟩⟩,⟨⟨Z649,Z4776,Z649,Z649⟩,⟨(R u1 Z1666 1),Z5239,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u16 Z2458 16),(R (R Z5765 u56 56) u120 120),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3569,Z7520,Z3569,Z3569⟩⟩,⟨⟨Z885,(R (R (R Z4920 u14 14) u84 84) u127 127),Z885,Z885⟩,⟨Z1839,(R Z5356 u90 90),Z1839,Z1839⟩,⟨Z2675,(R Z6386 u108 108),Z2675,Z2675⟩,⟨Z3752,(R Z7746 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,Z7774,(R u1 Z18 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R (R Z4951 u14 14) u90 90) u127 127),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u117 Z1900 117),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6622,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z296,(R (R Z4167 u84 84) u114 114),Z296,Z296⟩,⟨(R u71 Z1169 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,Z5509,Z2058,Z2058⟩,⟨Z3106,(R Z7005 u108 108),Z3106,Z3106⟩⟩,⟨⟨Z481,Z4521,Z481,Z481⟩,⟨(R Z1497 u125 125),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2267 u43 43),(R Z5657 u114 114),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3430,Z7243,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),Z4819,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,(R (R Z5274 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5829 u56 56) u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3620,(R Z7592 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,Z7810,(R u1 Z43 1)⟩,⟨Z1054,(R Z4971 u14 14),Z1054,Z1054⟩,⟨Z1947,(R Z5421 u91 91),Z1947,Z1947⟩,⟨(R u117 Z2863 117),Z6890,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4248,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R (R Z5077 u84 84) u90 90),Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z5544,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3203 126),(R Z7064 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4663 u56 56) u120 120),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1574,(R (R Z5193 u90 90) u91 91),Z1574,Z1574⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5696 u114 114),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3503,Z7285,Z3503,Z3503⟩⟩,⟨⟨(R u16 (R Z782 u14 14) 16),Z4861,(R u16 (R Z782 u14 14) 16),(R u16 (R Z782 u14 14) 16)⟩,⟨Z1765,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1765,Z1765⟩,⟨Z2632,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2632,Z2632⟩,⟨Z3670,(R Z7643 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3883,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R Z1101 u30 30),(R (R (R Z4999 u14 14) u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1976 u110 110),(R (R Z5448 u91 91) u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2952 121),(R Z6913 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4320 u91 91),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2159,Z5588,Z2159,Z2159⟩,⟨Z3319,Z7116,Z3319,Z3319⟩⟩,⟨⟨Z625,(R Z4743 u14 14),Z625,Z625⟩,⟨Z1639,(R (R Z5216 u91 91) u114 114),Z1639,Z1639⟩,⟨(R Z2423 u43 43),(R Z5731 u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3533,(R Z7497 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z856 65),(R Z4897 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u67 67),(R (R Z5334 u90 90) u114 114),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2659,(R Z6154 u108 108),Z2659,Z2659⟩,⟨Z3725,(R Z7714 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4072 u14 14),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R Z5030 u14 14) u114 114),Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z5481 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),(R Z6972 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4397 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5127 u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z5616 u127 127),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3382,Z7158,Z3382,Z3382⟩⟩,⟨⟨Z695,(R (R Z4781 u56 56) u120 120),Z695,Z695⟩,⟨(R u65 Z1694 65),(R Z5246 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u16 Z2467 16),(R (R Z5771 u56 56) u120 120),(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3575,(R (R Z7527 u28 28) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z4930 u14 14),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u68 Z1848 68),(R (R Z5362 u90 90) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2686,(R Z6410 u28 28),Z2686,Z2686⟩,⟨Z3757,(R Z7752 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z7782,(R u65 Z23 65)⟩,⟨Z983,(R (R Z4956 u14 14) u91 91),Z983,Z983⟩,⟨(R u117 Z1911 117),(R Z5401 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2772,Z6678,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4187 u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z5061 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,(R Z5515 u114 114),Z2071,Z2071⟩,⟨(R Z3121 u108 108),Z7017,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4543 u56 56) u120 120),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u126 Z1535 126),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2308,(R Z5666 u114 114),Z2308,Z2308⟩,⟨Z3446,(R Z7255 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4835 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,(R (R Z5289 u56 56) u120 120),Z1740,Z1740⟩,⟨Z2573,(R (R (R Z5840 u56 56) u114 114) u120 120),Z2573,Z2573⟩,⟨Z3637,(R Z7596 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3866,Z7825,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4976 u14 14) u56 56) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1951,(R Z5429 u91 91),Z1951,Z1951⟩,⟨(R u57 Z2939 57),Z6894,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4269 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5559,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7085 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z550,(R (R (R Z4683 u56 56) u114 114) u120 120),Z550,Z550⟩,⟨(R Z1600 u91 91),(R Z5198 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u62 Z2351 62),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3512,Z7318,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z814 1),(R Z4867 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R (R Z5315 u90 90) u91 91),Z1788,Z1788⟩,⟨Z2642,Z6046,Z2642,Z2642⟩,⟨Z3689,Z7665,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R Z3898 u14 14),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1112,(R (R Z5006 u14 14) u114 114),Z1112,Z1112⟩,⟨(R u7 Z1986 7),(R Z5454 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6923,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4332 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1312 u28 28),(R Z5108 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5597 u127 127),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3326,Z7123,Z3326,Z3326⟩⟩,⟨⟨Z631,(R Z4749 u14 14),Z631,Z631⟩,⟨(R Z1653 u80 80),Z5222,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2429,(R Z5737 u127 127),Z2429,Z2429⟩,⟨Z3547,Z7506,Z3547,Z3547⟩⟩,⟨⟨Z868,(R (R Z4907 u14 14) u84 84),Z868,Z868⟩,⟨Z1821,(R Z5341 u90 90),Z1821,Z1821⟩,⟨Z2663,(R Z6218 u108 108),Z2663,Z2663⟩,⟨Z3733,(R Z7733 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z270,(R Z4092 u14 14),Z270,Z270⟩,⟨(R u7 Z1139 7),(R (R Z5036 u14 14) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),Z6980,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z450,(R Z4419 u127 127),Z450,Z450⟩,⟨Z1461,(R Z5133 u84 84),Z1461,Z1461⟩,⟨(R u107 Z2241 107),Z5636,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3388,Z7166,Z3388,Z3388⟩⟩,⟨⟨(R Z703 u110 110),(R Z4789 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1701 65),(R (R Z5255 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2488,(R (R Z5778 u114 114) u127 127),Z2488,Z2488⟩,⟨Z3591,(R Z7557 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z917,(R (R (R Z4937 u14 14) u90 90) u91 91),Z917,Z917⟩,⟨Z1856,(R (R Z5367 u90 90) u114 114),Z1856,Z1856⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6518 u108 108),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3763,(R (R Z7759 u28 28) u108 108),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35569 ok35569)
