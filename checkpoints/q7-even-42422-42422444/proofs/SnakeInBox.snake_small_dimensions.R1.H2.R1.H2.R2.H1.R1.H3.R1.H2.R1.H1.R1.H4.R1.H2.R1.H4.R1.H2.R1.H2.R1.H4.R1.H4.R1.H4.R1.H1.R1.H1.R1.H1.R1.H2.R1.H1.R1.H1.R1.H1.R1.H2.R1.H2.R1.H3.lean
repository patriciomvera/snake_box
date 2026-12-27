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
private def s37009 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 999889283538681892) (lf 90117)) (node (lf 1368103) (lf 112155286732840) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 109964048269376) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 101166881308680) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1663115) (lf 94567060045864) (lf 7453367408067613327408) (lf 1663115)) (node (lf 130304007577765) (lf 1116987273641361452) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 8486511196778003169364) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 693631314334793740) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1220629) (lf 12885426183) (lf 1220629) (lf 1220629)) (node (lf 11437260579116744491030) (lf 12482723892) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967005383) (lf 1103509461987557396) (lf 14967005383) (lf 14967005383)) (node (lf 3260681) (lf 7453232284685629177876) (lf 3260681) (lf 3260681))) (node (node (lf 172045) (lf 837753097467363352) (lf 172045) (lf 172045)) (node (lf 106115557171377) (lf 13422362678) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070879) (lf 666609712007053320) (lf 14967070879) (lf 14967070879)) (node (lf 3424567) (lf 6272631660065350516762) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204359) (lf 3482023) (lf 1044936279760633894) (lf 1204359)) (node (lf 126455515504774) (lf 1116994970222805032) (lf 126455515504774) (lf 126455515504774)) (node (lf 128107132035271) (lf 9150566950839874437184) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960227) (lf 104459510726664) (lf 16040960227) (lf 16040960227))) (node (node (lf 647199) (lf 94567328546860) (lf 909834889216999492) (lf 647199)) (node (lf 3154468903) (lf 9150422824656682041388) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 14630551642) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023655) (lf 7453277316283856453644) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 1117004866834595916) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 954875276826345524) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 48933972287513) (lf 1103492970386636836) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211543) (lf 7305793440084505690132) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 7822257240352062128152) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 1035951066443415606) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 792714901499052040) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 855785094605422618) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 8560199068592405823526) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 13690830888) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698520779) (lf 123158724870216) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 114355115524104) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695919) (lf 425991) (lf 7305793463174249873470) (lf 1695919)) (node (lf 8781505959783715651750) (lf 9150539918246993887276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322158224) (lf 126452293746788) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 893021) (lf 909804096448970764) (lf 893021) (lf 893021))) (node (node (lf 5972893719) (lf 15033524320) (lf 5972893719) (lf 5972893719)) (node (lf 12953559213) (lf 119855223881780) (lf 12953559213) (lf 12953559213)) (node (lf 104576584816600607743361050) (lf 1103492970789290026) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3359011) (lf 828747003898052630) (lf 3359011) (lf 3359011))) (node (node (lf 10625756967207314849808) (lf 918817895323631640) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 117111747289221) (lf 8043645209526441345082) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 82469277843464) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 1044919782925336602) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 83571943833624) (lf 7453376411968333201450) (lf 1237127)) (node (lf 24741897609229) (lf 126450683117608) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 123158993305676) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007715) (lf 666609716570521612) (lf 1007715) (lf 1007715))) (node (node (lf 114361021636748) (lf 123154631229494) (lf 8560181070686570725444) (lf 114361021636748)) (node (lf 1466419) (lf 112155286749236) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 134704133701640) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 693635712381304852) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107389979) (lf 16644137080) (lf 6107389979) (lf 6107389979)) (node (lf 106115691405487) (lf 981886979388424246) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241820749) (lf 1103490773108179006) (lf 6241820749) (lf 6241820749)) (node (lf 3440941) (lf 909828289865531414) (lf 3440941) (lf 3440941))) (node (node (lf 15235113123) (lf 126454038577176) (lf 15235113123) (lf 15235113123)) (node (lf 13490512067) (lf 8265123232001670463546) (lf 13490512067) (lf 13490512067)) (node (lf 128108608413863) (lf 936838887815544840) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 8560081973902582349860) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3408231) (lf 7010555472807673069606) (lf 155659)) (node (lf 56628003282983) (lf 426024) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874309) (lf 112163071557696) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273269289) (lf 936845484885409800) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 112711552868493) (lf 109960491499560) (lf 891809489148756016) (lf 112711552868493)) (node (lf 130303739076749) (lf 918828887084285996) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 1035944469373681748) (lf 14027448519) (lf 14027448519)) (node (lf 958517) (lf 738667310608580620) (lf 958517) (lf 958517))) (node (node (lf 3556974613) (lf 105561572507659) (lf 3556974613) (lf 3556974613)) (node (lf 11437512784544503480342) (lf 954868679756480564) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14966907031) (lf 909811794976522266) (lf 14966907031) (lf 14966907031)) (node (lf 3195149) (lf 7453250299084138692628) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 981868287690702872) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151792) (lf 13690830902) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510338137) (lf 747674506507681800) (lf 6510338137) (lf 6510338137)) (node (lf 3391803) (lf 738675007189975066) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3375481) (lf 855775194571587622) (lf 1335435)) (node (lf 57727112241189) (lf 1008911876090232872) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044949476249747652) (lf 1008911878103760960) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15235375275) (lf 107758045659144) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187975) (lf 11543863340) (lf 108863999901766) (lf 1187975)) (node (lf 7449468967) (lf 9150449846254446313516) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632368042000) (lf 14630764634) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1693419988264583256) (lf 909828289194442764) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256524826167014998022) (lf 116557561495636) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 103916399583387) (lf 13690830900) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769369) (lf 1044925281758674980) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326231) (lf 7453376399873705295892) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 7527136356769936703512) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 126450683117622) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930162520133) (lf 891794094777597960) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162439) (lf 101165405241370) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 828759099868315690) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 116554944118824) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921925) (lf 1117002666804543560) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648386740300070958) (lf 5534689831825006821388) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 139277) (lf 8456142859) (lf 7674737351848366751806) (lf 139277)) (node (lf 35737416572945) (lf 123156845821996) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704933443) (lf 15436071014) (lf 5704933443) (lf 5704933443)) (node (lf 2105533) (lf 5682272796012252938260) (lf 2105533) (lf 2105533))) (node (node (lf 48929945329673) (lf 1106020) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823350956091) (lf 1117015860944044084) (lf 69823350956091) (lf 69823350956091)) (node (lf 122060489244874) (lf 1103490772168654896) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260711) (lf 693636811892932630) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 116558433779736) (lf 2886000675) (lf 2886000675)) (node (lf 954873085387358340) (lf 9150449853951027707962) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029808136231) (lf 855768595756695560) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260753) (lf 7453232293481722200100) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79790579942186610048679940) (lf 900803497418096664) (lf 8191264189316566958122) (lf 79790579942186610048679940)) (node (lf 11068532857727317475340) (lf 15435874344) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 936861435992506508) (lf 112158642569292) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 5682272791614206427148) (lf 679987) (lf 679987))) (node (node (lf 5570207763) (lf 1105974) (lf 1044942872669519940) (lf 5570207763)) (node (lf 3557187603) (lf 6711328820) (lf 3557187603) (lf 3557187603)) (node (lf 46734814781461) (lf 1103463281961631756) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195139) (lf 6493992585651732906004) (lf 3195139) (lf 3195139))) (node (node (lf 120409073901723) (lf 136348771008632) (lf 120409073901723) (lf 120409073901723)) (node (lf 105565935583390) (lf 12482723894) (lf 105565935583390) (lf 105565935583390)) (node (lf 69825498701915) (lf 1103509465208782916) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211569) (lf 7453340372176197894166) (lf 3211569) (lf 3211569))) (node (node (lf 29140078370853) (lf 837764092583575592) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 8486511182484352008250) (lf 15503794375) (lf 15503794375)) (node (lf 135805726941383) (lf 792724797103849480) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539291) (lf 101166076330020) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3539303) (lf 8560081975002093977638) (lf 548883)) (node (lf 88858040197222780681601030) (lf 119852807667752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 8265096213702441074752) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 107764488110088) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7527046280383705464964) (lf 126453166161960) (lf 8560199074089963962416) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 94564711317548) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 126458065109076) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 7305658327697637818380) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235091) (lf 13422878792) (lf 117108257235091) (lf 117108257235091)) (node (lf 136352328261784) (lf 1035933474257109044) (lf 136352328261784) (lf 136352328261784)) (node (lf 122059885166742) (lf 84670247796762) (lf 122059885166742) (lf 122059885166742)) (node (lf 3326221) (lf 855785094202769428) (lf 3326221) (lf 3326221))) (node (node (lf 778271) (lf 837753097467379736) (lf 778271) (lf 778271)) (node (lf 5033730115) (lf 116554944118838) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 891789696731021320) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211583) (lf 747682206444732442) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597603) (lf 3506553) (lf 7453367402570055188518) (lf 1597603)) (node (lf 26940786647049) (lf 1008916274136809512) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 105561572802624) (lf 1663051) (lf 1663051)) (node (lf 129757540335786) (lf 936857579513495560) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1302667) (lf 116557292929076) (lf 111063023157322) (lf 1302667)) (node (lf 12819243183) (lf 8265060173910305767468) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 1117015860944076896) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315284664) (lf 7453340366678639755276) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268893331) (lf 116557561708628) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 1008922871206674484) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900403601361141784) (lf 1103490771497566246) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326235) (lf 7674755343157132083220) (lf 3326235) (lf 3326235))) (node (node (lf 794655) (lf 864774699795087384) (lf 794655) (lf 794655)) (node (lf 55531042021381) (lf 15435874358) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731139018789) (lf 1071938082556772360) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 8191210137324945391642) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 909828291207708714) (lf 13221666949)) (node (lf 12550774955) (lf 116556688949288) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 8265096220299510841420) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538181550126) (lf 6272559594774731063308) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288473609) (lf 112159246352438) (lf 7674755366246876266558) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 94566456524844) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1745107) (lf 134701180551176) (lf 1745107) (lf 1745107)) (node (lf 140753864851644) (lf 7453160227091591118868) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10268885140) (lf 15435874311) (lf 10268885140) (lf 10268885140)) (node (lf 34638576148511) (lf 8456536116) (lf 34638576148511) (lf 34638576148511)) (node (lf 999919527894007962) (lf 1103509463866605616) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457321) (lf 7453232285785140805654) (lf 3457321) (lf 3457321))) (node (node (lf 11208532131) (lf 1008889886126374936) (lf 11208532131) (lf 11208532131)) (node (lf 43435608825923) (lf 918836585276473402) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407277777123) (lf 84668301131784) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424597) (lf 828755800930730020) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605869320014209030) (lf 981868290710913048) (lf 909828291610361904) (lf 79791760605869320014209030)) (node (lf 97318390292621) (lf 94561624293420) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 13691240524) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 6051225687487578062860) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 9329164342) (lf 1044943972181147718) (lf 12013707411)) (node (lf 12550824099) (lf 8456159284) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632900) (lf 1103478675124649996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3318163) (lf 7453223277486374420500) (lf 3318163) (lf 3318163))) (node (node (lf 981886983952621706) (lf 1008889885857480728) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1581121) (lf 954868679756480566) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 1103509465343000646) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 882787996242837526) (lf 3375413) (lf 3375413))) (node (node (lf 55528088969221) (lf 954857684640038952) (lf 55528088969221) (lf 55528088969221)) (node (lf 1646665) (lf 12483067962) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 891803990382395400) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 7453367401470543560740) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3260783) (lf 909828290939273254) (lf 1138821)) (node (lf 127005338427555) (lf 136347495350312) (lf 127005338427555) (lf 127005338427555)) (node (lf 57730333745161) (lf 954868682575216704) (lf 57730333745161) (lf 57730333745161)) (node (lf 16644907238) (lf 12348751880) (lf 16644907238) (lf 16644907238))) (node (node (lf 385041) (lf 1138728) (lf 909831590682116158) (lf 385041)) (node (lf 3288719403) (lf 94566456148012) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1117009264277127252) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 7453250294686092181516) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558434312338) (lf 112159246549068) (lf 116558434312338) (lf 116558434312338)) (node (lf 1531963) (lf 954873077803057204) (lf 1531963) (lf 1531963)) (node (lf 1108007568218308758) (lf 1103478676735262756) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260687) (lf 7231979442191768993812) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 10200989720) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 14630469686) (lf 14161584323) (lf 14161584323)) (node (lf 17181712592) (lf 693635708220506120) (lf 17181712592) (lf 17181712592)) (node (lf 3350935) (lf 765696604954247194) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 891803991590617126) (lf 1409359877)) (node (lf 10920940892388331929636) (lf 981896874993221672) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12175256455500754599946) (lf 1116998269160849472) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315693613) (lf 111056580591624) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433735) (lf 123151745187851) (lf 1071971072872398928) (lf 1433735)) (node (lf 16040452267) (lf 8043735273822407524396) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322191048) (lf 136354475212896) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007707) (lf 7453376395475658784780) (lf 1007707) (lf 1007707))) (node (node (lf 1677910037) (lf 119856096591962) (lf 1677910037) (lf 1677910037)) (node (lf 846779546229620890) (lf 116556688949300) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 50033349713947) (lf 1103509463195516966) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211553) (lf 936830092259754004) (lf 3211553) (lf 3211553))) (node (node (lf 794641) (lf 918817893578801176) (lf 794641) (lf 794641)) (node (lf 117111747289283) (lf 136347898544182) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678058756990325784612) (lf 101165136265224) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195211) (lf 891797394520850458) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 94567060045835) (lf 855777393594843178) (lf 73735)) (node (lf 1417261) (lf 119855223881768) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 981896875664425036) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007735) (lf 7231790286609372577804) (lf 1007735) (lf 1007735))) (node (node (lf 5436219409) (lf 116557561364534) (lf 8781695118660283990078) (lf 5436219409)) (node (lf 105564995961004) (lf 11543756844) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794259) (lf 134702925594632) (lf 1794259) (lf 1794259)) (node (lf 14093884496544902398014) (lf 6272586620770541846548) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 126452897923174) (lf 1269787) (lf 1269787)) (node (lf 69823216672799) (lf 1032244) (lf 69823216672799) (lf 69823216672799)) (node (lf 761947) (lf 134703463465030) (lf 761947) (lf 761947)) (node (lf 3244331) (lf 7453277321781414592534) (lf 3244331) (lf 3244331))) (node (node (lf 11476983971) (lf 1035911484024848408) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 954865382295502906) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 792723697592205320) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211609) (lf 7305703376888051138596) (lf 3211609) (lf 3211609)))) (node (node (node (lf 614411) (lf 10201653272) (lf 1071957878195994672) (lf 614411)) (node (lf 130303739125925) (lf 1008900880973856812) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449747535) (lf 119860995244116) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 828747003226963980) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 900825487650652224) (lf 999913472794493008) (lf 14161207443)) (node (lf 1387172460461703188) (lf 981886979388424244) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 134154714497220) (lf 1103472078591655956) (lf 134154714497220) (lf 134154714497220)) (node (lf 3383707) (lf 6494001592850987663380) (lf 3383707) (lf 3383707))) (node (node (lf 221197) (lf 7379472332187444281368) (lf 221197) (lf 221197)) (node (lf 106115691421873) (lf 12885426230) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025195679) (lf 134705744511064) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506485) (lf 936831191771381782) (lf 3506485) (lf 3506485))) (node (node (lf 94569074278532) (lf 1116987273641295912) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 12483280954) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1044926379994693640) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490145) (lf 7674755351953225105444) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 828755801064947750) (lf 155653)) (node (lf 30239321546787) (lf 116553870114856) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933166964745) (lf 8043699256020504772672) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273498665) (lf 855780690384781320) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1155085) (lf 9328558120) (lf 882802289893998640) (lf 1155085)) (node (lf 103915728511117) (lf 94566456131628) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 123159530176596) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 828752500785184780) (lf 991349) (lf 991349))) (node (node (lf 1677893651) (lf 12886007872) (lf 1677893651) (lf 1677893651)) (node (lf 11437512784544503578662) (lf 102263037575220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005335) (lf 134702523662358) (lf 14967005335) (lf 14967005335)) (node (lf 3293449) (lf 7674593213570546450452) (lf 3293449) (lf 3293449))) (node (node (lf 761877) (lf 864774695634239512) (lf 761877) (lf 761877)) (node (lf 141300197695665) (lf 109959619084342) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926708908190) (lf 675616911396012040) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473719) (lf 6493992588950267789338) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335431) (lf 3359091) (lf 1071957877524906022) (lf 1335431)) (node (lf 1035923583015338118) (lf 900825483422728232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 981890280339488832) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040878283) (lf 891820483057057800) (lf 16040878283) (lf 16040878283))) (node (node (lf 647215) (lf 94567328563244) (lf 936856486981271620) (lf 647215)) (node (lf 4228243499) (lf 837764097147093036) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 119855223963738) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 792710506137124876) (lf 2039929) (lf 2039929))) (node (node (lf 30238650343447) (lf 981901276328181844) (lf 30238650343447) (lf 30238650343447)) (node (lf 105016045559979) (lf 981896874993221684) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426865689) (lf 1103496268921569316) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 7453367392674450538516) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 8043618169236979400728) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 15033172022) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 101165002031112) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 891813891624452122) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 8781559997477323096102) (lf 2483200005)) (node (lf 10994466657705893576714) (lf 1117004865827602472) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698537163) (lf 1008916276150272072) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 1044949469739221000) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 1105972) (lf 7453367415764194721854) (lf 7600842271574581133446)) (node (lf 1450033) (lf 954857687458938924) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 16643981412) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1711434936395595868) (lf 8781559983183671934988) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 48929945346057) (lf 1117015861950873696) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565801365676) (lf 123152013983796) (lf 105565801365676) (lf 105565801365676)) (node (lf 122610245066907) (lf 1103509463463952426) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 7010456384819777716246) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 8043735262827291246616) (lf 1335331) (lf 1335331)) (node (lf 954875284611965122) (lf 8265006138411358617658) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 61029942616103) (lf 1044917583901540360) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 6494001601647080685604) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 83572212269080) (lf 7674737340853250474026) (lf 1368199)) (node (lf 59926403964941) (lf 819240) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323533) (lf 9150593979034708475980) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007667) (lf 8191020978444014092300) (lf 1007667) (lf 1007667))) (node (node (lf 1204243) (lf 9060515894) (lf 936856480538820676) (lf 1204243)) (node (lf 3691421747) (lf 116553870131252) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 16442392584) (lf 1744981) (lf 1744981)) (node (lf 141303889002688) (lf 8781343814799604269076) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 50031738740763) (lf 1106046) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405471) (lf 1008908577555300406) (lf 106115691405471) (lf 106115691405471)) (node (lf 761941) (lf 1103509464806129726) (lf 761941) (lf 761941)) (node (lf 3457325) (lf 936849887629803542) (lf 3457325) (lf 3457325))) (node (node (lf 8338730055520019054755) (lf 136349643374616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 119859250413626) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 90165859352584) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391835) (lf 891813892295540772) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3424615) (lf 7305703377987562766374) (lf 286731)) (node (lf 56628540153895) (lf 136347495333928) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 9150503900445091135552) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 96762929217544) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552835717) (lf 116557292929064) (lf 8191246178216592326704) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 954857684640120876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966989007) (lf 14227898452) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 8560027917512914272268) (lf 2040053) (lf 2040053))) (node (node (lf 5704458261) (lf 105562445430848) (lf 5704458261) (lf 5704458261)) (node (lf 136902151184537) (lf 981890277923356724) (lf 136902151184537) (lf 136902151184537)) (node (lf 16577716375) (lf 1103492969715548186) (lf 16577716375) (lf 16577716375)) (node (lf 3244301) (lf 765693306419363860) (lf 3244301) (lf 3244301))) (node (node (lf 253979) (lf 83569595023384) (lf 253979) (lf 253979)) (node (lf 1153027620096901296) (lf 112158642372662) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510338129) (lf 765688905285599240) (lf 6510338129) (lf 6510338129)) (node (lf 3440955) (lf 828753601236353050) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3408249) (lf 8560145025396877279270) (lf 1597579)) (node (lf 26940786663433) (lf 105559827677224) (lf 26940786663433) (lf 26940786663433)) (node (lf 127556839325892) (lf 1035933474257403968) (lf 127556839325892) (lf 127556839325892)) (node (lf 130857723248842) (lf 1044942872669356040) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1302673) (lf 3624304651) (lf 999907981276201030) (lf 1302673)) (node (lf 7449600047) (lf 7822320301741961707564) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 1117012562812010586) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988130267224) (lf 936849886958714892) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10256632912558071889926) (lf 1035944471588290644) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911276715) (lf 1117004865827602484) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426767385) (lf 1103478676869480486) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195163) (lf 7674737328758622568468) (lf 3195163) (lf 3195163))) (node (node (lf 999903581552459926) (lf 7822284261949826400280) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042054213) (lf 819254) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520101) (lf 909808493555515400) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211591) (lf 1044936278955327514) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 7305703380186586021930) (lf 11074117765)) (node (lf 102816082665643) (lf 1035944469373550632) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 126457259802696) (lf 44535388921869) (lf 44535388921869)) (node (lf 1648378493358686254) (lf 5682263784414951669772) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3288473613) (lf 9329164340) (lf 891817185730150462) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 1008900882987483180) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5704933395) (lf 16644030584) (lf 5704933395) (lf 5704933395)) (node (lf 2007277) (lf 6051207677487115059220) (lf 2007277) (lf 2007277))) (node (node (lf 5972893705) (lf 819211) (lf 5972893705) (lf 5972893705)) (node (lf 35738356211759) (lf 123153758814260) (lf 35738356211759) (lf 35738356211759)) (node (lf 122060489244826) (lf 1103492971191943216) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309863) (lf 7453223278585886048278) (lf 3309863) (lf 3309863))) (node (node (lf 3422871587) (lf 954846692342661144) (lf 3422871587) (lf 3422871587)) (node (lf 954875284410613892) (lf 864793391492759610) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118798918) (lf 882790193923571720) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 7674593222366639472676) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 918817895927611416) (lf 8560199070791429079082) (lf 79791760533807327459983364)) (node (lf 11068532859376786243596) (lf 126452293746728) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062963875027697804) (lf 126457528238156) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 111830139851395718072385586) (lf 6051207673089068548108) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 1138742) (lf 909835982286176326) (lf 1812127763)) (node (lf 3959873587) (lf 126450682740788) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076869) (lf 1103466580496564236) (lf 51133264076869) (lf 51133264076869)) (node (lf 3252619) (lf 828752501322055700) (lf 3252619) (lf 3252619))) (node (node (lf 120409073868947) (lf 774702701744554008) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 1116994970222805046) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825498701903) (lf 1103512763743715396) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244337) (lf 855766398478565398) (lf 3244337) (lf 3244337))) (node (node (lf 55528357437477) (lf 864785690750451752) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503777987) (lf 123157785346106) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941351) (lf 101166210138120) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162463) (lf 1044936279626416164) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548899) (lf 3342697) (lf 855785095410728998) (lf 548899)) (node (lf 88859811084653856798556166) (lf 123151745204264) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333810761) (lf 954868680830386240) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282196222757367775272) (lf 108863999754248) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 918828891648401546) (lf 327687) (lf 936845485422542896) (lf 918828891648401546)) (node (lf 8707709974640019669132) (lf 1035922479140749356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 1035944470984310868) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 7453232280287582666764) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108257235077) (lf 1117002667811340360) (lf 117108257235077) (lf 117108257235077)) (node (lf 16644513944) (lf 12885426228) (lf 16644513944) (lf 16644513944)) (node (lf 135254830104726) (lf 1103509462390210586) (lf 135254830104726) (lf 135254830104726)) (node (lf 3162383) (lf 891813891221798932) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 864774695634255896) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 14227767350) (lf 5033746499) (lf 5033746499)) (node (lf 140752589668560) (lf 909804095508938760) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244351) (lf 6494019610548032061466) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 882796792335859750) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 13422362664) (lf 57727649128485) (lf 57727649128485)) (node (lf 50032947060803) (lf 126456722931776) (lf 50032947060803) (lf 50032947060803)) (node (lf 130857051963562) (lf 108857557303304) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433739) (lf 116557561364532) (lf 114361558040656) (lf 1433739)) (node (lf 16040468655) (lf 918828888695078956) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 123153758847072) (lf 114912724066449) (lf 114912724066449)) (node (lf 1121531563521933496) (lf 855760900920426508) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671562903) (lf 1008926172627337306) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844221098) (lf 116554944118836) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12691900407449987383320) (lf 1103492970520854566) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3440925) (lf 909808494495481876) (lf 3440925) (lf 3440925))) (node (node (lf 532505) (lf 8265042148516679974936) (lf 532505) (lf 532505)) (node (lf 97926090784102505085681668) (lf 126452293746742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162274341) (lf 693636807732150280) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342663) (lf 7305793443383040573466) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 936849888971980842) (lf 13221798021)) (node (lf 12550791339) (lf 1008926169741606952) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114897932) (lf 954875277900152908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911055) (lf 6493920523659648335884) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957257) (lf 112159514787894) (lf 909831584239665214) (lf 5435957257)) (node (lf 106114751783085) (lf 126455380754476) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 134701314785288) (lf 14698586323) (lf 14698586323)) (node (lf 69826438225983) (lf 675621313871790100) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101165338640532) (lf 15436144742) (lf 101165338640532) (lf 101165338640532)) (node (lf 69823216705591) (lf 15435874356) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321755) (lf 1103512762401538096) (lf 6510321755) (lf 6510321755)) (node (lf 3522857) (lf 747680007421476886) (lf 3522857) (lf 3522857))) (node (node (lf 11476967587) (lf 123155503644696) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 112162668904506) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608643271) (lf 1044919782924828680) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490133) (lf 7453250307880231714852) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106507) (lf 1008889888475185176) (lf 936849889374634032) (lf 106507)) (node (lf 130304007577771) (lf 864785690750517292) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465227) (lf 1117004866230616140) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 6125012663782550487052) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 12482723851) (lf 936859779073704010) (lf 14161191059)) (node (lf 12550824083) (lf 864793387331960884) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632852) (lf 1103490769752735756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3350935) (lf 7674584206371291693076) (lf 3350935) (lf 3350935))) (node (node (lf 981886983751221386) (lf 83569594925080) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4362592305) (lf 981890277923356726) (lf 4362592305) (lf 4362592305)) (node (lf 12913288357932668928030) (lf 1103509465611436106) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3391797) (lf 7674737329858134196246) (lf 3391797) (lf 3391797))) (node (node (lf 55528894341157) (lf 1008900880973791272) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 102263037919290) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394278) (lf 909818389160312840) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342687) (lf 7453376408669798318116) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 936849888703545382) (lf 1204357)) (node (lf 95668720124038) (lf 8456159272) (lf 95668720124038) (lf 95668720124038)) (node (lf 99135754527527676485877768) (lf 8265123235300205346880) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638249672) (lf 127555697704968) (lf 15638249672) (lf 15638249672))) (node (node (lf 647185) (lf 136348502523944) (lf 936853188446388286) (lf 647185)) (node (lf 3288719399) (lf 7822257251347178405932) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 1008926170010091610) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798647) (lf 765688908372852748) (lf 7986798647) (lf 7986798647))) (node (node (lf 954846693886673028) (lf 112159514984524) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576050203) (lf 1008916274136809524) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 134702523777060) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293455) (lf 7453340371076686266388) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 83571339870232) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1117012562409111606) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 738671705165299720) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 7305703371390492999706) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 7674755353052736733222) (lf 2483101701)) (node (lf 10920940888539839889416) (lf 1008918473160097832) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 120410416455883) (lf 112163608428616) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315497005) (lf 999910174259494920) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695879) (lf 123154631229492) (lf 127555697705048) (lf 1695879)) (node (lf 12819226791) (lf 8265096202707324796972) (lf 12819226791) (lf 12819226791)) (node (lf 8265082710607389065360) (lf 15033417824) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007675) (lf 7674737324360576057356) (lf 1007675) (lf 1007675))) (node (node (lf 13745439023113) (lf 123154631262304) (lf 13745439023113) (lf 13745439023113)) (node (lf 855786745484361882) (lf 1008926169741606964) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608357357961290) (lf 1103478677137915946) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244321) (lf 8191291198819703324692) (lf 3244321) (lf 3244321))) (node (node (lf 794689) (lf 8486421091800106762264) (lf 794689) (lf 794689)) (node (lf 117111747322053) (lf 7379562422871689527354) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076771388835266596) (lf 882787994900283400) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244363) (lf 7674755346455666966554) (lf 3244363) (lf 3244363)))) (node (node (node (lf 188423) (lf 105562176487435) (lf 8781505956480817807402) (lf 188423)) (node (lf 26941055131685) (lf 123152013983784) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 119860458373196) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 7305577262904345001996) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 119852807667719) (lf 7674737355146901635140) (lf 11879456909)) (node (lf 97318457409680) (lf 1116987274044571692) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 134703328296968) (lf 1728707) (lf 1728707)) (node (lf 14093884496544365527102) (lf 7010456383720266088468) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3959676955) (lf 16643981319) (lf 3959676955) (lf 3959676955)) (node (lf 96111964126363120197550110) (lf 136347898544180) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321749) (lf 16443179096) (lf 6510321749) (lf 6510321749)) (node (lf 3260715) (lf 792716003695263766) (lf 3260715) (lf 3260715))) (node (node (lf 12013854883) (lf 10201366552) (lf 12013854883) (lf 12013854883)) (node (lf 12027736542807803314182) (lf 116560715481146) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777063) (lf 101166075904008) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227993) (lf 7453277329477995986980) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1155211) (lf 10201686040) (lf 7305766433879904206896) (lf 1155211)) (node (lf 103915460059277) (lf 94564711301164) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 9150566961834990714964) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7010456379322219577356) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 954868679756480519) (lf 1044949469739286608) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 1008908577555300404) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 134154714497172) (lf 1103473178103300116) (lf 134154714497172) (lf 134154714497172)) (node (lf 3178761) (lf 828753600833699860) (lf 3178761) (lf 3178761))) (node (node (lf 761883) (lf 7822194189957278826520) (lf 761883) (lf 761883)) (node (lf 106115691389105) (lf 1116998268757737526) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321423) (lf 134706147213400) (lf 15101321423) (lf 15101321423)) (node (lf 3522869) (lf 999881586957287446) (lf 3522869) (lf 3522869))) (node (node (lf 11074289796) (lf 94566456066088) (lf 11074289796) (lf 11074289796)) (node (lf 48933703852103) (lf 1116994970625966138) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 882798990016725000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 909817290588504100) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 7453250308979743342630) (lf 286725)) (node (lf 56627600613411) (lf 119852807651368) (lf 56627600613411) (lf 56627600613411)) (node (lf 57729259986953) (lf 8265060184905422045248) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 891809487940616200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5167751181) (lf 3624206347) (lf 7453376415266868084784) (lf 5167751181)) (node (lf 130304007577741) (lf 837764092583657516) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 9150593983432754987092) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 7305649320498383061004) (lf 958565) (lf 958565))) (node (node (lf 3556941843) (lf 12885426187) (lf 3556941843) (lf 3556941843)) (node (lf 11437512784544503578646) (lf 900825483422728244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14161600663) (lf 1103509462121775126) (lf 14161600663) (lf 14161600663)) (node (lf 3326217) (lf 747678907909849108) (lf 3326217) (lf 3326217))) (node (node (lf 761869) (lf 918817891967991832) (lf 761869) (lf 761869)) (node (lf 9445602264933595545776) (lf 981896874993221686) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 693631310173929480) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 828752501724708890) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3391859) (lf 7305766428382346068006) (lf 1597575)) (node (lf 26940786663461) (lf 918839882200645672) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044949476249747652) (lf 123158187999296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040878251) (lf 909834881834975240) (lf 16040878251) (lf 16040878251))) (node (node (lf 81605370723245044590002182) (lf 11543830572) (lf 107764488273988) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 864785693166534700) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 126458467762266) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13872496543863466164312) (lf 855785093665898508) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 30238650327059) (lf 1008922873824018516) (lf 30238650327059) (lf 30238650327059)) (node (lf 105016045559963) (lf 1008918473160097844) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769417) (lf 134701180977188) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 7674728321559367811092) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 102264782405656) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021443) (lf 1117015860944044086) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859779) (lf 855765297221763080) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 909828290133966874) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 936839987864404006) (lf 4630683653)) (node (lf 10994520702001000833034) (lf 112158642372648) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8043708269824413548682) (lf 1035937872303915080) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438291535) (lf 1071971067906097160) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187857) (lf 425995) (lf 882809986475393086) (lf 1187857)) (node (lf 35737416622121) (lf 119858310889516) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 1032292) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 999876089399148556) (lf 2105589) (lf 2105589))) (node (node (lf 1677893641) (lf 126452897726564) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 1035951066443415604) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 134702523875376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 7305604289999667413014) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 954846690597830680) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 864793389747929146) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 738675003700232200) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211601) (lf 828753601907441700) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1630343) (lf 83572212285464) (lf 7674755355251759988778) (lf 1630343)) (node (lf 26941055082509) (lf 136347495727144) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1008918475173527628) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 8559955859918876213260) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 9328951350) (lf 8560226106682844512324) (lf 1543675923)) (node (lf 3959857203) (lf 119852807667764) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 134705744510984) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162371) (lf 6125057704176870785044) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 1138814) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299262110) (lf 102261292744758) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 761933) (lf 1103490773510832196) (lf 761933) (lf 761933)) (node (lf 3506477) (lf 101165136805910) (lf 3506477) (lf 3506477))) (node (node (lf 1351717) (lf 94561490010152) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 981886981804605498) (lf 13893181639) (lf 13893181639)) (node (lf 131407143526567) (lf 1044925280483049480) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 909828290805055524) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3457383) (lf 7453277330577507614758) (lf 548875)) (node (lf 30239724199971) (lf 8456142888) (lf 30239724199971) (lf 30239724199971)) (node (lf 57730333745221) (lf 918839885556187200) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738601) (lf 1044931877552914440) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 774698310208405636) (lf 123154362794024) (lf 7674755358550294872112) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 981879282806997036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 1117009263874310228) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 6272640659568023879692) (lf 2007253) (lf 2007253))) (node (node (lf 46732801155093) (lf 1008916274136809483) (lf 46732801155093) (lf 46732801155093)) (node (lf 12886417560) (lf 1008911876090232884) (lf 12886417560) (lf 12886417560)) (node (lf 16577519767) (lf 909811795379175450) (lf 16577519767) (lf 16577519767)) (node (lf 3260685) (lf 7453277320681902964756) (lf 3260685) (lf 3260685))) (node (node (lf 253975) (lf 10200973336) (lf 253975) (lf 253975)) (node (lf 1597507) (lf 981901273039798326) (lf 1597507) (lf 1597507)) (node (lf 6510288977) (lf 101164465094664) (lf 6510288977) (lf 6510288977)) (node (lf 3506491) (lf 7305658335394219212826) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3424633) (lf 8781505954281794551846) (lf 1335443)) (node (lf 57727649128487) (lf 1035933474257109032) (lf 57727649128487) (lf 57727649128487)) (node (lf 127557309112518) (lf 12885721152) (lf 127557309112518) (lf 127557309112518)) (node (lf 130857723248810) (lf 1071964470836232200) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1433745) (lf 9328574516) (lf 1044943977549987910) (lf 1433745)) (node (lf 11879702699) (lf 109962706092076) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 1035951066443448416) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956185273) (lf 101164465717260) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10256632915856673923078) (lf 14228185172) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015911276699) (lf 112158642372660) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691792317210304249880) (lf 134702523793446) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244315) (lf 891794095985967124) (lf 3244315) (lf 3244315))) (node (node (lf 253977) (lf 105563317338136) (lf 253977) (lf 253977)) (node (lf 55530236715013) (lf 136347495727158) (lf 55530236715013) (lf 55530236715013)) (node (lf 59930430971973) (lf 936830091722391560) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227975) (lf 7453340374375221149722) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 7453277332776530870314) (lf 13221601413)) (node (lf 102815948431523) (lf 14227767336) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 136352864600136) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648386740299874350) (lf 6051198665889813790732) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 5435957261) (lf 105562444922934) (lf 8560181067388035842110) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 11543543852) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586627) (lf 134699569741832) (lf 6107586627) (lf 6107586627)) (node (lf 2007229) (lf 6124994653782087483412) (lf 2007229) (lf 2007229))) (node (node (lf 101715094462613) (lf 1138788) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956087) (lf 819252) (lf 69823350956087) (lf 69823350956087)) (node (lf 122060489179290) (lf 1103496269726875696) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326247) (lf 738672808166719510) (lf 3326247) (lf 3326247))) (node (node (lf 6644097059) (lf 981868288362102808) (lf 6644097059) (lf 6644097059)) (node (lf 954875284611965060) (lf 109963645616186) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 108203214782563847118798886) (lf 891797393312530440) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 747687704002871332) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605864921497911300) (lf 954846692946640920) (lf 855785096081817648) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 16643981352) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 1035940072937799756) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 7453160222693544607756) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 136348502523958) (lf 936857580050448454) (lf 10134659219)) (node (lf 3691405347) (lf 442420) (lf 3691405347) (lf 3691405347)) (node (lf 51133264076821) (lf 1103472078054785036) (lf 51133264076821) (lf 51133264076821)) (node (lf 3260675) (lf 7010501419716539875348) (lf 3260675) (lf 3260675))) (node (node (lf 837756402512576650) (lf 83566373699608) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105565935485086) (lf 102263037575222) (lf 105565935485086) (lf 105565935485086)) (node (lf 69825498701855) (lf 1103496271203270726) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260721) (lf 7305793441184017317910) (lf 3260721) (lf 3260721))) (node (node (lf 29139809902597) (lf 900814488306286632) (lf 29139809902597) (lf 29139809902597)) (node (lf 15503843527) (lf 9150593969139103825978) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 855775192826560520) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244383) (lf 7453340379872779288612) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 882806693175001126) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 6711328808) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 116561118134336) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915977) (lf 111063023042568) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828891447050372) (lf 1105960) (lf 999895880608448560) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 11543167020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 136353669906516) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 747674509863337996) (lf 8121147447) (lf 8121147447))) (node (node (lf 83572884127876) (lf 954875280517398604) (lf 83572884127876) (lf 83572884127876)) (node (lf 136352328261784) (lf 1116998268757737524) (lf 136352328261784) (lf 136352328261784)) (node (lf 135254024700054) (lf 1103473179177041956) (lf 135254024700054) (lf 135254024700054)) (node (lf 3211535) (lf 909828289731313684) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 918817891968008216) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 1117009263874179126) (lf 13356277955) (lf 13356277955)) (node (lf 15101313232) (lf 76971719622664) (lf 15101313232) (lf 15101313232)) (node (lf 3277119) (lf 828755800259641370) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1089541) (lf 3187075) (lf 7453376409769309945894) (lf 1089541)) (node (lf 57727112224777) (lf 1117002666804314152) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175202411205714526218) (lf 136352327729216) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1941613) (lf 1044943972181000200) (lf 1941613) (lf 1941613))) (node (node (lf 1695883) (lf 119856096297012) (lf 999913478834339920) (lf 1695883)) (node (lf 11745452199) (lf 112161729380396) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 126458870415456) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410180968632) (lf 7305793435686459179020) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 711652314142883974) (lf 14630838362) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 855787295844221082) (lf 14227767348) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1794139) (lf 1103496269055787046) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 8191264177221939052564) (lf 3490077) (lf 3490077))) (node (node (lf 794649) (lf 109961363914776) (lf 794649) (lf 794649)) (node (lf 97926681079912863791333380) (lf 16643981366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 738672804676943880) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490121) (lf 7453376403172240179226) (lf 3490121) (lf 3490121)))) (node (node (node (lf 882795696851353733) (lf 83571943604235) (lf 101166478983210) (lf 882795696851353733)) (node (lf 12550758563) (lf 119853479051304) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082885) (lf 116561923440716) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 828743704692031500) (lf 16040911023) (lf 16040911023))) (node (node (lf 401425) (lf 116557292929078) (lf 8191264200311683235902) (lf 401425)) (node (lf 106114751766673) (lf 1035922480751755308) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 134701985955848) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529118) (lf 6051225691885624573972) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12349284502) (lf 15435874315) (lf 12349284502) (lf 12349284502)) (node (lf 69823216705567) (lf 126452293746740) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241869909) (lf 134702926594110) (lf 6241869909) (lf 6241869909)) (node (lf 3162411) (lf 7453250300183650320406) (lf 3162411) (lf 3162411))) (node (node (lf 12013838499) (lf 9150593950447406153752) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 8043735281518988918842) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608643239) (lf 747687700647411720) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539285) (lf 828759099465662500) (lf 3539285) (lf 3539285)))) (node (node (node (lf 221195) (lf 83571944226840) (lf 101166881636400) (lf 221195)) (node (lf 103915460059301) (lf 918828887084269612) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465223) (lf 8265123246295321624660) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 6272586616372495335436) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 12483387450) (lf 999910174259609674) (lf 10403111059)) (node (lf 102266595197074) (lf 918836583665713204) (lf 102266595197074) (lf 102266595197074)) (node (lf 102762974726246480931749908) (lf 1103492968776024076) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3449251) (lf 738671708655091732) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539877081226) (lf 10200875032) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 1008911876090232886) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913288357382577569822) (lf 1103503968455868496) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3424565) (lf 891795195497594902) (lf 3424565) (lf 3424565))) (node (node (lf 94569074278532) (lf 94564711235624) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964805) (lf 126456320278586) (lf 48933166964805) (lf 48933166964805)) (node (lf 8781695141208057757862) (lf 936839987327189000) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408225) (lf 7674737337554715590692) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 101166210547750) (lf 1335429)) (node (lf 1035923583015338118) (lf 102261292744744) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614661) (lf 981890278594658368) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355080093896) (lf 130854232637448) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385035) (lf 9060728872) (lf 104465953390654) (lf 385035)) (node (lf 4228259887) (lf 8043618180232095678508) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 123159932829786) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 828759097855049740) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558232961156) (lf 1035940073541779532) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909034) (lf 13422362676) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526963769429) (lf 1103489671851704356) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326223) (lf 855765298966937620) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 7084387477402337886232) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 119855223881782) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 747678904554258440) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 7453277323980437848090) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 909818390100131878) (lf 4630585349)) (node (lf 10920940892388331913224) (lf 112156897542184) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 120410282221763) (lf 116561655005256) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941709) (lf 1044946171204288520) (lf 1941709) (lf 1941709))) (node (node (lf 1433759) (lf 9328951348) (lf 1044957171689521246) (lf 1433759)) (node (lf 16040452263) (lf 954857685714108460) (lf 16040452263) (lf 16040452263)) (node (lf 941365585509941392) (lf 1117015861346893920) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007725) (lf 891789697939456012) (lf 1007725) (lf 1007725))) (node (node (lf 48929945346069) (lf 15033491552) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559227) (lf 14630469684) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825608357357961242) (lf 1103489672254357546) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277089) (lf 8560226080294565445652) (lf 3277089) (lf 3277089))) (node (node (lf 4362280977) (lf 112160387203096) (lf 4362280977) (lf 4362280977)) (node (lf 112713432342661) (lf 7527136375461634375738) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076773038304034852) (lf 909809593067159560) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3293515) (lf 909811793030365210) (lf 3293515) (lf 3293515)))) (node (node (node (lf 319495) (lf 123154362793995) (lf 7305793452179133595690) (lf 319495)) (node (lf 26941055131661) (lf 1035951066443415592) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 9150566957436944203852) (lf 130305886871693) (lf 130305886871693)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 119856096297014) (lf 891820484265033796) (lf 14026940557)) (node (lf 105564995960976) (lf 102258474139700) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728659) (lf 134703462531080) (lf 1728659) (lf 1728659)) (node (lf 17249018081) (lf 7305604288900155785236) (lf 17249018081) (lf 17249018081))) (node (node (lf 3959644179) (lf 16644104312) (lf 3959644179) (lf 3959644179)) (node (lf 96114251527134608856825886) (lf 864793387331960886) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510321741) (lf 134705745166440) (lf 6510321741) (lf 6510321741)) (node (lf 3309867) (lf 855785094336987158) (lf 3309867) (lf 3309867))) (node (node (lf 15235080355) (lf 1116976278525476888) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347334) (lf 9150539925943575281722) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805324288199) (lf 891802890870751240) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277145) (lf 7674638258362913259556) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1269899) (lf 1116976279532273688) (lf 7453340386469849055280) (lf 1269899)) (node (lf 103915728511141) (lf 1035922479140732972) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 981901275455766612) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7305604284502109274124) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 954868679756480523) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461588500) (lf 102261292744756) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1098995421161226388) (lf 1103478675661520916) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211529) (lf 7010510426915794632724) (lf 3211529) (lf 3211529))) (node (node (lf 1812111373) (lf 774702705502683160) (lf 1812111373) (lf 1812111373)) (node (lf 141300197744825) (lf 105561572507702) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321375) (lf 1103509466953613406) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 1044917583902081046) (lf 3359031) (lf 3359031))) (node (node (lf 94569074278532) (lf 3624304680) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874311) (lf 8043681241621995257920) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 909820588183601160) (lf 1908841) (lf 1908841)) (node (lf 3391845) (lf 936838888352776228) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 828759099599880230) (lf 548869)) (node (lf 30239724216359) (lf 123151745187880) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852101) (lf 918839883811356736) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500754985) (lf 909823886718533640) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000834017446539126980612) (lf 109960223064104) (lf 7674737344151785357360) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 864785690750533676) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 1008922873220038740) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 7453223273088327909388) (lf 958549) (lf 958549))) (node (node (lf 5704425491) (lf 12886040640) (lf 5704425491) (lf 5704425491)) (node (lf 11437512780695877238806) (lf 918839882200645684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577716423) (lf 1103490770692259866) (lf 16577716423) (lf 16577716423)) (node (lf 3178765) (lf 7010528441314304147476) (lf 3178765) (lf 3178765))) (node (node (lf 1279072873453092876) (lf 954846689523826712) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1153027620231151800) (lf 112156897542198) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332690018385) (lf 738667307118723080) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 7453223280784909303834) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3252619) (lf 7453340380972290916390) (lf 1204363)) (node (lf 22542605918217) (lf 954868679756480552) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362699792580) (lf 9150593972437638709312) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040681643) (lf 936856480001851400) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187979) (lf 11543085067) (lf 936857586492899398) (lf 1187979)) (node (lf 4228243495) (lf 105564659515436) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 136354072559706) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264583272) (lf 882806691430170636) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 84022336846697872777953286) (lf 1008922874092453972) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916399648923) (lf 112156897542196) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287234073) (lf 1103509463061299236) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293463) (lf 882786896731209748) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 837753102030815256) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 123153758814262) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859747) (lf 882786895388639240) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 936849887898239002) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 999890383050309670) (lf 4630814725)) (node (lf 10994520700901422022666) (lf 1008922871206674472) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1679437) (lf 13422592072) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 127550328864776) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1140957193) (lf 136348502523956) (lf 7453376422963449479230) (lf 1140957193)) (node (lf 35737416605737) (lf 1008900881242652716) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 136354877866086) (lf 6107603027) (lf 6107603027)) (node (lf 2105581) (lf 1071933684510818316) (lf 2105581) (lf 2105581))) (node (node (lf 5972893717) (lf 819207) (lf 5972893717) (lf 5972893717)) (node (lf 35738356244535) (lf 15033172020) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 1103489672657010736) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 7453178242589612261398) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 8486457120597125791768) (lf 2885984291) (lf 2885984291)) (node (lf 918844288368394372) (lf 105565599039546) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029808365607) (lf 101165404733448) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244369) (lf 7305658340891777351716) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40134926082057) (lf 864774700667502616) (lf 909820589123387434) (lf 40134926082057)) (node (lf 11068262641749675245580) (lf 8456536104) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1062963875027697860) (lf 13691027532) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811059) (lf 8781316788803793485836) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 126452897726518) (lf 999906875724726340) (lf 1812111379)) (node (lf 3557187619) (lf 123151745204276) (lf 3557187619) (lf 3557187619)) (node (lf 51132995625029) (lf 134706147213320) (lf 51132995625029) (lf 51132995625029)) (node (lf 3187075) (lf 6272631656766815633428) (lf 3187075) (lf 3187075))) (node (node (lf 120407194820755) (lf 136348502573176) (lf 120407194820755) (lf 120407194820755)) (node (lf 105565935583406) (lf 1035930175722176566) (lf 105565935583406) (lf 105565935583406)) (node (lf 1826911) (lf 134703328460868) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 7305766419586253045782) (lf 3178801) (lf 3178801))) (node (node (lf 29139809902627) (lf 94561624227880) (lf 29139809902627) (lf 29139809902627)) (node (lf 127007486189767) (lf 1008908577824047162) (lf 127007486189767) (lf 127007486189767)) (node (lf 127008828350631) (lf 765703198936973320) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490139) (lf 936849888569327652) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3506535) (lf 792724799788285990) (lf 286739)) (node (lf 56628540203047) (lf 116553870131240) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 8043735284817523802176) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731139051561) (lf 104465953177608) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 918813498284261508) (lf 9328951336) (lf 909823887658270768) (lf 918813498284261508)) (node (lf 8707655931444491223180) (lf 1008900880973873196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 116556689080404) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 828753600296828940) (lf 2023543) (lf 2023543))) (node (node (lf 5704687637) (lf 1035937874518523976) (lf 5704687637) (lf 5704687637)) (node (lf 16644571321) (lf 105559827677236) (lf 16644571321) (lf 16644571321)) (node (lf 135254830104774) (lf 1103496268250480666) (lf 135254830104774) (lf 135254830104774)) (node (lf 3293453) (lf 792714904183635988) (lf 3293453) (lf 3293453))) (node (node (lf 516127) (lf 83571339853848) (lf 516127) (lf 516127)) (node (lf 4765294659) (lf 1008922871206674486) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517712) (lf 882782497342062600) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 7453232287984164061210) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3449251) (lf 7305793449980110340134) (lf 1597587)) (node (lf 57727112241161) (lf 12885426216) (lf 57727112241161) (lf 57727112241161)) (node (lf 127557309112516) (lf 1116998268758032448) (lf 127557309112516) (lf 127557309112516)) (node (lf 130857723052202) (lf 909835981346619400) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1695889) (lf 105562444922932) (lf 936859785516154954) (lf 1695889)) (node (lf 11879702695) (lf 7822338316140471222316) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573321) (lf 15033204832) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058410315284712) (lf 7305766414088694906892) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10256632915856606773254) (lf 1117009264881107028) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 981901273039798324) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987481624) (lf 1103489671985922086) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3293467) (lf 8191246162823429537812) (lf 3293467) (lf 3293467))) (node (node (lf 532511) (lf 9150449835259330035736) (lf 532511) (lf 532511)) (node (lf 55531042086981) (lf 8456536118) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930430971941) (lf 81369766199304) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260743) (lf 855768597501820954) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 3473791) (lf 792726998811541546) (lf 11074183301)) (node (lf 11611234467) (lf 1117009263874179112) (lf 11611234467) (lf 11611234467)) (node (lf 59928551710733) (lf 13422805064) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584176538181550126) (lf 6124985642184786214924) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 139273) (lf 109960491499574) (lf 8781541996272953114686) (lf 139273)) (node (lf 11215908654132681342992) (lf 1116987273641754668) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586579) (lf 134700106678280) (lf 6107586579) (lf 6107586579)) (node (lf 1941693) (lf 828744804740546580) (lf 1941693) (lf 1941693))) (node (node (lf 101165338640532) (lf 136348502524004) (lf 101165338640532) (lf 101165338640532)) (node (lf 69823350956063) (lf 136347495727156) (lf 69823350956063) (lf 69823350956063)) (node (lf 120410617757850) (lf 134701986283568) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408169) (lf 828753600967917590) (lf 3408169) (lf 3408169))) (node (node (lf 87650737709102135901454371) (lf 981868290106933272) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1630279) (lf 8265060181606887161914) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 909811792090447880) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391829) (lf 8560036937906308562980) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605869319544422404) (lf 954846693215076376) (lf 891813893100847152) (lf 79791760605869319544422404)) (node (lf 103915728511147) (lf 1032232) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963875027648652) (lf 136353133035596) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007267) (lf 675616915825278988) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 136348770959414) (lf 8560226107782356140102) (lf 10403094675)) (node (lf 3691405331) (lf 136347495350324) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 1103473177566429196) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 7305649324896429572116) (lf 3293443) (lf 3293443))) (node (node (lf 981871590588432522) (lf 864774695634141208) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015844126878) (lf 918839882200645686) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825364451407) (lf 134703462678598) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309873) (lf 7453367393773962166294) (lf 3309873) (lf 3309873))) (node (node (lf 55528894308389) (lf 918828887084204072) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 1008908579568877626) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 882796790993436680) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277151) (lf 855774095059959844) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 891813892429758502) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 442408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 9150539929242110165056) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 114361557975048) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 253969) (lf 327691) (lf 891817192172601406) (lf 253969)) (node (lf 1433647) (lf 1116987273641377836) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 14228111444) (lf 16040714439) (lf 16040714439)) (node (lf 8523800679) (lf 828755799320117260) (lf 8523800679) (lf 8523800679))) (node (node (lf 954846693886673028) (lf 981896878281670732) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136352328261784) (lf 105561572507700) (lf 136352328261784) (lf 136352328261784)) (node (lf 135254830006422) (lf 1103475378200330276) (lf 135254830006422) (lf 135254830006422)) (node (lf 3244303) (lf 936849887495585812) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 83569595039768) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 116556688949302) (lf 13624713411) (lf 13624713411)) (node (lf 17181712606) (lf 675621309442588680) (lf 17181712606) (lf 17181712606)) (node (lf 3309887) (lf 7453250302382673575962) (lf 3309887) (lf 3309887)))) (node (node (node (lf 872488965) (lf 3219847) (lf 7674737338654227218470) (lf 872488965)) (node (lf 57727649128457) (lf 954875276826345512) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175256455500821782538) (lf 12885934144) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7315693645) (lf 936859778536783880) (lf 7315693645) (lf 7315693645))) (node (node (lf 1302663) (lf 123151745187847) (lf 1044949475108126800) (lf 1302663)) (node (lf 12819226795) (lf 918828890439909420) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 1035951068054077536) (lf 123709085524113) (lf 123709085524113)) (node (lf 1040507) (lf 7453367388276404027404) (lf 1040507) (lf 1040507))) (node (node (lf 1253401) (lf 14630871130) (lf 1253401) (lf 1253401)) (node (lf 855787295844155546) (lf 1117009263874179124) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909840411) (lf 134701315194918) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 8781559987581718446100) (lf 3178785) (lf 3178785))) (node (node (lf 532497) (lf 7822338305145354944536) (lf 532497) (lf 532497)) (node (lf 117111478853827) (lf 1032246) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076773038304280612) (lf 747680004065902600) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162443) (lf 7674737332057157451802) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 9060024331) (lf 7453340383171314171946) (lf 1105927)) (node (lf 6862972516324592599178) (lf 14630469672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323595) (lf 9150539935839179931724) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407076245678) (lf 7010429357724455305228) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 663569) (lf 116553870131211) (lf 936853182003937342) (lf 663569)) (node (lf 864788446912544912) (lf 136350985551916) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 16443179016) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529086) (lf 6125012668180596998164) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12349284500) (lf 1117019160485757030) (lf 12349284500) (lf 12349284500)) (node (lf 69823216672815) (lf 16643981364) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241869901) (lf 134703329247300) (lf 6241869901) (lf 6241869901)) (node (lf 3195179) (lf 7305703369191469744150) (lf 3195179) (lf 3195179))) (node (node (lf 15235063971) (lf 1008889887871205400) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 8265096210403906191418) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805726957799) (lf 765702099425329160) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178841) (lf 7231916400593078714404) (lf 3178841) (lf 3178841)))) (node (node (node (lf 352267) (lf 1035911486239457304) (lf 1044936280431722544) (lf 352267)) (node (lf 95119232770189) (lf 954857684640104492) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 981901273710936148) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 6493947545257412608012) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 102263910547514) (lf 1071967769371279434) (lf 12013723795)) (node (lf 1387172460461703204) (lf 954865381221548084) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 102762974726248130400518164) (lf 1103509461450686476) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3547567) (lf 6272640663966070390804) (lf 3547567) (lf 3547567))) (node (node (lf 221205) (lf 774702702281457688) (lf 221205) (lf 221205)) (node (lf 106115691421881) (lf 105559827677238) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321435) (lf 1103509466014089296) (lf 15101321435) (lf 15101321435)) (node (lf 3473717) (lf 909809594007109654) (lf 3473717) (lf 3473717))) (node (node (lf 11544076450) (lf 11543085096) (lf 11544076450) (lf 11544076450)) (node (lf 57729259987013) (lf 136351925076026) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076843046387410583718) (lf 91265370996744) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440993) (lf 891802892078989348) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 999900283486847014) (lf 1597573)) (node (lf 126455045701766) (lf 12482723880) (lf 126455045701766) (lf 126455045701766)) (node (lf 128106595147973) (lf 119859653066816) (lf 128106595147973) (lf 128106595147973)) (node (lf 16644907208) (lf 909831583300042760) (lf 16644907208) (lf 16644907208))) (node (node (lf 385055) (lf 8456044555) (lf 891820490707484740) (lf 385055)) (node (lf 7449485359) (lf 102266124582956) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 9150593986731289870426) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040055) (lf 7305703363693911605260) (lf 2040055) (lf 2040055))) (node (node (lf 116558434312324) (lf 13691314252) (lf 116558434312324) (lf 116558434312324)) (node (lf 11585104751532957909018) (lf 1117002666804314164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426865737) (lf 1103490771363348516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 8191210134026410508308) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 7527109335172172431384) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 123152013983798) (lf 15235342531) (lf 15235342531)) (node (lf 1892579) (lf 765693303332175880) (lf 1892579) (lf 1892579)) (node (lf 3440961) (lf 792718202718519322) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 8191264187117543702566) (lf 2483134469)) (node (lf 1400875) (lf 1035940071326973992) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 119860189937736) (lf 13758980291) (lf 13758980291)) (node (lf 1941677) (lf 1071967769371164680) (lf 1941677) (lf 1941677))) (node (node (lf 1695903) (lf 126452897726516) (lf 1071984267011932264) (lf 1695903)) (node (lf 16040583343) (lf 116559775957036) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 15435874404) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958573) (lf 7674755338759085572108) (lf 958573) (lf 958573))) (node (node (lf 1677910025) (lf 15033171979) (lf 1677910025) (lf 1677910025)) (node (lf 12685107373) (lf 1117012562409111604) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 1103490771766001706) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326241) (lf 999880487445659668) (lf 3326241) (lf 3326241))) (node (node (lf 6510092313) (lf 9150503878454858579992) (lf 6510092313) (lf 6510092313)) (node (lf 117111478853765) (lf 7822284280641524072506) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 936831191234035720) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 8191264180520473935898) (lf 3342667) (lf 3342667)))) (node (node (node (lf 581639) (lf 83571943735320) (lf 7453367404769078444074) (lf 581639)) (node (lf 59926672416811) (lf 15033172008) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323589) (lf 1008918473428697164) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 7674512144379207122956) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 123151745204235) (lf 8191246189211708604484) (lf 14027202705)) (node (lf 105564995944592) (lf 105557411676212) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569923) (lf 134703730999304) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 7453178241490100633620) (lf 17249018049) (lf 17249018049))) (node (node (lf 6107127827) (lf 16643981323) (lf 6107127827) (lf 6107127827)) (node (lf 96114251527134608588390430) (lf 954865381221548086) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 794717) (lf 134706147819630) (lf 794717) (lf 794717)) (node (lf 3326251) (lf 891813891356016662) (lf 3326251) (lf 3326251))) (node (node (lf 12013887651) (lf 83571340247064) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 954865384040333370) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805324288167) (lf 909817289648668680) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342681) (lf 792723700276658212) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1400971) (lf 83571944439832) (lf 7305793455477668479024) (lf 1400971)) (node (lf 97318390243469) (lf 11543150636) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 1008922871475208276) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7453178237092054122508) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 981890281211904064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1035930175722176564) (lf 34638307581975) (lf 34638307581975)) (node (lf 134154714382484) (lf 134702523645972) (lf 134154714382484) (lf 134154714382484)) (node (lf 3227913) (lf 7231871355800711905300) (lf 3227913) (lf 3227913))) (node (node (lf 6241345557) (lf 9150359763266782461976) (lf 6241345557) (lf 6241345557)) (node (lf 141300197744817) (lf 1008916274136809526) (lf 141300197744817) (lf 141300197744817)) (node (lf 14967070927) (lf 1103512766159634536) (lf 14967070927) (lf 14967070927)) (node (lf 3408183) (lf 6125057707475405668378) (lf 3408183) (lf 3408183))) (node (node (lf 11544076420) (lf 105557411659816) (lf 11544076420) (lf 11544076420)) (node (lf 44535120453641) (lf 900825485301841984) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 93464394285064) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424613) (lf 8560226089090658467876) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p37009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15d63698574a4ef096416d527580b204fc094527381da0472938c0ab017a0b6a930c0ab0162498210dc0bd016e086a898c58b226149be90187c6a4db08dc20286eb80b21baa935c713014949a612c82cca4cf07fc1094825907a2094335526580b2089c01d8068a4c7480c3b551bd80b201ac8de86faa4c31184047525f827e033c115829b0e95478602c803d082201aa8ebc37305a146a62c584a68e9701648eb87f10e96084400780052351475e02c87030e4e478210ad1d704291e5640d8794a36702948d981c0a4bb02ac05e82dca4b7096416b5259a3b61cb28dbc015014a46dc374475d8fe21d7292bc1d30521495607692128f671e643d9525386f60b723a1c74301494946025924f84ee49360e981f4a4971c540525131814a129c8988712a493480c385524781d6049a120c31b048146560319194a48b0ac41b5524380ee0902912c683244949061a48374a47f212c3c4c83d0f1148f68ed873aa477031416e523981b609fc16b5237855e0b7291ac07b01b609fc8f946f18de21f2a919c583092a1452377c75d002a1fc4377523184fe0b6a917c2af043548b6353922b8d8620ac41e883aa4531ddc3a8c8210ea1489e1f48518a32b0abc8ca52258d221a9a8d5d1ab0eb11f8e41e87e2a4471a543538303045a0dd2910c5670a25487e8ed8758905b20bc41651f18e3602923e7c83d0f9d456e34482e505f11d563aa915b059546060e491f123411e1e1ba91810f0d487617282f6a43717fc88c521985d60d4c18f48479092211c8c45217891a030a90ac1a106dd466605580b1233147fe34491fea42701840d28134a3ff0b948ff521180ba1c643a480a50c8a085a907c243241b02948db8756a41720d43aa520986e20b42903c8270e8d481639d9203904e1bfa8fbc05d045647da900c05b0251474e02d91d2a3ff0bdc8bb831ea3fb21243c351fb8d120bdc8c386a6a3f31d5c8ef82cca3ef00e40344709906e1c228c8d19d0599447633586c3223a208a36cd1910db147d6341919123111be637c884722f547ce025808ca3cb01dc02e81c923ca47c6121874523df20dc3ab51d7a3ae1d1a8e7c05d23c91d0e38988350e0d1bce3d986f1814a1bcc38e46e78e861d2c37386f10df61ec48e751ed8e2e0292375c0a50e261c5c37386eb0df61eb48e7d1cf00d947ae41387aca3d31d2c3f887b0a3cf1dbc16651e58392084a8f1c39307bd47860348003024d477e41b8768a3bb020424380c2a3b3476405251d5a3aa02928edc8270e45476639191d7904e1c5a8eac7192296049a8e9c0a50e2e47463758723025d0b3e052871b059e1dbe378876ea39f001c1ec517f83a245fa8e6c8350e3d472e0f78a7ea35f016c8d751c980b600ec067813f238f01a48cdc0a523361bea8e2c2bb2387018c10d51c1883a0f1a8d2d1a50e8546fe0c98126a37b1b9c38f8128a37720d43a147a9906a1ea28dcc0a50e2e1bac3d683d68e57029439591b7906e1c528dac0a52367466c39b417180fa05c28d8c37b06d602ac16b51af81d646b6052871723571bac39181288e4b1c9440d8748a353049c03491a78e3e469641a86faa3471bc43a541ff8e960294378871a83ef07dc00e81fea3430724108519f859646760528767233720d43895199809202328cbc063057646560e8821aa3271b5c8c8c8470df220e641c86c282eb01f40ba5109879e14521b4c69122110d9e1b480bd06cd1e1634683bb09f11bde37b8784a2ef45dc3c3518f8d1a1ac28c6c1db03ba1a028c5c68b0c2a1aba8c4c69122f545be8b78786a30f20ac3b9c83d0ee51bd641686f50f3e0dd28c2c2c306e9460e8a08032a3031be43cd517f809607e28bec6990db11df6424877ca2f71adc36c5179908e45de4248770a2870be43bac6c322861dd2354c6830d5145d6171820b06051f4641787d0a2e7013c0fc51718fce1fec3c647e190921f828b7c849105145b637a878106091cce399916b905e1dd23fbc2b704ad130e2c7882d105e1fda25cc4b9015e130a8b4c699069a0c0a8b3c1d503a60ce28b2c5090a0203fa8b1c0f1022944b61ce912ca2c3319c635cc6f0bfe31aa8afd15f1c820ff471946b58dba1ad28afd1511c861004718515d822a00b40fd515b906a1d9a8acc33f0671455e05580af0b05455634f86b2a2a70d04368515188260fec71a514f80ca1a841f7514d8f5e452e40d87248bbb0fbc2e985dd0d01452605a80bb0065451e34285bd228b1b0c3ff9143905e20fa8a0c1d503ae1a02288c6a10a22019424783eea27f1a7c357513d95ae0cfc5fb513b8932030a89cc6750cf6144a89bc69d0d6544d623984a48fd720d43f54aa995520cfc5e4513389161302898c8350f8544be1598656a25b020424784448a2f145c33b8510a25716443685129891613040558582a24f1b8436851258a2614443509122a24302041cb9120a2471224032841d072a0fba890c455090e111288fc6c306ea20ec41e879ca23b212441c511b83b2095a88cc6830d4e16dc88bc82b0ffb20f43fe51158d861d8c4108840a22719c4888c6410da1443e2f68222a21b154c29e44af895e12dc061510b8d061a4435b85f70bf617f432191098d4e1b5c883c829220b2124423510381fa05ba880c6830d2a1aa226bc4d509ae00ca87fc6bb05d60d1c18e422383b20ad411150fd841608e2352c6830d49) (ReplayFast.packedGroup 6 0x20ee42186c2904720ec361474190821b0a376c83f0d8519ae411866a839f1d040e740158dda0052374c6e900291b963728014a31f0c6c0ca82a306b544de02e92a2a23703ac02d91bea21f018c91751038d124872861c69d2315426634f918e8fef01fc3fb46b58d161ad283ec68b226d1da60279162888b0204222409580f60252048c07b01211d5e031910e843f018c10f421d80c60872110c0630441095e03f82568eab01fc88d46af8d161aba27dc68d09f50fbe03283ee826b018409a408f80f6023a046c07b0119024e03d809289ff1a3427f44f98d1a13e227ec68d09f91ace34586b28d631a2c358471980fa440a0b7c07d02dd05b603e816c82e701f40b94715829a4952111c063044504a615f9216814b04a438c90271f5a49e483e8fad0316415c03a8e1f02ee3c6c052814d21311bfe3aa8242814b03b406a8061026a069c86a91990456072414d805d048647943ac87570b7e209c41b86ff0e2a029495b848121a2431c89190c325ca434a38cc1290e321da4750cea11f391da614e87691f1e373c73f8f97045601cc12e81c925a6090a3b4ce931d3201d414e831b039205dc8d092d704921d643ab8827106e1bfc3b4918104564a4411580d125c605e40a58ec0a5c70174034803502294a4672e825d259946060bc8d928f2309640fa471982521c647ce907102ee3c340a6817723023c3238cc1290f223e5c8028dfd00ea065402e822b02ee3c2438c814d20a141a62c68415252141962d280328e3303b403081350e32417e0a590668e33069c83480bf01560dcc068871903821624833471981a20a7439d873d104e206c37f871900e201a495b83f1007a419482f92cb88c212f2930c6ff104e1dac16851f78eee1d8e41087628f2304a43c892612342373c8fb8edf029a3e928d0c1c900ee0a7418d817704921d5c41b87692342053470a92cb019e475a8d0c29d234149867c781771e02053480c47918f2249846e791f71dbe46060769180a5c3052c7de51f78456034414e814523ee1bfc413876b23ad49860e4805d00ee0a74030831b04921d5c41b87150ed205dc97080ed026a4984068822b06e64b8a972c03d081e01b2971c29d0596466612c9198a4c3069c0768049032a0a7466f8e3b01aa4adc0528e37090238bc282811724c213e2970c29d00ee072418d82490eae20dc3b491a19b56034411591d68f2301dc14e80611be63e3c068819506360dcc0bb8f0101da04d405581a7207e1e4441b875723411e4602c87150e721e44052835d0ad6070496fc14b20794b7606891f69d4305e475052db8c820a3296cc1791d514b5e07692d582f205dc72e52d38eae20dc3b492cd853a4b3278ac1771e294b3606a83730595477e8ef8756a54f1b841a09110a4f305e47584e9982f23a62923c1791cd947ce1b8830ca35702b432b4e9382f23a4a3a3c19500ba0bfc923472380b646aa094c7230e8e409c83e8fad20ae387c7b480eb032603440e4807504560a6c09451d1872a0f1a38fc0eb03261bec41a871f24e904a696a813f01a208ac02e807b04b2096c7f6804b011a0374868812921a61c7c20a8835254d1d1e3918747201a40146f98f8f1ea20c6c0ca80eb02ee3c0493c804900ee0a7412482450386071c12c81f51f91468603b807b049209140e3825923e63f223a3c2a70e8e0bfc7a38f591b7a3d5403a822b01a20c6c0e482490eae20dc3b491d6a303012408a47478e8e373c7ce8f470332497a391d2d72302468480690051be63e3c7a88e93053a01dc18d819501d609741228759104e1c8c02c8129028640f28d0c2ff259a3d1a8c0d2d723024b5c03a81950e8e40348028df31ea23a4c14e831b00b203ac12e91a104891d1e0ca807500ba0a9c3a3904d1eb20c6c0e480eb049246868e887588e8f0a9c02e819500ea4b4c18d81c904921d6441387230e8e46841158dbd01d604ba969c2a7032a3d546fe822b25a54b5e813907d1f5a415c70f8eb1053601d40e4822b01a2097496ad1f9048546067c78dcf1f3a39fc7cb805d054e08ac039825d23014b4e068874b0286419a968c583259f13642a752cd80ea0a9c17f8f591b7a3d54736822b01a20c6c0e4825d23f209223cbc7f10f2d4b2e838822b1c291efe3cc87bea593039409c8126a58f0a4c962c0db05b94b0e01783caa58301f40d192b0a57f04cc28a52bd87d2145295dc0a50e32206c3f78570a41b483412452b9892a17ea95bc0d908ee029295ac71901494ace06f848901854ac606f848b01851d0e3a18086a55f125c28752ad85660b723d6c07723a51c5e0528717104e1eb493e52ab8f521bea379c05900f21bcc94052a9888e12f2953c6fb00e148f691e81c0a54b0e4c21c4215842a0292951c2a123414a8606f929ca53f1eac3dcc8370f714a7603f82ad01851c4e02c80a50e2620d437d806d000a499a94dc2b106dd4a6605287130e2e20d441386fb0f5a01ac00383d6a52f036c94ac063055e030a949c40b09414a460389205a40a0702947c0af01820b6a946c2ff0e954a2e17f91d2a51300dc043471b814a1c6c3f8881d0c9d4a1e05782dca50b480c3ac526d81a211ec936528188e601641c99280a5070164940c3ff07b149ee93d80a4a4ff1f0c251527d80b20ffc1ee527b8e2e480c03646ef80b200ec0e386ef04911c7638e80a4a4f31d64413872324e9)) (q (ReplayFast.packedGroup 6 0x4a44121425f9da2031498981c9014a3fe46848d0d1b9e097c76f87151e8e04fc97a91f925223e1a12fc1c905320d140a292dd0df646ec90582110486092412f82eb063e47f40c188389ff33b4498980a51ff21bfa7fdd069082a0dc403893030df53fe67fd87151eee3fe47fd531980620f1a7fdd3151ff54c2e3fd871d0df61ecc98e4ffb818a072498b91f904b2012c98c80949da34c4c0e4805d0532029476882250456377c6e78e370096062c06c930a9da34c4c0e480d51da2373c79a8edf00923fea768ced1026e4c4c37f903d0092012c98b4ff98e2a4adc12c81f71ff14c2620a8070a07b03540e48ffba60e47e2768d3130392017414c807700f6029476882250456377c6e78e370096062c06c903c9da34c4c0e480a501aa3b446e78f351dbe012438a8f47027e4bd48fc931b1f0d3cd60e48299028a4b7497a86fb1f0e482c02593089da34c4c05286ff1e6a006c024804b24264c5c0a2813f1da13cd679a87151ff63dde0a5813f1eed3fee7fc931b256d3fe697a80d51ff23d2c38f8071082a3fea79ad3151e694c76036800707ad3cd60c580d503920a6403b807b262e217c79a82432637096404893198c7a4b9a79ac05d0eb247bc901924b25ba3cd298bd2f502ee3bc298ac14502963cca989d0311f1d4c460bb8f0ca4ff1fec93f530f857e195a95bc0d5256d1bfe0c59031014a4c1402487150dfe02b40558dbd01d64c3c09b87151b7a49b412c825b1bbe0dbc1b6833d22ce07d2987c04906de0db419e833905e6045237fc0a520624c140c586ff026e1c546de80eb00924c1c936c1c9053249b2985c07b00ee40f681e930aa61b050471c46ffa0624c140e4804901aa01dc04682590dfd4c2e8f8875d2613090c983c259011940f6238847708ea11e471d8e2f1c7e06a4032903c9e6f14246de4f3588e23cc423b84791e6a3cdc0d4903ca60b05dc6d553038392482c980c24906320d9297fc0d1256d3ca60e48299105e090c2df875924063ca297ed21100e14bee901806ca5f3125c97bc39507dd3ca606892dd00e24bdc799841508063cc48918f28a5ef034496e8069007a3c8a97ac0d10532096c94152f38cd61dc2978c38f07b14bbe2318090a5db03b409a52eb832603ac90052e9857e0a3e24b80c285170a3c367828aa5cf07d40eb8630a5cb0e5420f83c8a5a7452c90052c98c7a1b4295bc1c923f30a648fc52b3a28a16ea949c02d03f940f615f80c281cf039c0c99200a06302948188df3203240f40a29292a07b3a4c6f98237208208c47e480d5053240f4948c25903ed40f67e4901902ee3c0438a8f5101d640f494886fb25660014121875923b620fa959d2b300d6105481d52b3809634cc06e92a5811a0a2414386d1245f0df491752a386320dc41b25031814a37cc8188e92a5273c0409f87151ea140c680c80d502ee3c0402487151ea240f409f92910df601a4038803d07e210542019031207640d48e8c46123a14a4607591cd107d4a2606e8461012147ce1ca83c88dff47cc37f5283838e00ec121928500d149d631f8290a4db1c8c121526ba3b64802933d28500d9497e14c81c723f347e4121439987360e64340511b80d2469c88d522f8d5a0c3a90ec2bf06d9486603492118df647fe8e69200a3eb1df43b851e98e92452c09751e5827e446a8f1d1db025d475e8f483d8a39303ac097506980b241a237fc2990dfd1d0e0398742a37f0174933421580ba085236cc6b70db146a615492108bbb01942ee46ef80ee1bba8d0c07924d91bce23d86f28dcf017c3735199831a4722288c5110a25090603b8240a2fb034c949515f88ee46a28aec29d23ad455603c92a48aeb12142ba515188fa478a89fc6b723e90da635b8368a21b1a2c8aa48498bfa457a422c04f22b9210e0c692c890830194959483f831a49d241ec18d24bd20de23a9282906b01cc944482f85424792413c6bb23fd208e35d921890431adc8be481f882a4542036c05900d901a602c806880df0164037406b80b201aa038c05900e114fe35c853e8a771ae429d45b98d0a16e22ddc6850b75084602e8210810f01cc043424780ee091a121c0770485059603a816487b7017c1ed43d980be0f6221ac07908690f5e02f83d687bf017c1ef43dd80be0f7210bc05d042d084e02e8212825f016c097412b80b604aa096c05b0259049e02d8126886f01e421b42fb8d120bea17cc68905f10bf634482fc89ef1a1c27b44f58d0e13d2279c68709e50bde34482f6849301dc124443980f210e2353c6830d4d1b5635b86d4863b1aec18e45418d72150229ec6b90a79207635c910c86431aec190431f8d760c7a355c6830d5513c634384f08daf1adc36b46db8d6e1b6a122c077048916f634285bc8b6b1a142da45b78d0a16da40dc68b227d202e417880a8f0320bc3c047ff905e1ffa40ac83d10451f6e41387da8ff720d493546e5906a1b923dbc83510291e9641a87b68f471e943d1478f8f4a1e3a3bdc7a50ef51d4e3d287528ff31fec3fc47e78ff61f9a3e9c7fb0fa51ed63fd87b48e6b1fec39a480d904220323e0c8210f81200641088008cd7212433541cf9092073a403c849100d1e663cc881e90271e6440947f38f321fca3efc7990fbd1f2e3cc87ca8fe31fc440e47ef90361fba3eec81b0fb91cf640d873c8dd320dc37447a7906e1e9a361c8450d85) (q (ReplayFast.packedGroup 6 0x89c74392d89d87107c1f74e879d0e0dec158807723e21d7475fcebf04853a1e7fd80df015e0dec0bc8e869d7f096416c4e8785623a1c75f82d908f240347614d0b9a12342a736c4770ff5342e96c81c9054239b4121825904920c6415891b09a130a8468486fb0392482c12182591a163c5406d90409e8f01840d280c29a17342437d82a10392482c121825901b60ac41bd82d69a13036c1589265258a0dec9188fe48e971d2c7d6818f1e021d2c052815f1a1634247d64edf9f7610547de4d099dbe3e941138f871e960a840e48fed1e8e0bfc8188d089e9740d473f4edf9cfe0a840e48e6d251a090c7a382611f0e3e940c08fed1dbd342e7d6818f1f5a342c11390269a173e94150928d1e8e036c68582a100ee017491a8f872506499412c86fb01261fec7a58f511f76118c16f8fbf87021b427a8c47508ee3ed42848fbe8e973c040af80a50e96036c93c818b0542072418d82490eb239b48ed82271ea13ade38287cb094d1d2e780815f0e96089c0528eb724f202940af8f010e96089c75b82a103920c6c124875923b63d463a392d5248e3d4496c8fed809e3da6076814d02293d460bc8e869e970e0c16f4eb9834e04d275bd2351fca34840bb8ef10092023414282830da20e0c16e82b30c5d1d2e0c5874a9cdb0a8403b805d0eb247bc9019207249601a403891cf08e200f401b83f107aa16fc75b92f71d711d2e052815f1e0239b43a54eb18c7a18c2736ce6d24f20a840e4831b25ae092496a8759240601a401b8ea9029a4b8a736c2a11cda05dc7f68f1a9cdb0a840e4807700ba0c6c124875923de48d49019207249649940348071239e11c401e83f107aa16fc7f892f71fe51d2e7a882a103921d2c7b4831b04921d64901926502f23d2c91a8e6c8e970a843a582ff02ee3c6c0bc8eb11fdb410412c827f25063fb2820c04901193c060528f011b9e4104821c0db230141067fd8e14a07740ec16b503fa4ee090a81ec2a1039201dc02e91f10eba4c0281dc25904853c060528f0101b646046e74f019e02373a81ac1811dbd40c63ac91db0259409e91a8f869e0305e4780500585660b6a780c0a502be0a840e4807700ba3c040c58e1f1b260c6c03d86ef04920a143ac91ef23b6492c3a384711b7a01847e4c0c3034e38ec2428e3f9f3a38fa7c7cf9d0c5d3d460ca81931ed13c0605282b31b261bbc142862e9d271d648ed87468ddf0234024930487a316742dd4247854a47b20afcf8f1d26029406d90191ff6029406d8f8f02ee3c04024808d050a0a0c12c8df3019e062c12392351f9208d48209019007640140e3807b00b201d4813833705460c6c120875923de480c925806b08e20fc481883d101d6057c7a88061029a030c4d181a70a990f461f88471200a1bbc1c683d1206a0fbc2ec862ea06311c469982b3208611e4242903b207e44ac2604247814a37cc7c79005019e036c0bb92351e023f2402481c70076023403482590df64a0c90582a3048e409c18c8367050a0a0c699837f86fe1b42806c2b105023e727fdc37b05620b727fcc36301853f6e15881a925611c7e0d4871e9f3b195c7b7c59f0c613d6626887849e1b16342504ed1871e0f5a12fc63f0525029612f80a520e104a60d280610251029612f80a520a13a8624c930e9c0f0a6c2e1864a8e3f0afc89d46ff8b3e17da052c25f1f4a05e412f8fa504be3aa437f825f014a385438f8723829642c238fc18b1e2a1c7c11580d505363d840d28e07015a1c8a703c22b009240f238fc22b0316035414d871f015a02ac391c0dd215e3fec858471fa16208ac0758f150092062c06a926d04b2024438f806900e200f420a90a108c242ba12fc25f1d42097c05286ff053603543918f971cfe072412e82430eb2480c0c08edf0e2a3d1c6e7822b006e04fc0344723a3021c8c74c4dab85ca0c72391c179045605dc72e87151cda04fc97a8e8703ee096495b46ff9f1e40c4802425f814a097c8068f9d209a381c02e81c91da21bfc8468f0d044e08bc7ed90911eb236ac3914f59809600f4840846108460f1c794c03103f536ae0758ed1019e062c8de8075031603ac7688dab1fb63ca48474f3585ee1dcc3ce83749e53103c2019081210a012c8e84f0d9da2033c0c580751e1a1c8c07592189e1b037415081c900ba00d401e908108c2024412c8243105e1d648f785bf2406492c891807107aa4212768c145027e3c3438a8f588dff033c0c586ff0e473d6438a93108dff0a840e480eb0dfe089c3918fda8dff03ac8ff86fb0dfe01c26d5c42108464214840838f240235068a580148977122425d46ff882a423a12fc0a504be40146a08f971bfa034437f8f090e2a3d540c980eb027e36ac7e98ed120d648bc14481f69da31c547aa80d104564844038841920cd36ae09f8d0da422499237fc1771f2d097e052931304be037437f8225045608b46ef8e3d0096337c952428985120a1c36846ff84be037498980a50dfe373c79a8edf00921c547a3813f031a3b4237fc25f26261bfc6d58d0c9da34c1c06a80dd0392017414c807704861d648f7920323b6492c034807108e2000c01e83f1097a118441f8f6e9b57012406e930725fd343698a80dd262e012c79482590122118c973425fa6260724052825f044a08ac6ef8dcf031605dc6d587151b7a03ac98687151b7a0a64391c7231a13) (ReplayFast.packedGroup 6 0x19842db532d8d3e1b7c358532b90661a9a73dcedb030239ea994c17702f2395a47bc07b265223dc752c1791d494ca603e8fa111ef0d1c1a688f6a64f3ea40be8eaca64b0abc98f53238d8a07860ef81e10d014c8603b829923e14c7e0e8821ca63b11ec1c983df253e10e298dc0df097d1b9602e81c50dc93b0e1ca8ec2a62f11fc1c985c907bd4c562e483dca62701e423e87faa6230a9c0ce91eca61b050c09653078b0e15ca982c1a1065e05b2981c2ad05b54c0624484bca5ff0ab413681d304ad312e3058c4aa5eb18142ff8c46908f211c41452efa22e1a9a973c4db0a0e0e7c34052b780c24ada971c44b08923962970cdf307ad4b7e73081431c914b66319863d08894b5e3ef8704a5ab1a7c18686b0a56f019428b4e3b88ea0ffc184ce3b07b90c06180865f06113a3614c829b1d194a96027811aa52317b410e528380fe0adc0615279a25a49b631e862ca4bf103c923c4ef0a5948ee1968366a47303940758e4aa35b016c8d65231a50a490a917c1c9248548ae02981faa43f071c1309242a42b0b541a0864101120a428efc2990596477c921520d8532071c12d8242a1e7123c87951d9831a4764096503183420cbc81842df865e1fda048c0db01210b6616f80ad05b147fe8b5879ea3f30d4c880910722f547465ab91bd941218345a651b1893244ba8d2c20b2025463e2ce85b6a3031b7c368411f81de05b208cc11f003604623c2c4d30f09454615b836ca277134c27c50f786161ac2879c39d07dd0f362cc859707163f6c1c343c38786007c1e650d581ba0242868c2e30ef60bda848c7d31075423626984faa103199c2da50718f9e1ff42da866509e141ae32186d4a0d30b8c1a68304a0cf134427d5065888217a282fc5a70065415e3c59051a2d6456a826c25122b1410e2208548a07f15a429f503b8fa620c435450358d221aa2818c2b706d5409e41684f30cba1aa2806c4d30a913fce26c854a9fe30cfc3684fad8aaa3eb27f6c10f030d3f96128862c9fa720e417291fd06413f2612883329f770b941904fb1a4561aa27d6c4c70a813e5e15b832f24293dde02e87b123d6468c8f6800b04253d8603c847f0ff53d56026808e9ea3013c0fd4f37837a3ec2780c393080a38fe1ec8e3ba55601b271bc05b22a245340974e2f807a034411b841100d9387e2cf862a9c2b032c2268041010d37f601e83f907b237ce955806a9b9f36f4844840f20fd36f61fc8403210534362bf84d90a912f860cf80f502d91e562a187188eb702bc2cf930e8e8f053409a472383320bfc09345e989b215dc2a4435d82ae04d2066c0cd0082114404341bd82da05c407e854881cf096c92f40a581ce029482f8dfc82bf030425e40a582be033c6e7815f1be6039c05285e9260a385404b80c50542072409b80c9037a364c0248d0d0e4636f438a80ed1c3e0c6c124875b0f2a0d7409a80bd017e069c71d86d31c7d1c8e7808e871c3d17a60af80d71c6d057e0738e2f25c238bc6f980e7014a4c542f4815f1eaa0ac409f87471ec1057e05280e71be638bc79b814b02be434a2b5c0df05b5057e2f493151ea202f40d5814b0316072402e831b02be072415082490eb61e5406f90f50e46120487585050aa20b741b8838307020d7419b856b0ade165c5f04f37814a039c6f98e2f0bd23cdc0d38f769f0f169c8324f378316072402e81371eee14240a590d321d6057c79b848321ee0acc7a545e98bd24c547bb8f558e2a1c8a2f4d3150542072402e807703163d4405e80ab1eee069c2f490d121aa11dc8f8875d207d17a60e4805d02be052c879847721e9178e2f185e90d013d4609b92ed1eed3cde030815f08e204d4013801b25ae036c06182d301193c26158836c9c5f37cc07380a51b9e4c1470a8dcf1c5e037c7848ffb1c3d3c267178f090316072402e813702be3c046de918101da3c54030847101be01ec6868fc89e2b02f409a4e2f9c2a38dc7178e1f20863fea784c049230138be0c581c900ba057c23b84751c7638bc79b8f0183920a8418d82490eb61e5417f81b3231d37ce07392df1be5057e03b82a306364832073c0e702be033c6fe4edfa34a084a0afc0e7019e057a74cc2ff01ca44dc39281269d0f0ac43a3c37b1e951bbe24483ee82bf373c073815f014a1d1c3774d0989a213e23a3c7471c2a1c546de80eb05620dec0e480971a11343614292ee9a1349ac04c80c50eb240ea3a3cf1506f60ac491d46ef82f2364c052815f01ce031498286ef05060cdc70a80c50dde0a0c142809919be387c3a3831b036e05344ce83830da11d1e0e48e1f1b7a0c6c3a3874ba43e0922073c15f014a1d2c6848e8720a20ac47cb837b01ce089c7e992391d31039e7cb80e71d323c2438a8f5501d6064c1bd82b1247234347e940e79f2e3b7c0738f549dbf0dec15881a506d9039e01c80690df647340734e878e9641443a58f9702be34240528e87044e3f4c91a8e989d0f3e5c74c9057054e3e5c0ca928d1d0e3d5275fc1c524ca46941084e8782ee3c240248f68936f13bc4db4d099bfa1d2e0af80a503920a84780874b056234247438e7f006e3e941bd8f4b1dbe01ac37d920b1d7d3d2e06f82dc9d0f34241588e87044e3e1c7d2837b24713a1e6848fa501b60ac41bd92391f0e0ac4150925b250534260c58d089a170c641b74d098542072402e8d091a16)))) (q (q (ReplayFast.packedGroup 6 0xbe248dc5530ad214ea48bc01b25852456040807f1edd232e34488ca91eb20143a9823891df1b7c40d48e187d217da45dcedf00d922a634185250abe3ec2052c0a511e9098e1328e96814b0294131896090cb07ac2de4551872646da29cc0292385098e447932c814b23ac1a8888f115202944778683016601ec03f802900fa15640b082eb0d763e5473c8f4104c61b0c3c7831f05fe470c7c540a59152219434186bb014a249c2b1893b0c721b0c3bd88e111750296454888f010201ec03e80a50a7224a448a8639010a159473c81610aa2248a472c4b10b310296454888f0ac614e405286cf0dc2223c05980b106de0e1a052c08100fe01f4318867b0a9e029229cc08100f600ac00c863d204d029617586bb0d2a1a0c059808100f601fc014807d0c62166c2cf821d014a239431d8085223a39e429c893691cb246c48a911d098e245a470c1f322052196447835111c205540da886491c323942af858511521a0c35d894d0c721b0c40a878f105645b4880894111c2058441189309283020403e855189b224c44a08550a2db21bc2c28351016a02cc058808100fe13442c1851322721a8481dc6570c6523962af88a90d061aec447851d11ca1a54354882b102a18e44a648e58a3a01ec03e88e5264e25a2457c82b0ee6456a447c351111e23d445788a8a04f11b423584b1079123fe17c88cd8ef620cc35448af9f5602cc01491c311d60dec457834100f601fc0148f5104bd22be47f88af063623327d5c07b00fe242c1454f938b6e3e1640087769f030b8c08482f89e030b8c17c488f911e23d276cc6a125793b2623f871a9cef1fc48f84e7582f23932734c68306a60da244cc8990c1a2532466c07b00fa233445748cb8eea440a447c8cb111d23be43789369197096405980a711de0b6c465808100fe02d40598ec91cd218f47c74e6982c2245a45ec82b0ee6440a447c259003200a445e9335111e07d473448bd81660964053807b00fe01f473a88ef1f02099416d8f92911f01ec03e826104b639da441c88303d207cc4474883910607ac45e48ff91fe05e447f807b00fe05dc7284ec9926e01ec03f807d02c202147348e7704b639d24b4c55b0d06147441d86ed0fa6409a48dc639123522ce26384f290df020403e896890c722cc431810f10dd22ce085810911653a962798e7b85f21f563bd87d49cd301ec03f807d1ce23e0412e8f8292d3134c2a748ef803200a40fa48cd91de0bfc76481811cd10d4605980b106a20dbc46648d3806e01a2466c027016204d4466807b00fa234a2e8c5d10d0123360a688ae86a323d41a888cc91df01ec03e8ed7030239ca1a8c35111ea25a436f88ee9b8f07ec14949698162009c09a8dc706a22582477c8ef06a625a26e3c30b266d25963a088010b6923fe03d807f00fa39d40c08ed8919b23fc4788349119924e623d8f009217006401481fa91bb23dc35348d98d762052469cea51f410eee9948e7a86a302c447a80b307760d441b788cb11ba234c457c07b265222ba1a8c0b1077623d4059807b00fa0d441b288d9119a058447883491cf5236646c88ff868e23fa46cc161115f01ec03e8e7a86a302c41dd906711ea02cc1a886e10b2e159c1b788af11d522d68b6884c915f01ec03e8161115e24c41a98e7a915f05842ac84c70a7a1fa43c7882312c922b647b830486a30eec83388f506a223640b088ac86a30dc4058802720ce04d409b812100f601f40b088ad115e249c45d851f021e392c6cc8933006e031c0358351240922be0b0869520ce048445a8353115e24c2483c77b265522b603d807d115a3b82457c51d207622ba47bc6f7106522d634a82eb02c20c7c8b6878a915f154c03d807d098e147427988ad83023a021ddc0b101660dbc08088cb11ea04841dd88dd127222d21ddc3bb11ea05844578101115922be4838027016204d40a688f5026e006401482f5023a134445748e58c7223921ddc027016204d40a688f511ee15640b083bb00fa3e8447fc35312150eee0588027026a053447a82eb0776241c08086830d7604dc00c802906820bd408e84d1115e450c03e807f1f2a01ec73c80190052228413081fd1f09233e260846a915f02d4015807d2672233c6e383f10832100c7d585dd1f450eee45786c7077522be4838027016204d40a68101119623d436883870c6a23fc45682eb0d061aec47b8559228622ba456c6830d7622b42ac8fa585ca450a4a0c56706a644fa47fc027016204d40a688ff11b9241e01380190d1a04721ddc3bb120d23fe47b88fe920f009c0588135029a23ac47b89070dc2250279bc5690a79232e040807d259d0eee2c28081004e02c447a80b5003201f408e84d10a9e0eec45688b502c2232c96883530ad23cda1ddc08100fa02c40138019023a13442a784f9026a053408088f5026e048499c85250776237449cc93311a70d4c49c43bb85ca1a0c35d807b00fe154c1dd893305f21dec36188cf063605e474b48cf810201ec03f807d1f4a39e47ca8dc7089e032413188a3806e01ac924883487770b9435d807b00fe233c0b083bb11a6239431b883b0dda1cd48b5818705f602140f28293114524ce34a82eb05f247d418248e19246147449948d991b21474470533980fe01f47d490550636427299bc69f0d614cd612c93338166029c16d533182f23ab2997c7fd102a) (ReplayFast.packedGroup 6 0x20a488286d522f6120c1b9885b23b136de42392249b6b01947098e1907f6385a386d0ef256e019403180610b221c347098deb1c3205549b28401266e21fc43e8691244a147c414886d220a4ea436a85c910ed1c361f880bb01521c3425e4d87867e05b2387ce3507ea38aa386d0ef039a4adc3868d870e1d362e14d81c504ca362a6c8c0a9002e02326c5c743010e0f5438592070425361e0328ce319ba0fd466d470fa6a2164438792c91bc6018c6fb80b91b122164705470fa6a202e4032870f1bba18f48958d871c0a36261c08f4a9b0f018c0328df110b3089444a470f87e20fd42008e2b0c3e008400b936d02391c362fc81cd21de4adc223845508c2117c1f8939f27661c3405c80a910b20b74032870e90b3073487792b708aa11849d980b70042005c08a88590aee05ba42cc0d5026e361c42c8d9502f237426c3c0651b2205e46e6485980c601842008dc31bf238f46e9829b031a01e423d91ae8e1b164449b88590e1a008c498917290b3019489583810e1f383470284011c151c361b882c30e1a0d0414a470d9b16035405c806500c2015c011825710b2361c6c4870d1bba36d46f18ddf031a364c23d91b48e1b018c030803f010e1c34387873d0ede0b2c1128df71b6e364e0a0818d03813626031829b0532379a6c3c0d500ca018c03080571b22361c6c98d891b063a340c6822508f6467a6c5c0b90046096412b8dd71b0e096c6c553b5920e3c029d9c3f12761375e12e82651bad4ec69bf93aba7524db430b539f804a005c34683c8a6f7117c25e48b38aaa22ca466c8cd22b54d761138fe6a1df17e449e4f3d8cbe0be2797c82b1e431dcc7804edd80ca018c81c937b206d36a66d48415082e43c26d4d0ed083243ba0e6c1cd00ca36a476e8f2b082a3cb276ec065039a36a479783f1269e3cb42078f2100ca009400b90670aee0f149cb84611dba05e472d47f9845622320e6c3f1039a0fe4201906726fe3c9a0e6cdaf07ea369c1f8906726fd072e0e681cb0cd517e62c285f90c3a0fc405d80a900ca1fe42608e309c8b1ddc3a8823a8ff317e41f880bb015213043fc49578cf619d428a4831a6ba37e23fcc61d26ce02ec05c80631bea390429293ab12ae172432b8e448d570f5410945f99e7a17f430e939f080617e435588310ff2157c2c753af8b3a16d29d6c2a7251917e69cf84030bf218741f89367017602a40318023098241147a88ffd044e226a9cfd367273e14944ae539f8c3a0fc49cf53ab8a4a146c49793a98d4224aa9cfc0bb015201949d44f3d8c3a0fc405d80a900ca3cf49cf841927531304876539f87e202ec0548065098243ba79ec403080a18741f880bb0152130487d45f98c3a0fc405d80a9273e17e420284c11e794e9e3b982fc8bf318741f880bb015201949d345f58bf219d42fa53a789823caa856d3a70832100c85653a7a152101485d534f87e24d3a9acd35726b139f60c081771cf94e9609f8ed2a7431a4436a539d888218aa30ed3a10816105c20a939d07e24d9c30e53a385060b5a8ecc2ff054e476230ec065004a005c87890dd079224ac350861ca74316349ce80651c654e769ce939fa6ce0fc430f539d87fa0fec1ff8e46a7370d248c45399832646ba9cbc0b7004205ba9cac0b9016e0ddc1b6539390564e463b982f6a71f07bc88148af915e1aaa9c6cd851b0205e46cc4d85830205dc6c2538b83e618e42de53898026001471f5387807a01ac9c2c3b50f4e1bf2432c63910c94e0e1ff840b1e41368e6d483f31b4d23560308da29117235444553818df61ea41eb537f804a005c1e4537d821a13da79ac2e31e6937f61c78dfc9f8f01940318df11f8e08c4805537b80ca018c1fd84151be14de603280610a294dde10588e8a6eb08941138e0aa6e73e1417b5371a4c60b329b7c22b11294da605d80b700ca01849b4536d8d3e24aa9b5c06300c237dc09f8f529d9b018c030936b1b6e0524766536b80c6050c09e8d9c9257019403084d10a292356495820b11a94da628a84d90b0542567a59094a6cf4adc05d80b700ca01842c1869f09b214529b2c0611d9f38640a08db89b473b3c6d18061027236e2767c13f028a3b3a8f4d1e9042d4d8e010801702354d861a6882126bf0dd43d18852a6bb089470648b1817202a416e4861916221829adc7d522b54d660318deb200e08c47e253578456089c7ea5355a37e4d4e00983dea0df08ac8375351802e008c0fd534f817602a42604dc78d9a371a9a6c7010f5e0ffc1eb800700d54d2e31386290be14d2614d91bea68f1b9c1095345867e0cd29a1c38f07ea0f5a9a0c1c5267f0aa4109533d87b2028c10952fba5f61f1a99dd14907dd4ce624b83eea66b167c319532b8bc24c7a993c6530b3e17c2961c2b504e60b6a95ec45b23930e5c22245438a8605d28b6d18d2385454e29b8164a23b064c8e4508180b6066c8f8502781e2007408a4f958152029c1cb805100653d062a2912c9dbf0a8410b4ea5833204ba21dc43b1a191d7e121875f0f32192a73bce770c953a5e31186808b27164c95b84ae9cf339e4084810f138939e64c5810b16652536030815090c321b408788609163042c08488b09283018c10e8029018524ee41587fd0b6924de19e86d092631b848a949298cba197c75249238d221a923e0c44108d9114e3a087c108a51ffe8b587ff2102)) (q (ReplayFast.packedGroup 6 0x102c0a280cf00ca116c2a2832320fe437c368822b0b1611dc9468377218236f442e47f988ca02dc010818d02da0c6420a8145019e01943fc837708e643aa3fcc07700f24184842832f04564a34863446580ca008414d82a7054241ec982904a86ef02a400b808d04b206340728145019e00e403280570ff6492c8ea86fb23de01a496e889d04063814921904a85af05dc0a280cf00ca02a4031806100ae005c6838e7d1f1a3e8c7a28fb3011e063422d84651f6a1bc403c84731f364b7414d919a80470c943648599064a382416b81cd00ca39f416b86cd0d921b3c49281cd00460ddc30e888d113a0e0c71a437780ca05dc7db42d7924a019403183771b0e3aec748861d05ae1fe474f42d780c6019474886cd0d9e02e40548383111a0b5c113827d1d0938261928925039a0514080806500c2429c0a7861d10e5361e0c081cc86ef02dc0548021002e361c0464325817202dc03280611c1206340c5818f1ebe3d147b38e0d06ee0c941b54e0d9c1a4d3a704c3f1017602a470484c09c6b02e405493a2913b22740328fc7044e3f62704c925039a38f47048e349d1b03949354e359c1a24940e6873b2406051405c80b7015201940318021030239f4748816d25ba0cf419f8e349c7b161449281cd028a033c05c80b70152019401081c103020dc47048e7d02da383419f83251d5e0dcc71ac2d71d3d383603281cd124a38240c083f11c1a1c3475a840f1d7938360328cf322564ada704c177016e02a40108017011e118422c8e090bd205ba704c0651f66103c7dc492580ca07344928e329c0b02a400b8277011924be03b81c90dd1249649284e300ca13bc71183f126fd24960809067125907d64928525125d008e00b8023051207d26fcc06500c61a842fb483d85fe20f26fac6a10a3137c613280868de322c41c1c3831f7d129637884a49bcf1fcc2b84ddf86f622c26eec77b05f9375e20183f51c2107360e68dd38ace4ada6e7c6a71b9b461c17c4dbd817202dc370836c9b6b0344115829b1b231fec8d686fb000601a2200c401081a388a6c5c6e10b2d22060328db51102100c6b6c3ff2165220685485f9882a429a2c8c59121ba10648704591881e1044878438187f2101420190e8864735b42058d6483ff100c1ff840521f507360e690ef03fe164419185f90b320fc41fc84031b9e16440308021002e0e0438686d11102055408a4d898042005c08a4881817236221c0cdcf017602e405490a51e960e0425e45f983fe073487785910b32073487781ff0646362c20183f900c601842fc90a51ee240cc6de80cf027e0634115829b251a4e5486246ab839246fa2fcc1cd21de07fc19184031b16018c03080230bf23d6c7a98f5104560a6c7a686ab1b2239bc13288808d57018420180631ea6071406780b700ae008400b833f023e04547a4813700ea062c93286fb23761aac3fd45f9839a07fc19184030bf20fc405b8063004a005c0118dcd201e3d44067813f031a3f7c93286fb0e02482c39e81c106e2374c19f811f1f3e0f1c0bc84611d45374e031900f1b220d0c751831902f23e7c194904f0542487a6e6c1cd03fe0c8c20185f900c6008c0688dcd26d63d440c68fcd007608c403487010e7a07041b883732052374c19f83251b223e440bc8e949ba702e405b83648b7b18e40f982fd1f0a16f26e6d36f03fd362e1f883f90806373c2c88dcd1b15373e9cf8d669b9b0fc405d80a90da218f425e4d8b880610141fc83ff07e243ec9d890e28647073487781ff0b220c8c2cc48a58542473a191c1ff00c201941918f75039a04fc0678063207217e401188a524ca3d447fb48a580c201947ba818d027e033c05c80b70e021cf40e083711e9642241b9836d21950c8e0e681ff07e201940308323215a05549d593628e1b02ec054937a88c7089c75f432383fe103c87781cd0b2217e41f880bb017202a403284bd0e1a35941918dcf1e960e061c0911105b50c8e03280611eda063409f80cf1aca018c81780a9017612f441e822b05fe4304191837106ee0704368873b08c6480c4698eb4864701946b280a9017612f405c80b706ca4b24032833f06463644452905d04ba3ad2386c0a907e202ec25e844721de07340ff859100464e7c7a8845f08c21c3444a889d858608ac7e3470d8da202dc032806300c2008400b870d126e0ddc1c0811f022a41ec8058f571d3e3f647cd813705fe033c01b822722351c36032806300c222c48058f571d3e3f640a180cf24ca1bf4384883504b209840bc904b06860ca47cd459181720194370870d113622742c88f4b2115227603288b1210e1054844489b8dc202e41ff840310b21644458909290b3425487c470d87e202ec054806300c2015c01180d10e1a0ffc1fc840310b208ac42d90e721f23dec7a884bd2002111c230803b031a362c762485b8dc202e405b80610b223de441e82ff06da435a42cd0470b224112386c0650e1a42a485584150b22429a386c6dd0dc20c3a0ffd0ef039a0194011870d03fe3b747a88ddd0b321b8445888591c0907fe011889b1c8211d47a88de30b32018c6fb81c500c2370405c80b70dc222c470580d7044a07fc1b68e2083ff0a6c0c6805705fe0dcc108885b03fd226e032884900c6018401183fb1bea36fc7a88de10b321b8436e88b11c120504112889d1136035402b8691244a) (q (ReplayFast.packedGroup 6 0x1adc7d94f3d902a1bb4415916b1e7a1a9a81cc69f0a1d40de8b582fca0671dc417b502fa74e20aa814c03305e6207e26e868083ff07fc40f500b868a36da800c0d924fd3fde00f81fa9feb1a2c8c04847908e1aa2797cf2f22013f4e171810f1b9a44027e3c82d24493efe0878c949f6f1a0c3438b369f6b45ac7804fb3902a20ac9124fa38d6e205441589229f3720ac3524f8d884217ec30c4f7b81de04727bcc1bb18693cfe91f86d69e733ce42c58f3e9eeb13cc33482f89ee71aec7e94f718d6e1a447d84f6d8d221a545784f678a36147458f4f638d3247e21aec1a706b9360e0698d82839b17fc0e64dc78d96371a7afc0d326993d5e06c82d09ea701749884e9988ee4c1a71dc0d31c7538de0cd8e369be3066474c46f381a61bca42cc63f10b124be01f8df08b2301744974381870216427a2c19722a53b7e2419314989717fc6254edd81be4c022a9c553207d090615182409d8b035c8af4ebf81aa457275ec47b22a915d60ce857486d31a0c1b441db83b6087a4a1c053128521ce0d188729d77068c0a74eb5857a4a42757c34d10413a7e0d4921c906b031c41a45438346150a42ac5d510a93a4636e93369d0b0c2c996479583461e523aac2b50ea939f62e48d8e9c7b01d403b8fba9c6b126415c80c28e671ccc17c4e2d83a2470a712c60303d618e48c74e21855e0882706c02d003607ea705d299000200349704e0981da006c0178e05a0ce0f226efc1d1043d375e00683d69ba74b643164dcb827e4eb26dfc0d11b1d36f68d3806a9b770e3c1ed4db981ba024a6d4c25b2599363e9c493469b1b12646c3c1a90b0536160e48ede9893013c08e484981be16520ffc1ff1091207e0ff8e43103e391a0ffc1ff1b51311662492f51889150e07e85429b0710542c684a69a0f07141538210928709b4926493b89a6152a492c1a3023d227634083990b47168c019489b86de0db419e8338911b176499c48818bb60882439c4910a8a160a438c0f52425217631e85a5087e18aa3a3c0ed0e8d216e35085f090b3094414648558cea19bc33d918d055e0872421d25902c91fe6026808c8dcb01d40758193236d0c968f583d6841b18dc2da41cd8d26167449d86a6804b172499f402380c2018c0128023039a0c942018f5307e20ffc7bc83f91ee208347ad822b020205440a2885e864b01841f88dc107f60fd46df8dbb064a06046c144f18aaa131c27843238daa441c35442d78202419a0a7c54502dd04ee0c687f880af490c3ae9320804b015c011802507fe100c09d8063208a374c87c859900460ffc201885b113504ee02b81cd004a04ec01183f908060394080806102a2374c0a790670aee21b443884c70aaa13c43e687e102ee14f20fac18102ee3a020a7c3f10046100c1fc81cd0202439c19183251b16008c1ff81cd0072100c05c8063208e3b1487a885900e60e4c96e86fb0dca4d44800405787e202ec05484c1039a009401183ff07f2100c08083f121c64dfc03080650a2e02ec05b81f4804b07340808057004a053a0fad08d0b05009602b8025039a04f40fa82d70e1b1b742cc42d7820201840a8887c83eb015c0e6813d0202018428f906702a221b2012c1cd00ae0094011414fa0ce4d9c0fa851b0a3e250a012c13d01ca04041f8806500c2054428b82d70aee1c340c692010e521ecc012814e8e1b0c949cb8d8485af21cc9b3852510f9053e1fa83f1017602e40318def029e21dc2e486571c59053e05d80a90b7e0f7c25e83930302389422c8d8e804b0184032851707ea0fc405b8025002e0f5443b93a90d4214540bb87950792372a02bc1cd004604041f880610e1a054402b847507aa11ec72088771c724ea4191886d1c520e9c435818108b2365202bc70d039a0404030815110aa018c6fb814f0046015c17f8e2110860734080806102a2390416b88731b7a1662421c18d00c637dc0728e871c160a6c3fcc0d52359015e42a818d00c637dc07283f1017202a402b88430e421fe48ea80d7019203547208d951c160c94714838f008a24bc6ff827105b51fe60318df705360a9c7058ddf1c411c3609c81cc829f07340a7870d027604f470c470d804601846dc84031ec9053e440814f00461c346eb8e188e1b07340a783f1064a06046c64325817602a4965414f819e008c1ff8063029e0c9480d926526a23f9a192c02307f2100c85281cd0072053c03483f1041a4d449ac420d8e1a4e7c05d80b901523d2c260893105b5053e19286fb239a1bf40e680390046100c08083f100c6018402b814f10aa1fe47b2901d0646210c0c680e5216211ec1c9820c8ff3073403086fb239a008c1ff8f630c3b0634232c0e52401083610686e886ef066c900420d841a1fea192c02307f2100c8524323804a005c22a9121211a0f1216bc5850c39008e1928925039a051406780b70152019403180610042005c0c08177004640dc7b98ebb1f6e0634046816d04b20c6416b923504e23fd48319265038a0a8491842d7804202dc0b6831900c201947b98063206e421c23292dd04564a3437d90c924164c149179062804724940328061082a3dd41928edd039a249420582d7082a06040328ebd00460c9449281cd0152005c047808d0c820ddc44083f106464e7c378432380ca0c8c37843778ff211940548017011e023432080b7004205bc0c6816d0632) (ReplayFast.packedGroup 6 0xe223aac62d0eaa17eaa37cdd11f123ebc7c88f49044e4eb2a36c07d0102153a1fbc3811c520fdc723546b8a2a512c28954698cee19e407f54678bd61a024c8c34913215126a248c388deb0d3437a504b8692412c88154658aee3fcaa31c2e528b951862bb859697cb1ae435d8be4a093197c8bd481f8d42207a7e8c07d00fe0ce2131d04904c63f4282ad05520ea097475654578102515aa2fc1a9066951761a4831ea8b70ab4159862ca8b3067c07a8134a8af0e5c0194fa38d063e8a9d2d453274a36baa2aca4704163202a29c139028a37021d0c3a10889514670c9075045640727dbc6891f6d4da69b492b6a89f0aec10e544d86e63e7aa25c49507dd41a634c9068a8932fec1a38bb887ef0fdc719543781d604ea8fad1af23ea41a2456c691115a40d25bdd43716f54d5e01c806a9c0338046ed93571f89511e0f48238a88b07a488154438352145a944d0751fd2096c82a4fb18d064f1c7d85107809a4a22700d4431c01221e01188869b6b1a4488343238d220c8a5e4c05d1b692dee5e4835316f5510e11882251bd541de70d907704564082a20c5671f8d3dce3448f72a87f14745af5435a11250d436b543d868e269a700d00726ae3802a1dc2f50731382e02f8e0aa8732efc1a98b70a86f0d34a1ac34916d550ce3c0884ca86303c40798680a8435084803822f1c0150be881834920fd50b617282e316c550ae45e9224a7bf4f7c8445429841645a2a13c34916d150965db834717f1508e34080f70a29508611682371bd5507e1058adc9f8f3f1c9d04ff986c23fe2555c63f126125ee0f9936292f318344fb452b8a56147c29189788a572aac295897aa83b1b64a0dc5670b2d506635085f2a82f117c68454158a2a3ae428754138d221a545db54118bfe2d4a9d8c1f32761503e05680ab06d918063008cc6a81b182c3068a32a817159c757540987d210aaa03c691195150161a68374a8071834517540195ae07cc5ab53ff8dc216628c5c69d0dba462a9fec6dd11c94fee25a84ad01854fe628e8c8aa7ef0b8c27d93f58202450a9b9d3730b6d168e35086810b4316842d153f38cd214f2423c691108d4fc63068a6ea7df0fa421253ed81b2128a42dc67d10b54fae3f093caa7d3183450740578532015a9f3c5ff0c1a29729f2c7d509e94f569ea8770a7c70ebc1d58c3a8beb0fa42fa523183e648c2949c04f252548c69188a82a7c33abc9efd179235d40de34486d90cbe450a134c1f3206e09a24b6c1eb12d912ce10585cc895712ac259428f80ca0a3a9eec3a31a1148ce9198512a7b70af48b651078d52441c36b53d9817e12fa9ebc02312213dc63418f70a7ab1f8429e51518672454419a48e18d4223829e9c3e908594f461719142a5b3148c96c53cf87d2216a9e6c2e306094f2e263881c9e6f131c79b4f6789e22cf258fc2e30d2a0c0a58dc2c706e92c6658c8b1f1692146c59b4b1996363d9c2928b1896372c6c28f8b30919f01ec04080a7016a233a434c02310d14f269df8332a78f1a445d9c6950d262eca9e2ca090c222c729e1c335066e01fc9df53c180fa01fc19b53bf85e20bcc01953bd86e63f7a8a1c68922854eee19986250d014ee67ac84c0a59708fc96550ab898a19a4855535fa6be1b5a9dbc1e905ed42ae85584fca06f40dc3b053b383d246ba87ac69521e9227601982f111394ec69129391a23220ac3339390a6e7197c9b953ab9f0a463a98ac63926294e8e0f981ef13e54c560f99314a73f07cc0f789f8a72f036c0464b3b8abe156459d53958d063ec29c9d01b0456385a511c60b14454dfe33e83328e670b8c0848733030d4dee26984f9211a4dbe1cb936b80a20f1a9b3c1011e014d960f48a5aa6c73e4c17e534f8abe4d3a9acc10121194d3e2b28c5ea69b040427d4c658abe159463253478abe1594592533f8aca2c9a98ac68921a14c46163911ea60f1a2440a4c7583e64962491c5590abe31d237ac6f50d4d130e26189229e6b0d3479a508ba116143a979c639102927ae0f981ef13d54b763f887b092d3043c4b45071875e41c296cc10d207d4b2e0ac8336a53314745cf519f8ac6467a93fc10b131d49ae0b7836d066d49660f48a489cf739ec27b523183de27ea90dc59d0d26486a917c2e30d3619aa8c2c345230947e67c282fca3b31adc34890f48a8f151c34050eba1d644028e7c6a107d2143a888c693222146d60f991af85c60bda6eecddd0d85467e8c38cb2a1a3434436151878a3a4606087903e98a3158c2af856518a145ce025808e9007200c402877b0fa6457417d515f8a3a40fe494903ea2bb19a427a51538d26181c9da4ee39dc605e4733511b83de463a888c5ff0d4d43e631b81cca1eb1a247d85091a12213da878c333034205ba877d1450b6d43ae1719392a1cf022c14850e18d421a0286fd15b05f20b8c5b24a618c22181453050d78c162c72865c0bf06d9432632e917aa18f1ffc37650c186823fd2858c0ef022942b63418685169d244e011891291f3008c47c50ab82020be284ac2e305f512ce25980c2a1271a2c36e86d0a11719ec2f850898d320d3436b50878d42143a842c6a10bf53cfe79f8daaa0ff45dc6d5507b8d763e963448fa4a0c7456c8c392249f8f3f1c426506185c64bcc780505d9e02412e8bc86d6a08f067c822c0f502dd40fe3548f7590561dcc3e78f749f67))))) (q (q (q (ReplayFast.packedGroup 6 0x1aaab3d55b02020544a9f868b02ae0c3c36285970a12166424581a70b0a018409b953707e254d49bc852d0fba1c042c98ce500723e36067806a8b2719bc36686c50d1618642c98389252a0acc84245938cde19b4345859305763e32ab2c68b0c3d558e2c68d22aac31ea43eb555f830233daaaec1ef1579556e0a3898d0d1a043c4e45559a5565252a92c6392a49555e1e7850eaa831b14aa080c28b271b1438f82bf0b25550e6b480532a8555560e2829b0425554e955806e8e7f1f7c39f4d758b1216346ba555188b60f2aa9dc42b085a54ecaa7c4611ea9553620e84211ad12d3e3458b4eaa97339420f8cdaaa93034ca4055478d8a55162be8596aa871a348f94bdd8d161a345ca8c9906a62f72aa0c57b0b254de69bc86c50b2e16642be84ae996752a4659553f8ce61b34a9f53798cda19c49bc553f9fa20d42a9ec10f140d54dea9b868b021e47425a7c10f169d54ee06e842caa731a2ca7e55378d1a54dc645868b0d1a183464a55378d1a2932a9ac6c5096e16628cec0d9233954cea0c908507d2187aa98c6990d6e0d4c8c9552f8c7e54b62cf862ca88f07bca1544b38d3612ca914d229288d4eee1988795277554ae0778ebaaa53158c8a155278a9e24942a4552583e64dcaa91d0110bf5517e1269158a633007498c409580920252808c2bb22d923de0f79372918f0d4c34a8607118e23dc9124fe18932124470f4fcf8346517a6f2c4d90741231e10588c690633f3c4188de49f9f3f3c11582271fc13f3e7e7823120210b9e17382f89ea307447a85263a9ba08c493153b18d2218e49d8552189a652e2a8fc68d0da154762b493a0aa37134483384f900a23da2a8cd0672a2f014427c551586a60bac18e45478a8e0ce2a89c63f04a20cdc199867d01f63aec3185511800e034c03687050f9611e46c150d588b2012486a40f381de03cc2a54e73830205dc7394e7d890639f29c2c03d072211349c2950f818e01b2a86c69b041652223c3d0ff068e1e1aa85c6870ac62052675c177030233aaa83d5071c9d542673081791dc1541e0bc8ed6a9fb5404a7e8a6caa0b299450581f313f1540e0f481eb169d5406a7f950114c529c65388ae903d22a42538c1ef03d629c2a80c5ff14d10eee1a983baa9ff181c3068cbea9fb330c3018cc6a9f7183c66145398a72030aa6ec03b29b953e611b80709ecb00ec035476d8e7a1db2767cecf029604fc7b254f7845651faa7ac02d022953cea188114a9e345047a854ef829a3ae2a76c1e104ad53ae2488545239153a60d0832f0379539e29a816ea9cb097414c82caa4c7498c1654db39b66374409f8f48a3670a748d954e38baa1a02a70d18d28dd537e2cf8680a9bb08c403454db8e021f7429654d9872611ec1ec54d7806e01aa6d9c14b028236caa6ac0ab017e12f2a69c1f71b35532e00d94caa9a30bac18f54cf834605b2a66c76f1d7d40de35b9036a33b0a7c8ce8f56a3bf071c12d91dea99700bc1e3543b806200bca1d523d831a48f409354c985320b42a63c1c50425531631f9092a987076415a91c29e2b526c11080f91e2953067bb83d9001b003400991be93af275c61481b51361275e0dd81b313ad52fe1599287225d3c361fd8f0ca5bb4b7432554bd80b6017418354bb860e52c402d8d40a97311042a75391857a08829b9d3910cb64dca9c8d3910d4d52de087903f8ac640fa9b8c0d126e201b2a5ac473094507f602981fca9671b7440d54b186060c1c0cc9200a95f10c432194ad847e18baa55c67f0cf2144a7fac63d1fe952a65f38353173d529e26e8514a94b1a0c2b28fb2a94747f418f54a180a6515aa4fc6dd0d5d45c68b8853ca3eb1a648fa4dbf853636fa45ac699116a2082a4ec64105b100561c88047002949ee02c927aa937463410f54998bc23b0a232c19b08c94d0e2409342a92f01fc15a80c2a92b11ec1c983d6a92303d475d5475833604ba82bc0dd090e1164047801f08893c86068806c9b9b1c0403549678b3e3f924acd057063d253e0678e0a927b4624490cf21109524768bc915a92330d1c47149138aba2052487c483038a475a476c4310c55239e0878f0090eb43e443a48e385ca0c7a468c52928e9231e175830281771a7ca4880bb118e1a7c47682e3127a259c35b89131eb2419c49081010aba253c31b9142817752443508677127a230c01180bb12b2239c48786b71eb224742ae89450c6e4fda05dd4911186008c48880bb016e3d6495b90670b06040489d83a311a20b8c47189191b9a4442471d0f91291234646890f911c545168a2820ca923524443c949380c2008400b811d02a1524649e949100c2008400b81370a52046c9d254918d3e2572a47c6bb05ca19aaa46c7730d760b94855866aa91737ac2e48e12a9130bac1a38302a90f0cfc7e45485826e0c4aa41cfe504a24dfa7f2c63f1fc93d7e23a8f5e9eaf0a7c7ab461d82721872491c5631245216619f8858925f032c49747c18c7a1f0276ec4211db92f9635b8be4a15b1a2485652238d06488a764c0791d91475602d91d4879b1b841e651d78b92475c0125481881600f4035547f8e921c04a3ec069000a084a970c13f1ebe0ffc8a5883f0022000c97052f38d0a4bca848c68721214cbe342932ea8f70b5416980c2a8f3155c3765477821e456a1e2c051078951d608488fea8e715a4410547184da) (ReplayFast.packedGroup 6 0xffc871558187e60fe4720557f8c7218dc55b54498a4614a463f4c31975e30c41a38bf2a87b50f45bb8353178950f61a6834916c926c628085072319266e4c8943d136126464c8899aa87f2deca245101a2022eba5bacb7b16ea0d245b1834d287d2dd6a1c851d16ea0d4c5e14de9983230a428e8c38982f0cfc6f44a29982e043c58a49cb9452272aabec50d0d014b8e9718f249e6355f4798844d1cbd55f622884491cb955ee18d8248a5f7034c97d94b4aaf3452c00a557788ea16341fd84a699f334942bf8cf8aaeb0634096557380a60f2a451c0c7114555c6024811caaa301343469550aadf1f143dc8434aadb014408e5551872e5542a5ac449296955a6154822f0e25559e0698415094e49bc03555638afe35e2a10cce30afe333a93fc223264a0a4a83bc48523313f0e345830f1ab9376e152864c845308a47f59021044e386a114cfc3045e08a46ed4fc39f8a08d46f54de9a2b206841994993a84241da4c8c991132528a6087927e92df28a44b74b6386920d345b14a29836a06cc514496f92e206ec4b74dd581f605b2418c8311bd23f0c6ea88311bd23f0c6ec555f972e2f7c1a38c1893ff27fc4f58a2a9bd320c41198235045237a26eac22d1ba907f61e4803103f9557600e803107914576087915d228523be26890e091332264477555b810201fc03e833b0cfe153aa94c10f2a515426263810b09e545be880916f21fd49ae0fa950892c31a448c948ef92c202d4059808100fe17f4477881b0d8e195c3174f9d861a4432477c8ef016a1a74aad80b301620204013807f005201f42fe86af1f3a1b2496792d124d6470c1a891390be523be2fe88ee9f3b1a7405a80b3010201fc35786c71f39556e2fe94b312c14cd631f89149ebb020403f93349dab04fc7ae4e759cea3b527e1c22f046e08d47e1455188f61542aa1d1eb292905760ad815d236d40ee05a80b3010201fc81d553f8b7e0f7aa9ec07f00fa54de19e83369c8b391417d502f8c1a07bc8179224aa6b157c2b18bd6a8ab00bc26f93c38a9e533c2a453a38abe30429b2c33f04e20ac419c81a101854c3e36088f78c1a23da5eac5590ac62f5260dc55f0ab2306a87cc03302d64f0a822c251067e21647e8c29301b6023a7e4c3310d013ca611188550c59371e2af88149aeb1a346a392e51a9131d66728c751aed348e249930e9a1f492441a4ceb87fe102caa18d7098eb0ffc6b84bdda8222d32505c6730d9a00a403f801900f63f446e380a491bb034c0688d4c8b271a5448391ae8aff556ca9b81010d8a1a2c346815702a2018446e84ef0afe33ac2cb81a7061e54fc28485932aca35a41e18bdd2abd164e36285990b2e122c1f89535095e282c14b82af0b260acc6728d711a7235fc0678c7499d723749b28ceb0a3a2d1a675c68b26ca2d5a58cca07168607ac53c457fa6ca2374277955b026e54dc345868d0afe07dc6688d271a3a00e40678ceb16320fc420f842300d6347c69186fb0e0a163423a87a90f962d245a183dd21f23c32675c6c50b32108cab2457f91ba13bcaad810102a201840ab95370d8a1a2c187953f0afe16642cb848b034e51ec28486c50b2e069c030868d141655946b48d27141f014c79483c894171b143668a0f071115feaad868b26ca23743468b191aea2d1c08081512a7e1a2c0ab830f09de018433686cd0d8a1b2c338851d026204cc2878a0b19d641142bf947b07123e5c1484a0b8d16282ca9d93a31a1e347491a804b03f6351c0e88fc89a1f108c33786cb02ee16346878d231d76494431853a399b616342118ce09aeb4d94aad810102a22374a9b84ef0d161a3458c954d1aea2b9c5a4869516860f3ca9f8157061e018409086cd0d8a54f409983e507d251ec5a28389041616741a293798b9e55bc1804d758a1235d29b2c10f11b93f261158d2e991b4e8c9b28ac698eb089c73e4bdd8d8a1a2c2cc88e508c2187c6b44a4f8cce0bda507c6c50b2e166424583f12a6a4de438f82970b260aec6728d711a7235fc6a880cf045639f2493c1ef104d2376a9b866d0d161a34338956911ba249c5ca850f0ace283c1a28db7172d283e3468a0f17221a2c5ca86730d9a2e5ca2393b116be3f2454549278d1a2b8a46ed5372ace55a4337866d0ce61b34345868d0d9619c446e8b370a1e1a542b386a7105244144938b3923120d4c7e38af70c865152493c68d0d162cdc1a28db716712376aad810102a2055ca9b95672ad2237449386710cda143c2b3868b0d1a293c64681ef02660b8ca9f830f00c204845ee8345116a32625eec6710cda143c2b3868b0d1a19bc33986cd0d8a1b2c1c48c75193222d45ee9455866a21cc3154c7589320acca3d92b103ee558a493c2e32ab604040a8953f0d16055c18795372ad20184090866f0cda1b3436286cb0ce21a54353882b10521dcc3be8305068a0e248d781330a1e249ca3d8491093218aa493c9270d1a55744f84abb8d161862493c68d18e9237603081210cde19b436686c50d161a343388927190a31fc59881330a1e0c3c5c782e30d2a23741838305040251541a2908507121264a3d9525157555a6ab395370d1a55a4ab68c82aadf1bdc408556d9aea1a2c2c48d7d2ad7108430f5569aab604042848150aacf556c08081510d8a165c2c2868b0a12559c30f955b026e54dc6728d710072033c20194dba9b6)) (q (ReplayFast.packedGroup 6 0x1dbc8e194c3038607447288e4d1b52090493b8e52a0ef02f401d95988357086c72481ab1cce36048cc9076abd3178410e41ab817a06ac8e155e7a43239220d5cd811c9204fc0d58e60a88711dc93d49e99ca23934729828b04b627a2974d2392401086eaf2821aa4330504730471b8906399a10dc0bd0442086c7328d8100b206242df85db0bc2399c72d8483243239240d2819f034e395c7258e6305561b4c03a80cf0e3548666c080ab017a470c0e88e4d0462394c16e8d811caa08c4729837b25d1086e10d8d8084bf0694a2141ab9b0206240e88e4d0076579c0d58e57034a06847249239019e48620d5c1d91ca20a8c1a28d8103a2579c03b8e4d007601640c480cf00d2471c38087030e7a1dbc6d48e532bd2097c7318e65034e06ac72455e9831216242408e5b038217b41b894beabcf393411a82311cca097c72955e5a3323602af1d1c31c9d57863f787aea333052c7305077817a470ca6181d11ca2393403b82a5233241dc6c05199a98639441528077017a470c0e88e4d044236040d591991cca120c2f08e5aa5d306ac7328d81019e395c0c480bd00b238b4a6182211c9a39442f085db1cb6399c24195b324063e5c7b2425f815602f42ed900505ba088c1a0825e8357360405e95e325d206ac7338d81019e395c0c480bd00b24654726803b2722470ca6180690bda070c72886fb2406396c15195b32416120473181a32af6392a8f2d1e51c954ba60d58e67017a394c49ccd81046e395c1b9829d019e38b4726803b24c6096c72887570446396c2df8627127239720d5cd81019e395c05e81ab1ca608dc75f876b1c5a480ca6e8e4c8357360406781ab1c96068c97480bd2bc2578e11a9598abc3398c24291951c9a4664aefd4c300ee3942aeec26d05b506ae97481891b0201d40d58e5b0b82120c20286eb0437086c11a81d11c9906ae0908159035633a44d8821aa5d302f41528e5103b2470a703c0651132030c941829705760ac47288e4f1ca6072497482130e9a1e64703456d855208bc23884950912123c3278e631cbe397420b80d32b1a15b425355538b821014aa983dca0ef06a483b8e629b270a9473382991ca638ec6c955a9ab5216fc9c855a98132577472991952b523932aeec2992bb1576e2df927cabb3530c72855d7aaee1f2c39455d5ab4a08d4ae9d1951c99574623995cf872210d2ae6c74d0f6636eaac4c3f108220fbc1ca8e58a5d322642e285c31cb64ba473348199cce11e406c85bf052e03041f488191c92016c0cc95cb1c9e0ad472895892641572e0cc805b05fe47a48f691d3240e003c10b51e98012002c8f455c9857655a4727481987d62062ae3ce67018202b423c8483090a397c72d8e6307d60fa42cf8dd30aee1302a63c227298d27b6145825b046227b2ac7d5bd038138ee6c085ed1cb6176c73280c50076101411a806d0df61c0c71d876f1ca60b3614c825b059938ee06f8e5f1c7611d423c8e5b0bda399a71dc0df1cbe00ec2df958f1c76396aac7c0c500b201dc2f68e67054a46643fd8e490322563aae1c1c70542089c10955c181be397c23a84772b1e396a6c9cd8101be397c06280ad2b82393c6c995c30439364e0628d8101be397cae08e4f015a571c72d8d930439571e6c080df1cbe03149704d93818a360406f8e5f006204fc0c68059015e0fbc1f88e611eca163438092030e7a56cc6c995c59cae0dc4a0755c399d211d423b8e5b1362398aae0c077027e0634150822723324eb423b84791caa395c7318e672b7f0dec74f55bd826e04fcaddc1351c9156e673081510b1a14247318477032215ca951c29904b6498c9519242a26311dc89855b7801e084aadac18f053a1feaad9c077054647b2950c29b0542394c9508e50ab6312642498e631cba01e40c891ed23d65684a4a55af9ca608c406c829f04460b34ad6c25b1ca156ae0ec81d1067e097aad4c235007624e2ad3c37b1ca95696069806cab47036425355a187f63982acfd5691c9e074440b91eb2b3a16fc10f559d87fe566e24183dcab3338b4726475f854a1d7a355c0770d5540c672890311c95565e07a9304ab2b01dc03c8e511cba121c941559384563602ab4c5c909060364730957707f6561c3e3520981b20aa4115881387fe39f2324c22504b620ba309c3450b8608b414d8e070c92121473181a90c2600140e48e51056e360403687030ede48241b646138b8608b414d82131b021d348dd88130df6184ca7c814b108d22ee2e188bb2ad15646724958f8a12398a45dc001001622eaac6c07908e61c4a946ce4925be4a32ac5c75b1ca94b761188e4c87fb0a7c2e083fd08ea4b741ee55898fe2192aac3d1eb07b9475e6c08f97880639823adc189031606440c78e4b1cc6395c281850b19d21d6c8088e4e9be70c64921475b8a123e5c7288e5b28b236047308403026e140c285807d00c233a46f98e67057e1c7c1b7832d0eb61a026f9d1d71dbe001c6f951d7890617240e480770552018402e8ce923ae0f64115822723d61ecc7298e4d0e0a033c8f69587026e37f40358e59006a062c0c8818f1c96398c72b807d01ea142c281837b228248ec1cc8032ab0f5164ac2c18b1c952066155847907de14242df8e631cc21b4c0ce864f1d321fbc40c45d78b920e3c24183de8ba3175c2e85583883e22329dbcb1b23fe4edaac0d5811c52) (q (ReplayFast.packedGroup 6 0x38c18c832f1c9614dc7a287310f7e10e2950c2a91cce027424692a0a64b0fc42c384770f96568a75bd0f31b0210542c3847701ae57f47298eb71cca107c72c948110e21bec38287eb0f9615c48be8535088e44b275bc0d71d6e3d940388e4d045e4c947274eb788ee035c75b55fd891e360420a858708ee035cafe8e591d863994a7c926f2b4557f6afe8d8090e3066c0cb819d1c92392c72b95fd026e21c2afec03d2bf7161c23b9566a73301642c3847701ae1fec3e1917d2732111c89685352575077667489b11cc6077473085871cce076472882a500ee11e406b80312bf60fbca4c83f11cb2360402c956f24f213648c6850d1c924b7c0cd919b290155be23c849d1cba3cc49cc83912add57ee2478632a2630644898456d8b860aa411782130e9a1f2c3cc856cabf311e4241847f1cbe396c72e8081108157de06b81ab835601aaaf6c479055647b2af5c05d1ca201dc37d87fb1caa579672b81990eb63922aedc6fb0f521bf41f88e870842108c72b8e5b1cb20a9c1c794431ca207242c880e32bb60acc73384830b920f62aedd4431ca23a1c72b86fb241602742b582592486090418c95d782da392aa21c2ad288555ee1158f20aaeb1f1c76255238942111c974912ca733035c24e8e5d1e6211cc25052e98a6a15c290bc2b3242d48f61c7848307ea16fc1ec87b30e0a479601e8855819e052c03547178322120c152807710aa1c5c2e48dca8e2f01dc152848300be035c38b485580be035c38e87b32bb50d5615782db04b2190c42a8475079e33a424887391cba4a043d587b123de1ee43f891e50bbe530c72882a51d7a1bcc328824506320d540b18e571c96150ca9151e5844608748d4ce5103863d4e15282428e7316fc39c8dcb9c42393a39cc5bf0b9246c4733435fa346361204ecd81013a0d7c72f81ab882a39820d2d4811cb1027673081ab1c9e0d7c72f809d08ee398c0d48e57034e392417f81a32472035c2c681411b9648f204ec35f1cbe062404e8e57034a06840d48e492472398c90c92010e52086e3e58ec4813b0d7c72f80d7043602740d58e4f00ba062415392b50e7a1ce472481a71cc6162c6e595e50381372e05580bd06e20dcc16e8e528e7306ac727835f1cbe035c15395ca813b0d7c72f80d70356393c03a809d1c96067c0d08e492b96395a10dcd810e7206ac72782a7041e082472b8f532bee086a39cc5bf0e72396c0d58e4f017e39848cc91a91cb23b0c732822f1b960004af551a9a3320d7c72f81ab1c9e01740c4803d290257ac37d820b239a1fec03a80091c96049c0cf8e489b7b01dc03c8e510c4e39723cbc03d1cb11ce63cb87389a0f0fcc768473986be397c39c8e49034e398c2c58e610b2a57941fd813313651e5e1af8e5f08ea1ce4724819f1c9601d40c481ab1c9e017406b81a51cae0a9c8f691eb017e02f41f883dd1dbe16fc32b8e668e7339841af8e5f01ae575c39c435f86be360239cc1410356393caba91e52af517ce2408d071cb50d7e1af8e57034a068472492390be61cde8a5883e8be717cc732835f1cae06a47318f53034a39240d09239019e1cdc39c8e5b1a0e392c03a81ab1c9e01740c4870124ca39343cb92b49a0f121423e8e67235239723cbc1ab1c9e02f4150829b2bf11ce61af8e570342392c03a80cf0352398c0d28e4924723d4c0d58e4f031202f4240837717924e648a58e5305421c0472892652886393239bc3f10846396401e8dbd06ed0d7e2f98e650356393c0c480bd054e0d7c724819f034e392c7318075019e466439c8e531a0e4ba439b8796a5d306ac727805d03124c4c3fd8e5d090a12047338e5b084246a61ce888c9a0f0dc47a54739a3320d7c72480cf034e398c0d58e4f031208ac1b987390f2f07042c48e608e730d7c72480cf033e392c03a81a71cc606ac72782a700ba062439c873723de1fecaf692e91ccd0d7e8cc81ab1c9e0bfc0c4812d0356393c17f82a7031202fc05e872722961e5c8d18d07044e08ac7268e530ad63d2c13683711ca20d7c0678077039236148d485bf225e399a683c1ab1c9e0bfc0c480bd275a341c89b80d11c9a57e67288e53288709b42b545f3819e510c0d58e4f045e06242f98e5b0b8a1014a6082a71cae3d4c8f295f7a34e01c22f9d1990be53d4e0d292de8be717cc72e8079288639846e5c1ab1c9e08bc6e58e63083201c437d9203239a3d4c8f28e568be706ac727822f288606242f983f1083a396401e95f31cce57ac15095f58c4e3942af5d1990356393c02e8189238e01d4725819f034257aaaf9c22f055222ea2f9c39d0356393c11785fd017e43cc8a785bf2be6396401e841100da1bec8dd88a51ca2167c31385f2abe702fc05595f0a88706ac727822f017e02ac04d8dcb1cc611f472e944307e2104472c95f188aa12f2a21d5ed1cce026ca2186fb2bdf46640384dcb8356393c0c481a7035239246e58e56abdb026c05181ab1c9e06242428e63034e06a4af5d28d1cad55ee17f8e56a8874734905809b0356393c0c494431cae4ba473181a71b963922a21c1a50342392491c883ea5d3026c05181ab1c9e062423e8e5d251a067c72586271ca20724abd5277882e510a8f2c189034a06849748e48a0ef0a7c168421b834a06848f28e48835736048cc90770356033c0cf8e4b034a395c10d80ab017a01a437d87032416) (ReplayFast.packedGroup 6 0x107c96f81a51cbd179e2f3806c8bdf08acabd85e7800a08422efc0f91c9206342ef412b81f2392407192df0255177e07c8e4901c604ba1adc0f91c92016c07f80e3005e0d6c15982af05620ab47338e4f1cae39440cc807723c647b406b8e5f0bbe108473285c31b0a468c3938d8125be1c8a2efc3ef0b7e3a941b2c7251b090d6e07c8e4901fe038c0178021004e027467480c31082031472f8d81027e063409391d5229601d400087011c9601ac07d80fd07e2105c2ee8e6482cb0594729835b06ca393a1ead5f92522399a1b2c2af0bc90d6e07c8e4905fe07240cc80ff01c6478c3ac824886773ad4733416582ca392c07e80fb19d20cec72785e707a90cee07c8e49033203fc07181c905fe478c3ac879324860d6c16391370e92452c752416581c603e472481990676059407f853506ca393c17f81c90e9644721b2c0ff01f239240cc805b047e05641b293210fe200b475a8e6707aa14de2df864a87ab00b410f4365805a3ad4733848508fe398c72e92790cfa459219dc72d23b603e4724819581c620fc6c040f981fe038c67480f501ee03e47258075032a14dc1b28e6705660afc15c82bd1ca6395c7288e4f01aa0c6c02e833b1cb6142473186231cba3d1423e872a867706541b28e67057a393c15c8e510392006c1598e532b2603d472582bf1cae0c6c07b833b0a6e038c01689e907aa0594397875d0f2209021eac19506ca399c15e8e4f0566394cac982b91ca217bc0e480ff0426360402e80d50a6e03d472580750a6a177c37e924b08f611d41ea8e5d1cbe55ec89087968bbf06541b28e67057e03d415c8e4b1cae394418d82bd0bbd17be0ca83651cce0af472780f51c960afc72b82b91ca20c6c0e480ff28cd0d96314819506ca394c1578e4f00ba03d4725853700ea03fc2f787bf249518a607a8e4b032a0d9472982b11cae0ab4728831b055e177e72781c901fe4ad21b2c0f901ee00b467486291c9e0d9472d85e7043d0d963148e4f01aa360401680f701f2177c07a8e4b01ee03e407f802d06ca087a2efcce9046e399410f85df29c518a6ac980d50c52398c2428d810a6e017407a8e4b00ea03fc8f691eb23e2468c8aa8e5b0b924d4c01251558a6e03d4725807501fe065406080f901ee00bc674871307e21774870ce651bcf106473047138e2649ecaf985bf007a39947618e588c5317bc02e80d50a6e065407a8e4b00ea03fc8f8876f234618a43fbcebf1cad18a615b8e51039200943fb453781ea56120cad1551cce17bc07a8e4b031601d407f80270042027429b80c3018a1794727805d0e3a1f2c8708e5b22aa399c07b802f032a16fc2e183ef1cca45941f884211cc63b1472f41958bca393c07f80270042027429b80c3018a438472d81951cba379c07c80f719d21aac72886292af943868aa8e671bce009c010809d0a6e030c06285e51c9e03d4725807501fe1724241818b1eee4d520cad1551cce11fc0138021013a14dc06180c5032a395c2f28e4f00ba03d4725807501ee03fc07190e11cb645941b78e630632065c3958f44a1c3455473385e51c9e172487051558a6e195c674809d01ea03dc07c81951cae455472e85bf0bc6438472d51558c4e226a870cde7004e008404e8537018603142f28e4f01ea392c07f847b0316475ca604de7804e008404e85370186065472b85e51c9e564c7298e5506f6503a29bc5370f7f033c6c045d19d0e395229bd58b08e202bc0ca8e570bca393c02e80f51c9601d407f91f123da1c748d191eb0f7e17447338537091e121c72d8e5f0b92379c00980252b26394cad382dc9bcf11c4ad083d88a6f03d4725807501fe11c42f28e4f00ba1c743df85d11cba399c238807501fe017438e87bf23da480c8f887f11bce14dc73184951cb617243254de788e200bc00d8439086e0e4c1c884471cb639641e383f1083e36047328731a33208bc03845d188e2125c24c84931cb6398c6f38e5c832b1794727805d01ea392c03a80ff032a1cc43f785d108e2125c24c84930e3a396c7318e5d0f7e379e29b91548ba31cc407a8e4b0bca393c07c80f719d2379c2df85d11cca4a84af090e11ca1578607f81c906362294a33c745256b47bc12452a1845e3602870c62521c1379e32b87308c47188cabe47f78a12396a3f7c021004e027406280d70186123472f473181ea392c2f28e4f0042009c04e8e670e62031406b80c31cbe122424584871cb6398c72e8537262e57842ba47319cce03d472581950bca393c02e807501fe1cc42f792b523da1fbc8f587f71cb6475c76f47f781ea392c0ca802f0042009c04e85091cc6398436985751d3214d429b8e5f1cba1bbc255912c8e631a8407c80f719d2537a2f7c0f701ea12142418e6322ca396a2f3c5e70bde1a021b2cce906ca399c24185bf00ea1a8434085d51cca1014ac586ea81ff03fc14b85e5805a470a1b2c5e528cd03fe72782a11ca20a9c72b8365065e00bc013802100364efc1548e67005a33a431287311cc61374814850b01fd1cc672782a11ca20aa473386271cba0a9c72b8365065e392c18c80212542397c051809f01c6162c29b8f451bce1cc21b2ce4f0536394c04e8027052e57f41538e570042030c1508e51005a1fdc16a8364abfb393c1538e57052e02741b782a91cce124c72e84971cb60e4c24c8e63054239441538e570146)))) (q (q (ReplayFast.packedGroup 6 0x21040628e5300da1bec38187b70ede184c3fb412f8b1204ae1b981c081fb120472d84210be503e604d8e631b0204fc0908e6102a216244b840a381be485a04dcd81027e03f407c8e530e46026c05180631c9e395405c80a919d20bfc2318e4d05b60a0437840fd81fe027407e82b3256103fe04b8029003200ac04088991cba399423d8e5b0bb2108499d40f981f204fc04d80a1012e027403180651c9e396c41e822b08f6008c72b8e5d00e23a7c38083711d760dbc39e92391c960c64ac7858501fd03f66c08e5301fa393c0958e5706e6360407c813f0136028c49c8e2d1cca39342ed9263044656b2095cd8101fa393c07c8ce9025604bc4398e5d08f6396c2f689b1043904be04e80f92472392c68580fe82570484238809d27f63a842f685eb1cb611ec72e8de50a2903f607c813f013602840518097013a20f472a8e571d3e0dbc1b8837d063203f491c8e4b01fe1614ac78ea10e7a16fca7b40ff8142363429a8843107d03f604b8ce9065a3aec72e847b1cb6140428386810c4224da07cc2bd057e393c41e8e56812f02740138021005e03e4724812b1cb60f54725809708e2120c240847b08ea399c7318e5d1cbe1514222887327f60af415982bf1c9e394c72b883d1b01025e04b812f1cce36f407e8e63034a03e472480ff01c60634311412f81fa398c04b81a507aa392c0958e5b01f23924010812f1ca64b0472f92e11b0104be0958e5b032a393c2e480fd1cc6025c0d280f91c9203fcac9818d0019025e0ca8e4f0256396c07c8e4901fe0d9404b85e51cce1724ae58e5705620adc7298e512b2657244528e5f0e9a1ecc98b85d71cba448472c40978182065472780fd1cc604ac72d80f91c92038c04b80d701aa397c729833b05660ab40978e671ca21c9c2e4835e8bcb065472780f91c9203fc07182bf0572395c728819905fe1eb21b2c1951c9e03f473183d51c9603e472480ff01c6151472e807906ca179473382bf1cae066494545e587aa392c07e8e630a8a397429a81951c9e04ac72d85c926390d9606080fd1cc603e472480e3012e035c06a8e5f1ca60cec09787210f720d920cac5e5056a394403b80ff055e394c06a80f91c92016c15d8e57033247b48ed819486cb0f54725812b1cb614d42a28ebd1cb906960108027013a031406b80c30916397a07ec1a51c9e03e4095856707aa392c07e802d1bea087a0d2c0f91c92069417f85ef1cad06962f38e530256396c3148e670b920d9407c8e49033603fc07181a523d2474a2f7c5e71ca604ac72d86291cce17241b2809d0bde39521b2c0f91c92038c15682b11ca2395c17f836528e91c8e2e88e568c5336f42f38e5305661fbc07c8e49033603fc07186228bcf03e4724819b01fe038c06a85e71cce36f4311d2192359179e06a80f91c92066c0958e5b01fe177e2e49593001b3ddc00683de87ab03e40ac94690256529a0d2c12b1cb603e472480e30042009c04e80c501ae030c72f848b090e398c71b8e5c82cb0e4c1ef412b81f239240c680f91c9204ac0b28e4f1caa0bfc72b8d8107aa06942df80ff013a177c2f38e530bdf0dec1b645e781f239246c081a50b7e03fc07180d5045604fc969947e8bbf0ac415b8e531ca2035411586aa82cb36041ea81a5025603e4724805b005a178488794c3238639947298e510576035411b8e570332059499083470ede53221eacd8101f2177c96f83d48bbf11c40d2812b01f23924013802d013a177c05685e71cca08dc1178e53252a393a2f3c5e10bb2393c73382ff045611e472b8e530ba2397a2efc09d2386393c117822b1cca394c2ec95f91ccd0f561ea809b014206942df80f91c9203fc07180712402452ca3f8e4f0bc243821eac0a101f23924071921086b7395c9418e50867703e47248021004e02742ef41a581f23924071802f034a0fbc19d8e5f1b024b7c1ad80a1013648048d385e686b700bc0d283ef0676397c6c0841d1cb200f407c92df084239941f88e4901c60084013809d07aa398c0cd920106b6452c06280d10e02030c729806f055e08bc72743d58676397c0d2812b01f239240108027013a0f5472985df9fb6037c72b929505fe393a1eacd8101f2392406a818d06b50cee07c8e49031a00bc0d280f91b024b7c06b83ef07e23924071920106b6452c23c87011cce0ceca4080711c9e396411795831cc90d6e01781a507de0fc407c8e4901fe038c1ad9201235a452c0008dcc86b703e496f41a581f2392407f80e308e2125424784891cc6397472f819b00f2035caf391ac825703e472480ff01c604ac2388495091e12247318e5d1cbe066c03c80d723a504ae6c0835b1ca6035401781a507de16fc07c80ff1cc24b7c095914b0e0253dc72785e11cca1064a7c435b87aa397c01781a507de0084013809d06b6037c4209217253a571a1eac02f034a0fbc2df80f901fe035c7308d810bbe04ac96f84151ca61c9c8a583d523461c04727806b000a085a2efce6101f203fc095872722964b7c8d184150e02188c2f78e4e834b03e41f885df22961c046c081a51c9e0f5472980d50bce397c96f862381aa5204a7c8e59293239922f3c421083a4b7c73291e11cb10cee016847906750f56016809d06b60abc1ea41a59b02177c8a587010e4e468c1f880ff0bde0694729809b06b506961f880f901fe179c1178e650842) (q (ReplayFast.packedGroup 6 0x30c0308e492bea0f7e23a8d8101ae016472a837b1cae579417f95b3240e36121aac4751b020ffc06b819700b2025c04e82a906aa089c7268e5506f6395c0c7872d1ca257acad991eb07b2001cade806a8707569c72b43559b02035c4094281a986465414940258182009416d84710182360402c8097013a09641aa82dd04e60a047288e4d00ee071c1138e4f1caa0dec72b80cf031e0a8c8f8910f0eba56ac12095d686ab030416e830999d20e0a012c1971cb6360467483091cbe009480292ad0926397494087b30e0a0a3c01d8e4d05020e0a012c4711cb636040cb83091cbe035c1ff86e7271203046748e67004a393c1aa8e5d0922398c38b8e5125860b741c1c3831ca90d562388e5b032e36041848e5f07fe035c9c486e71cce009472780a31cca10c41aa849a8613028c0cb84710182399407e84871cce0b6c72e82591e960f7c72783091c9a510c4178e5087bf0e4c1ef87ab23de443ca6191a886130e4c12c9341038a243c3a283f123de187c7a990c104e63942147c3ff2b49065e0518e65051e4ab473381971c9e172472d85bf0c360fc40cb8e4f0146399414792ad1cce0aa404e80650842107c72f8e5906124a741f68e511cc601dc3a543ed813a019494e8d81007a397c06b8e61032e393c23c83ed0102030c28482b125be57ac03543ed9cbe1634ab74309892a123c7318e5d00f21d2a147c1971c9e16fc0518e651b020a3c80282db1cce030414b82b1055a172472d8ec31cb200f430d80a31cca36041f884211cbe398406b84792bd62152147c1971c9e028c7328d8100b20274169828f1cbe035c18483ed1cb6019420f8e59007a1ce47288077054207243a58e63092a030c03e80811c963974284847307221b94724474b883e396473083f11b0221c49cc473980ca02741f2929c87db0c241f880a3032e393c169828f1cbe035c12c8d810b9211d439c8e6707da3944313826d1cba39341138731807615b6aac806c87db398c06b8d8100b201dc15081c92b4e395c0ce920e8613028c2df861b1cc90a3e2df8e65013a03f473385c91cb61224420842100560fba0cbc5bf1c41028e05185bf1b96028c44c809d0b8617147338e5b05660a3a051ce550146065c05c9252832f36040318e4f045e01840678e57054e0f52051cd81014608bc11a95d31c9d028e0518e671b0202741848e4f032e4a7472887bf114a46ec37d95ef1bce3602184c56d1132360404e929507da396c8ca8e4d019e0c222b6c56d1b950c266c08405007611c4184456d8146399c6c0809d0552065c94e8e510f7e22948dd86fb0ada396c24187308adb3604ac495ef1b01065e15488991b02027406084710f7e1cc472d8841092a123c72f8e631cba105cac6856d032e06740e48e4b1cae394419792ff038a3932398c4051b1d028e44c809d0566030c04e88990146397c6c084931cba125c72d92810f661c1420b80d70e62393caea8d810076574a398c7311b011d260198395073a396472e840929691cbe7298e4d0e5b0ab4aee472b853e47b2391c2db04b23d4a378c47507e64bc2314ce5b1c9e0a6c02f80d708e255a4ad88e668c4704dc09a46139cce124c72e84991cc656841c9807900be035c23881d91ca20a640c891b88be7394c06a821d03a207647268e510bdf08cc07341dd83ba57a22f3cce91362087a2f2c40f1cc1175e1ae8e628b231bec90585911cae02b498f8e4d0e061dbc1118da91ca11646056931f1c9a031404e821d0446070c9518e50885f00ec42a42b78456035404b809d240656f403841259cb200f420a849d04564bec72e8125085e43ca092c7050e061dbc115829b01aa027424790f31d8639649928e630a1239241ea8e5705a20dc41b6803d0df646ec37e841504560a6c06a8059056e0afc7288e6700ee44dc23c87fb2a2204942c843d59c920664946437d9cc20a7c06a84031bbe393cac98e7c86df100c2078e5b1cb21224761412b80760a7c06a8e7d00da393c37d8063241604aa1afce51031e56ca095c09d053e483473e8e51292e393a07ec3d51cc239942ec8e5b0b7e04ac6c0835f1ca612341be8e4f04560a6c06a814b06de01c46df870301fa1dbc1688e6306e20dcc74f8e5687ab04ac24691aa86fb02b4440412b891a399404e83d51cc239941af8e5306fa360414d805d01aa123404e814b06de01c438087030e7a1dbc09584231cb200f42eb8ebf1cae179c06185e500fa56122f3c06102a2217a2f2c48d013a030caca80ff238d175e15f87f682570354246809d09822224443858501860afc72b818f02550df6246809d06fa564c72743d59c9e0df615e85db12810dbe20784031cb2396c2ec8ec286cb0e54ac1435f9cca123467480df05660d7c1b284bd1caa037c7a583830c820b6a1b2c5db1c9e36042df83f10846398472c803d1caa3a1c72b8855054e1becaed91bb298e39321afc48d225d05969058643013a0aec0b28e5106be396c2f0932b1c9a4834729821d005207744208e5e82cb11fc11187a90b7e17840b28e5a86bf0aec1c987a9241611fc1af920d1c9a54fc98f435f88fe0e4c3d48e532a7e388219dc1751c950cb604e8063292e3944381876f0df61edc02c889901864a5415e82bb1ca6399c72b80d5046e11fc7b09077069e376a0d2c1912625065620e8e59007a1084732889907e21224032809d0186) (ReplayFast.packedGroup 6 0x3a8473141f98056393c03b84751b020ffc012829b045603540eec0592615039e0158e4f00ee11d46c083ff004a0a6c11580d500b24c2c051c1991c92009406a958a8057009406a8d8100560a5c15e82b51cce39440518e5f08f2077472d83ff01ce3934acf85371b02009406a802b056a39440518e5f03ba396c1ff80e71bbe39320eec1dd03f208662f0861a83f3077401280a31cbe36047328237082e28ca0eec02b057a399c01280a31cbe11e415a8e5100ee0aec72b82970166018c06a8d8107e2039c72681d10432077472d82cd1cca07e473183e90bcd07e66c08059012e067493b87fb006a1f0c3a441dd83ba16fc6ef41dd83ba07e210ccd81004a00ac14b82b51ca2028c72f8077046e39941668e5b04320ab2166c5e10e96179c73142ad814604ae1e78426814700ac15a8e51057a399c01280d51b02028c1f880e71c9a04ac11b8e650842108c72d8e611cb248f41be412b856a394415d8e5702560ab43b38ebe855b01dc06a8d8100b256d2095c2bd1cce0aec72b8d810906396c210841d1cca396471794cd0e05039e01d823100da1c0c3b782cc814700ac15a8e51004a03546c080a31cca08dc09580e71c9904ae01280a31cca360411b8063012e074409594a11cb21044519412b83a200946c0802b056a0af414b80c10166018c04b8e5d065a38bc72c805300660e6c31940a380560ad415e80a31cb6178437790f3073e18ca051c02b057a399c05180c1004a360410c81651c9a475c09542199b0208c4726816583a248aa051cd811cb20fe4051802b056a394401282c31bbe27b472640a380560af47338483056a030401280d51b0216fc2ea821902ca39741ef8e59007a0e3c1fc80a31c7d05962188632814736041188e4d2456396491e8e608057018c0128d81013a028c72f91dd1cba00ac72d82ad02c900ae0518e5f00c6027424480c30056226473285e108421bba0b2c0a31cbe018c0128d81013a0594731848b0186226407e8e6705b60fc40958e4d1eba4c7a16dcd811f2e22220b2cd811f2e11ec03c80a31cbe018c01280d51b020b6c73280fd1cce0a7c0b286eb24f616fc01d931f1c9905966c08097013a06740cd8e571c92059409a86fb026e01c216dc02501aa360404e88990186123473385c1053e46840cbc3551ca9028e0318025058602740518e651132030c2f98d811cca105c0128237032e396c1f38a32832f16fc6c08417004a0ff473384990926398c72e928123d655d2051c0251b02028c72d81970b7e176c733829f03ba07e4156c2312b3107e606a8d81051e00d4003803b106e39343d881d10ede49a40fc41dd9b021bec3d4959c832f028c72d80250586360404e931f1c9a00ec118828f0e061dbcad7821d0c262502051c5e103ba178404e84971281009672980a31cca00940cb8e4f0bc238820cbc2ad1cbe394c0128065013a0d7c0cb847908e6399c72e82b30102030a0cbc35f1caa394c0128065013a065c73382b3255a030c447837b2a79065e729819705b6394415082ad1cbe035c6c0805908ae01dc8f692071b0a47c43ae871d0f32072418482b10ca209241a98e5688af39541568e5f01ae394c7fd95e486bf0b6c72881c90542360472a82ad1cbe035c729802500b203042388495092e398c733830906ab1d6c0cd8e48861301dc8f8875d0e450b6e6c082db044e1cba16dc2ad1cbe035c729802500ca065c04e8e5506124a7416d8471092a123c24b8e4d1cc6397473381c500f24d0415491a306be46fa184ce55055a397c06b8e53004a01940cb80a31cca360402c809d1ca201dc15088a5240e468c1aa8309018611c424a91f11cc60d7e3ad90811c910c26040830911210d56728807701ae360402c82b30562399c72b95e52bd90c262e985d90c650b6e3968e52855b394c04e80a31cca009424482db1c9e0ab4032929d1ca2072421084c101fa399c76e819705b2527412c83090e8a47bc7a9430985b23604ae18e4d04fa3954849830e85b70abc2f08940855b028c732802509121084674835f01fa399c04e8065253a39441528edd088e065c0e482db05620c2472b845708be397472c847f072210d43dd87bd240e1d743f88d8504920d4c3284025832e028c7328e5b004a0d5407e8e67055a126c25e85d1088e120c6c0830908ae117c72e8e5907f210d494f83d88ba30e4c1c78e5d07be396224dc4231cb20e3c6c084231cb200f473083f107db120c1ec83838f661c1442a435f897a4a9c26042ad8dca028c7328355004a396c6c083831cba0f7c72c83f91cb6028c732802506aa0e0c72e83df1cb20e3c07e8e670906065c6c0805907b247ac2e882dd1cae0ab4067835e87bf108caf843839cb6028c1aa80fd1cce120c0cb839323ae0f643d591ef05ba0b6415682591ca207247a94355804a396c0cb809d1cbe0d5472e83df1ca201fc94e92951c9e0fb40308e491b02063437982a707050f7e72d81971b02397c1aa8e5d01ae126c3738e4f05420f7c379958b1c911b9e012809d0a73018c157853889370d5472e8e5b1cbe126c372d2371c9d126e0cb8d8125021eac8f780d703920a8437992ad1caa399caf28f530562496a1aace5b1cbe11d46c083ff01ae00940cb805906aa0fb472882dd1caa0ac472b95e52b0e56ca1f6c09d11624a721aac025013a020494a8e4f1cb6065c1aa8e670566))) (q (ReplayFast.packedGroup 6 0x27409a8005015a33a40068e5b0a0a14348b6400d826e394c00280c5015a360400686fb29ba5662006c1371ca6001406280ad1b021ea48eb8e2d292a393472e823129ba16442df83dd0906399c71d95f4800b009406a800d1cb603fc0028495032e398a002c0051cbe003472d80651b0200940158e4f0456035404e80a31cae4a0c72880e70b7e22948dd86fb024739848cc930881cf028c72b80ff000a397c073800d1cb601946c080250056393c11580d5013a048c72481930336392c731807d0e3e398496f8e67082a381c0388e651d860492091c0051cbe039c0068e5b0056393c0128d810a12398473184150b0e0adc3e395a28147028c07fc0051cbe039c0068e5b00ca00940158e4f0536360411580d5012e02740978e5100fe048c72c803d081603fc93d86fb0e0601e400591bb0fd61dbc72e8211091e4a0c0618e5705720bfc7338e491eae04d41a695b8824704bc728807f000a397c073800d1cb60194012802b1c9e0a6c6c080d500b202741ca812323da01e472e848f2506030c72b82b91cce20640068e5b00f23974247802b1c9e3b0c4aa85c31cc9048e0978e5100fe001472f800d1cb60194012809d0246058c1f792830186395c15c881882c7360402c802501aa00ac727829b001a396c2478e5d0456125473193130ece0b441b880c1013a058c1b68e5682c700940158e4f053603546c0805901ce003472d848f1cba01e438e87f3092a398c0028e5f092e399c3698e991cc104be0028e5f01ce003472d80250056393c14d8d810456035402c809d00ee0724355932123da16fc3ae87f1240603fc72c839502464ce41f78e6701824674124864d06e20d2481e8e5682473604012802b1c9e0fc415b40ff807a102cad2400581ce003472d8065004a00ac727829b1b0208ac06a8059013a122400280fd1132030c15c8e5100ee03fc8f686ab240616fc71791231cb103fe002800d1cb60194244809d01fa226406182bf055900160068e5b091201946c080250056393c11580d5013a001415692831ca2058c2df91231cb200f407f87bb2406481c0348123226d03fe097800d1cb612240b185bf07de0e3407f8e5d01ce4aa421a416381fe39740068e5b09120274032812f000a0ab49418e510056393c0e480e7004a0a6c6c0822b012e22943a291ef0f72092418c84bd088e10dc29a81630675001607f8e5d00f2003472d848901ce0194012802b1c9e0a6c6c0822b01aa027410a86ab000a0d6a10ac0250056393c14d80d501fe397403c8d8101ce399c0068e5b091208ac38982b51cca16fc1b78e60800b039c012802b1c9e0a6c6c0822b01aa016404b809d237e085400282ff238e188c72442b581fe397403c8e67001a396c24480e7004a00ac727829b1b0208ac06a8059013a170c7038e57055a3b247b08215069a1d9c83b42ad9cae06640ce9590825f03fc72e80791cce003472d848901ce00940158e4f0536360411580d5013a0fc421082b70e2639943b588170b86381c83b864f069e395a07fce6701ce003472d80250056393c14d8d810456035407f8e57025e43cc1f884211cca0f5445d8509033a398a097c00d1cb616fc1f4802b013a003472d806523ba00941618e6701fe0b0472b839d010212240738e4f0536035404b8ce9229e572c724850503c200cc01a80ff1cae003472d80e7004a03540158e4f0536572c72485091cc61b4c0ce8d8104560164097889f238d04be04b809d0c4503fe0068e5b0912039c0328d81004a00ac727822b013a4a0c7038e511cca108487985bf07be229472c91bb007a1bec2f2957a81cf003472d8065004a00ac727829b1b0208ac06a809d08e2039c1ea92df1cae4a0c728812f1cbe03fc1568e67224611fc72c8e5d007a43cc03484210df639948dd85c3114904be0978e63004a00ac727829b01aa360411580e707aa395c0068e5b00ca11e42398e671cba020438f42ad813a003472d806501fe399c23f8e5d23ba11c4012802b1c9e0a6c06a8d810456039c1ea8e572506571a07fc12f1cc600940158e4f053603546c0822b01ce0f5472b800d1cb6019407f871e825f00940158e4f053603546c0822b01ce0f5472b800d1cb6019404e8477090a11f472f8e671cba0afc8ee40e7812e027409a80a1001a396c6c080250056393c06a81370a1239847318477090a397c73380fd01fe106409482b71cae1cec097400d81ce028400640e78056393c0738e5f03ba009414d8d81045603547cb8d8e8247025c04e8137024656ea0fcc48707bd07762e482ac801b0774030800d08f607e472e400d81ce397c012802b1c9e0a6c6c0822b01aa00342ef82ad8b8a03f473341f981ce397c6c0809d23ba3e5c0738e5f004a00ac727829b1b0208ac06a8e7d1cce03f415c85c51ca222943a691bb0f661bec1ed80072af50776012802b1c9e0a6c06a81dd1cce120c2ef41dd81ce397c012802b1c9e0a6c6c0822b01aa03f42e28405234239743138e51114a46ec37d92df00e1039e1e780250056393c14d8d810456035404e92090c520ffc23a8e671b1e16fc0738e5100fe0ae406180611c9207e442b81dc83f306641568e5681cf00ac7278d81004a08ac14d847501aa0ffc6c785bf2412399c1e786290392039c72b82bf03f20ab47248f4700fa02047258e5d07260adc3ac87bb0492058c21c42ad8336) (q (ReplayFast.packedGroup 6 0x549c27e43df8bb64e421eac5ff0d2647ea1cfd18910961e243f193f3063d0df678e8f0f1da636bc41e8f0486df11fcae7435f81060974131435b8dc224da1aac4810b120f5cab0852c865b44b41968426869f1b242cb433b81aa0dcc18d91de865b121c222430980f2154217fc1c91d26090216dc6ed0cc216d2168c63f21810b36024808e858307bc3069362857f2dec5dc42b78c620a4c24992bc8027004c15b860b14c10ade3008cc2856b18f49ce42ad83de085c17e42718c7e094419f8292841b0ebc10642498cc2446210bcf850b71085626d83eb0a29084e36495448423013c0a9420f805e007c08a42098216042459a42078216042459741dd82122d5a0d5c4b108dd069662d86371941065eac0840b1c6506562cf861682c7037c899412f84ce47dc17b4127a2f22082092c7752765048e1a68b1a81ff18fc128863081fb1f041dc80f98066169c12a80e788823ac2051c5630abe321204ec0dd0119026e05d9368812f03bc0b7409381aa1caa015c99113360d341a9899c804b035c7364013988a312c626400f8cae124c318400d81b609c4981400b88b2024a004c63d1c3d00160078e4f001a39240048005001646547268d932bb1002e0078e4f1b0200240028e5301c20a7c14c800b1cce394472d80fd044656a42fe85eb26963972007ce55001a00241538e570536394c1bd81510619002e00482991ca20a7c733829b0eae393a004c009012e394c6c0822b0016393a004c009012e0014070800f1cba00ac72d800d1c9202b46c080251c9e004c37d91cd2376026c25b819501f2399a04dd0f30b7e56dc41f400f801a392423f847d001d004e0128e4f001a39246c0813f012e00140708e53001200ac72d80c500d2004c0018e59224616fc39b94f6804b00140569599001a39246c0813f012e394c00280c5015a0274a6e86fb0e06482c3b7809b1ca236a40128e5681371c0c3b780971ca600240158e5b000a03143ab8e6720ee3afcae2400b812e394c0048d8100164b7204bc0090056396c050800d1c92001406280af015a360404e80df2bf2397c7338477012e04fc7318e4f1caa56fc72b93ad254239942ec912e812f00ac72d847708f2398c73385ed0bcd00ae0068e4908ea120c2408e5f001f399c04d8e628017074400280ad1b0208740058e53046e399499585db0e36396a005c005015a027406f95f91cbe399c23a85ed1cb50026004800b1c9e003c0068e49000a03140568d810442465c7268231046a394c73280df0bc2397c9708e5a801f00347248d81027e0034724818d001d00960e392a2801f00240058e4f001e00140628d8100b2039c8e3400f812e01dc03a8e51260a392a005c00d1b024b7c0058005018a0094729800f06e249840058005018a360403480a3000200aa007c009001a3924007818d0055028e006818d1c9100ae0128e53001a39245e48d80804b002c0048e5506f6003c0068e49000a06340628d8100b23642005c009001a392400280c51b0201641158e531caa037c1bd8e5f027e063400787fb0df6002c00191ac801f01dc03a90308017001406281ab1b0100260068e49000a03140578d8100b2395c0cc800b1ca6037c72f813f001e393c17f93ad045e118c73280091c99003e0058e531cae36048ca8e4d007600140068e49027e037c72f8199018a0164a618e512b66480cafb400b9b02002c118822b005639340e88e4e801700140628d8100b200347248e570332002c8f6920723b6009472782ff0146003c75240259b020094073c03b1c9a074400280ad238500960068e491cae06646c08059000a03140058097013a56f48e340139b0200f4012400b9cae00347248005015a01dc000800b1ca2004c72681d30056009437d91bb014638b472740a385fe0842015c005015a360411595e2804b00140628d81012e0274ade8068802700347248e571b0208c4aef8e4f05fe2212004c0090ff647b48ea86fb240e000c007948100d6085c72c83ff0b7e3b0c72d4009800a037c72f800d1c9203146c08077001239440938943229639643809480801b36048cc800d0026393c71086a10049004e002800d0056396c2848e630322037c72f84771cc216346c084151092004c0628059014603fc1f48a3116fe243407340ff94ba2e844aa80e7840e1fea051c005001a037c72f802b1cb639842c685091092398c00980c51b0201642df8eb71cba0694104820f142500ae00987a9000a003406f8e5f018a360404b83ff08ea3b7ca4a8e671cba189c72882a11c1606443ad85d6804b004c3d48005001a037c72f80ad1b0233a471085bf22da141472d95c124f9004e73080051b0200340098e4f0df6037c72f8415085e574a009c7d70df6001400680df1cbe03146c08013045e089c7328e4d1caa398420a814b0b1a2154a40852d006a396427189431ca24b941508e5b08ea1d6c7054013800a003406f8e5f018a048c6c0400d9cc2394c0068e4f053636041158005018a009420a84191cbe3994009836f0e7a052c2df947e804b3604729800d1c9e0adc39d80138026396c2848e631cc2394c6c08005018a052c0c8858903820dc41b9940f1cad004e729800d1c9e0a6c6c0822b004a1bec3d491bb23ae00ac0ee821300260f6a015c0e1000900966c08e53001a393c1158005018a025c04e8135026e475c038400d812e) (ReplayFast.packedGroup 6 0x28e22983410146227e65e81bb1871028e19f89c1124a159c0ac8453068202ec12c80a28cbf0d2435b88390db247f432f945c8147423435b8fb7014620543768839109645ac8fe89d3113e2fb24e9c9d30692275e824945c93a728a48ad8b1493830cfc5f089b189b2144a4d4cb5b17f63264465c6bb136107760ee89e29177032404342bf91762dac15f88e29177227c41189191871227e0dd8aa890770d1ca6847b78abe3dc2288d0d716ad114e19f84530d3e1364a328577113d114e19f851101760d042298b0106820cfc05d851108a61edc19f86c913520d045df81bb17ad1ede2298bc70d9226a422995350f6e1adc0dd8bee8f6f043c34486c3107654a43bd87d305c650b48ae87b7075e437a229c6c9135222ec9a386bb08a606ec5a34453960e2c3458486870e8220042298b052186206c5878b110bfa0832229c687074e127c28d90910302114a45dc2e50d121aec4d48c51119620e48a191fd05ca1aeca9488ba93531a7c26c8d0920ce206c84c89bf2a4e179c24783e91d8522ee45d8a2703de304a45dc99f02ee518a288c69f0d921abc19f89a9087610f434f84d90d9a14442c094b917c2375445d451189b214424d8c563021e3e924d4c43b0d3e1b2486189a9103526b62b193a293531364a5c844117c214543678ec30842119a4d0c8ef16a1267e0dd8c86933b2f7c3dd8bfa930b0d345b44937821e04244d0492b97b6043c5804127824e456a288c5110a912246098895688c70bac2318eae8f6f06ec5b740bb8176224419f83410f6d234623991d28f6f1edc61b8c7120ca06ec65d47b789b21edc5e38c0916f20d4ca5c904302b2159c411923f10411ede26c88d10ace3fcc2a4815917c2144c89c868f0d421a7c3db834d12561dc44c2492ba20a47f436b892b0c860ad45e947b797262eac5b48aed17622ed408787b691a3234442587730f1224dc4c2c4411309266e17191af20d24d848b482f90c3a0354112899185361c9e8f38726930b2e2462a88e7165124de26c854f0bd2056449581bb17d524aea31893691a33abc5c48b69069245ec36d84410d2e190c0048bb0919b1104a9340bb81760cfc220853789b2549c83340bb867e26c484681010d92518468483b7133a206c44883410a6e02ec448833f068224ac466899b1779233644888cd0682234460381bb18bd23468ad8771220a22441a086cf0b4e093c31689910c8616bc63886910dae412c1a98b6e919b0d044d68b068a6f423408085350f5a03cc0778567125614dc4c28b068a6f275c3488537119a456c1728771220a4e6c60288d1135123364cf8529179d14de4eb86910a6e23340da8bce93630cfc9bd89b0930b2c940df898493631364a9393c3299613f24cec6c906820cfc44885fd09b213e484694610202549c9bd841f137e24ac4ce89b0937f1a7c84c951b0a2926c66068b0720c62ef24cec99d135b06ec592499d9322266e0dd8bce93230b948318dcf0d2a2e2a495cc0b0376318a423c2a70546400a29bc9a9138214dc42389be81771364a36906728c2221c05d892a92e3274c0dd89ac92873de465c451189b23fcc5f0851092830d04187491d923a4e6a49cc4850ebd211e1a48846926f208c576490f95f62c349cd8b4a921b2d346459181198523be8cf8c8e917b50f461848bb8bba1452458cc2d114b06ec657489f97c2144a448c6c928c2224221bc341067e1b247f980f317c21eb428b841f086e0552448c637195e0d040dd8c2c8e4b534418e92eb0e4a2292447c35320b905ce07d817291130d4c41048878222044c019472f8c6e1cba442c5552a11220606b957690e31a34477443d887a515242fc0cb29c9215e19f951290931834a23484381a253e241ec47927d920de2b18fec905f1124ae8471b8dbe1c6a40cc4751a0d205e03d92969027031ca6b47f7806e543a232c13d08c91fbe26895188f7f0374aa742698c7209a23dec5551e6d1eee2b191868f6f17fc83144bb883a12ea3d8c04f23051eb608a811900a244ea3cbc04d072e116c1e34793890e57c23c8c06100fa067c257437f83424a0a1bcc37906fd065e0cb958108060fec1fa8e26832f065c3c8840f080e38c23c8d0db082a388a0cbc19721b91dd615d82208ecf0e548e0475d8bce42623adc78106051d5e3418dc68e9b190419890e7277d1d2e3218fc68e93044c1df84fc8e8b1e5428a4739876e13e239bc6a107d2422a397c56120e11cae1f486a109a2143a391c6831f651c6e34e90f6896716742594197832e43b238bc61520f91bce37981cc8e2748c48c746f387464444415948d10511bae0b08ca88dcf058465546e59daa383a355c6a10a2919460878c1884d702142b2911504d5193e0f481eb1699193607b82f48c5318c431582b90cad188e03b920e8c27145407694148c0308048b441e384aa078a2f9c2e505f517b68fc918e8bd73d3c09f8dea841b167410645e789a2419c27c8051078e00bc1ca850f29de14522f2c6950bbf1a0c91645d786a62a822e8c1ef0935164626c90428aa3202c25944a388ea128a24dc6890e821b0c400877b093514de4d19521133d143631c81f30ffa1dcc24dca4f0b6d11c6073846f8cf652e2231c84b0ee61e248ad817728b9115e7ac8bbc887322f481a443790360c3a217d3e3187a0ea462a4405827e05046ca43fd88ea4b821f3c4d30882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b242cb90670fde1efc26886cd0d920554082810700ad042e06388d2820f1344032850722460e54a6f8111026e0d9c0c28887231a07840bc8e6f1d663a6c17f8e94820b05543df8925022213443648f491d02063406481050a0e448c1ca8065020e0d9c085818580520bd2085c111026e1b3444387b129c1041e26886cd02063f0444c85a2820b134402bc9bf061d010e2c280a3067e1b2412c81f50d6e010c3f790671a12045408080e301da03bc02b8d111e92016c2cc82bf22421efc2b38fbd1ba23a0403c813f019e00dc41f8185031a1c848ed87090e7622ec0e0844f0cbe1b0c4c089a30ef610cc17386e880af010c8338d8901460d0402b410389a221c42e986aa80af419c3f7811501e203b407180271a12134436686c90b2e16642be91210f7e015c89185e30ece4fec14b807502f2062c7378ec11d8e3654202847f019e46b202bcd090b321efc26889bf06224cc2021c0a3067e1b2412c8119069e15f42bd817106fa018428480431dc23cb403a805f0b3249ac82b827b050e0a0c3df818b1e663c2c77a8f0f1e4e11ec1c98299038e011c06a815d00ad010e19f81710216081c0b08fb900be0cfc085820702c2218c0b8811906821b242cc926b20ae09ec143828301ba030c14b8fbd1f3e3e647c480d50086071c08281ad02060c22082c05f020a260c4c381af020e0c22082c05f021e04144d581af0611081e10389c3021e26221bec33f06820d9c1a7857d0af61b241be85988217042c49b898086fb0cfc051817102321b3c935807b20ae09ec143828301ba0df40618453057a18ba229c45302ee3d247d78f991f123e7c7c88139044a37c2229cee11e3a3bd47858f0f1e0a089419d437d8232018c430837c821704240858af683eb1b242cb845301460cfc1a086c904b215f40b8859908c60b9427b89cf02c207d468481190be63b820fac9cf0ab22f9489087bf1f7a37440fa926b1d02014408a80e301da3d2441f87210e1220d4227914289ef06cc0848c2302c23b8408c87ef022a03b46d94463867e0d045e581b3134d114e1a08b170366263a21bc5d31d850afe268912509f102ee9ad88b281471b24a3084f7037613dc2c786b704b20d0419f80bb08a6028c15f84630d061a3c26c854b15e62b7c2af88a906a61b64582908d09f2159c21b454b8d6e13642a58b5d0abe4fda27bc58f04b20d0419f80bb08a6028c15f84630d42181427b8c248c0b163c12c8341067e02ec22980a3057e118c3508b4515f62b9c4638a0689ef50b45b184d909ee2fa427c83a3039a2f9a27bc4f70306456c3b8817b2945163e12c8341067e02ec22980a3057e118c350868f0b1e2d2c5f78cb7285a13dc6328f59188618140c18dce8b1f0d0419f84d901760afc46881bb17962df42af86bb27ed118e44f8b7b0b1e2d245f68c27174a50b423185671fe6419c0ac810112b1163e35b858f03762aa42af82e505ae450a2c7c1bb16290afe05186a10d1e114c1a0833f0176096415f858e8f6f2bcc4118ade857f232c7db87b70d6e157c41c91fd037622dc36c85671fe6056415f88e31f6214745df48b78d6e2dec5ba8fb08f6f06ec58a87b70a3a2c222c7c341067e02ec22980a30d1e1a8446586b71f6e09642c78b49161a2cc45a28afb116e22e45738b630ac6231c36c9531223e2426242829f032206dc8c8458f8682114c19f80bb11961adca16858f2a522f5a2c7c33f285a0d0422980bb11961adca9480a30682114c19f80bb0d42232c6428c81171e231c52340a388a60d0419f80bb0146163c465c9a911962d2c468c1bb162d232e4688bef1196321a468c99d0d7625a44cf8c188be704244e5458f86820cfc05d80a320ce04042c78c29162e2f2c2af907a8b1f27a419f81bb17de50b45d386bb22b60d1c8a1877123fa05eca68454b8abe13de17286bb27ea4232051c0a30682114c4a140a38d6e0d0405d86830b1e028c4d686ed22d61f444688fa30a963054589810f09ee17cc2d88c2c91a30d042c780a311a2147460a40a38b1e028c2a5c33f06822f1a051d35911a2163c05183410176152c172855f0d6e02ec8a1454b89b2152c2b3855f227e0d4c56f48d1868230942c7c58f168e163c26c80a30a96159c19f80bb11a20d242af913e91a3157c89f834d15b9163e2c7855f09b2028c2a5856711a24e6c17287f510961dcc0bb82f891a30cfc5f5458f89b20cfc051854b0176159c89f82a386922612051c341067e02ec0ac89c10ace2494051868305461adc2c788151096234432f890923b242345ed851d17d524260dd890e91a302ec051868306820cfc15186b702b227042b389250b1e205442588d1121e1edc28e908d161123461a0833f0176270449280a3054605642b385450b1e234434186b7102a212c9d086910d9e42349ca86430a3a2efca568f7291a31adc5e182e52a5224222c7c341067e157c2b188d10b1e24268468c1091a34234598458f8b1e1fd69cd923f28c5163e846953485470cfc4e089250546157c2b1908d190d0a8e19f89c1124a114c1518b0317de42344ce42a381461a0c19f89c10b0205b40718545124a159c5f0815908a60d0405d86bb107247f44e98b171ee6238c151890918521a0c40a87f5211a37a432890f51da6163c799818f037223424e9c9d313d306ec5a549d38d7602ec19f82e5138224948469529133d) (ReplayFast.packedGroup 6 0xd241a7856702ba015c48e8b9b0ab2058413d946280af0d240ae810120ce015a0aecae5030a2bba02bc10f172a05dc3fa402b8d762e7457888f100ae15640b082e522b6450c3b887790fc247f439a831f1f76061c11f81b30b2e00ac2b3853d0a7e131c218844f2abe2e2c3f790671a12044431883b920bd04b6051833f06821b34364812d02ba2db402b82130b2d015e080906700ad084e2bd856715e20b945ce81610ab252cc34f915b0ee21f848fe853d063e3eec26284c7047e557c68489bf28760d9421b8dd282bb04b409380a302ba2d64175821314b2058448c878b22d60be4a3b810120ce2942109c34705d632a40b08919104e1e2c0f7916b05f251dc0809067191d07b617587730f120be4a68810102c2419c17f415d825a0cfc5fc412d8d92506c19f8e9129661a7c36686c9025a13448338d090b2e546c28a841f287615ec76183650bba03c417a81e12a5d04b619f81270d4600542c280a304b204b41a68eaf10961dcc3c4815d05d6208c45a814125d61ca43ef852f04fa51dc59e415d9d5e21343c0884b0ee6266c580412d824e0cfca13833f06820d9c0938e91002a161405186cf050e057408c8137042605340b881ed0d4604b48ad877123fa518c0b08b98825b2b945718161098e15647a18dc90a7a06bc09687e50e521f443ef84f5081e14ca143c105050e2b945718161098e156429e87e90fce1e3c42889d6850f0b940878b8d03060584a2e827b8f1a1e3c3f38853219214f20aec33f01461b3c0ae81ed96c22b745af8bd5098e40dc0f687710f9a0bf427a85b316c907b688287e10db645ec29d86430d2e10c470f8b6682bb0cfc1a0836701463c7c2be81711db601d409386c902c22b9446d915b036e4ca43b8859920ae09ec14387bf220a3c6c7838eed1e321b6c508847f07220a940f681c702b90c461a086c90622008400b936d023a01840a892d4862325041b5894106820cfc1b3806120ce054c430831086d701840aa8d8886230c4446a802b1e210cee0a08d968613058463d810f167d0bfe63e810f16810b9e5e9863717e109d630c8830824f0d0419f812705060cec36486cd014609d4833810104b20b9c17f82f90ee21dec8fe883306d60c2417c877b10661dc43f09225184605842cb85670a7a19746e7436b97964894554433b85c60b945ae42ff85060cfc1a082ff06760b8c5ae433b86821b24366833f0146049c13a825905fe2aa4833810105060b9c5f29143178a182c31b845717750bfe1a0833f0146049c83381010d921b3413a828322b61dc48fe82ff0613308461c816116f6238a17fc12720ce040436486cd06820cfc051827505060b9c1728be522860bfc7ac8c2d0c1a18dc51242ff85fe18343088bfe85ff288c51542e785fe0c2417385590aca300c7ac8bfd0c163072184c55917810b9e172855905cd0bfe2ac8c2085cf3084a038dce85070d0458942759a12419c268869f29663a444df951b083e0e54289944b0ba6040c2f3943105ea16640f091211d61049e093834e840f195470f4127802a028c19f83410ace15f40b88127183e04641038bbf161226ac0b0810904df052c6cc4207978e131c2aa820683eb05840fa4207962605841374127826e028c19f8be50ace00541a086cf040e09d44a0812716ba2bcc5e08bd5177e06b434c868905c6131c3b891050fc219ac29d86d50862166c321862a824f16140938adf16e62dc4087855902c2131c0fad3d522b5049e3518353024e303c47e8b0911f6289c297855902c21f640fa8827099e13340f681e70dd1049e1a9827d1616043c093427d8ac6058426381f484eb159c36482070afa0d9c0b89337178e09d46108c0f16e62c2c1a9810f127909d62ac81611f4250e41a984c715be09be29e810f20a21f92103cb7d17962c5c6118c190ca2131c2aa81610a7a3ed43f241f5a2e253420d6cb5d11ce2bca0c2c1610ab20e7a083c33f1255005636480150b31041656e810f16bd015e578810f172d010e02992e4802b0cfc051821302e200547d4833f0146010c1098171002a015c1418e8104fa037c09b83410d920d9c7d785970af6063c064926b029a14e4a37405780860cfc051821302e200547cf858506820d9c7d7944d053a04dc12c80571ba20964068926304563e247c882751c5a0af4a978dde80af0a7409b818f020d0056364859702f20054756804300ae0054082410781aa0b2c3b681c0820b05540ab81312ae100562c280430afa05e400a8177026e0cfc1a082590316033c08281071cde4bac39091db229647bc39d870103820614751826f04fa3a6c74481c724ca090474a8eb3055e0daa0c2c33f06820dcc1b38eb2820f010c00a81790b0a15f42bd8177020a054402c8057026e028c19f834104b201ec82b827b050e0a0cab887bf01ba008407180c3052e0614083836700b201d47b590d320b23fbc86292eb0722071c01d8d40830b01d48278fdf211e420c7ad81c72af24baa083c0cf03160dcc0e092630e763d348ed92ea820b0cfc1a0814d06ce001478e827b050e0a0c7858ef51e1e08c419d4015808605e40bb813701460414975914b002a365413d82871bfe071c6f14015820a03ac02d80751b2a415c14387bf1c72378c00a8e28820b36bc0a68dc080af010c19f83410d92096483385971a1224943df80572a364cc47d440579a12)) (q (ReplayFast.packedGroup 6 0x19ec8214767846237da3a5c06500c637e484285fd0e951cee12a83388e4f094482683370cfa06a490e8fe48e43134c38c46e78d020cc4a7646db8cfa19e433f85f727b6216a36cc06102a51b3e3158631057253b2347c60321f9197e6468b188cbb39d40c081771ce11946328940d188e18445314651989a53ec536460584b63a0a2f9c015052917be03980791cfd178e56c82c7186d16ce19f83328b1f0b1c56b44e186a62f1a26fc4e109be00ca2b9c51d149906ae32081aa8a9730b4a018c34894f11e425345419e960304093453f8dba518229ec2070c5114ee07f84931fc914e602581fa89ef278c0d98c34899f51dc64544cd8d6e1aec5fd446396b21eec64b44578c7e169c127862c88a7050c97e444f867e094493a44378d12158c0878ddc886744e4a0c440580fe38d21cfc0ab017e13021bec5a50b4e221a1b5c33d06650d3ea818a20863f1a8434f8618862348c4506830983d607bc54141c98026185c85d41b98412043c4c641b188f240020d6d14d25d5061e01c80cf028a01a20b9c077053247b2093c0df0981040e23587f908cd02ee31c86371569028e0f7938f0c064eaa02bc4932391005600a80570146040c05d81c9067e049c5f68187037204040b94187993e058408781b0820702ec0dd8102824f06ec05d41038146005436486cd067e040c0c389230176072412c8c9d0d921b340c38beb02c2049c6408b8f12321e2c52387812a19049e0b084c7021e51dc0d787710ef21f848fe87350fa63eb429e9463106e13d423e844d008222ec2b987eb0e0d02ee00a8341184a02ec0518341183d02ee02b80bb068230d205dc6c90d9a0d0419f81030176061c60a40bb8682072419f80bb178e0584a3b858927d61dc205dc341067e0724093810f0175049e09381ad05071f544594187830e206a13ec6b90d762be20c3c69f09a234244df81872876107ca25427b9616058457941878d3e09f2081c0570206061c5ab41ed8f121f8c18f86691039061e1a080570206061c61a41b9993e05840d8cba51e0245dc41d4187830e005402b80a30206096489e915b0ee247f40d88161194d06c6a3181bb1979061e02b8103021e0b5c64a4173a0ce3212081c01501460d0436486cf04f607240f6810302e60c24080810f20ce320c1a0801504f607240f686c902061b3c05181bb02e71a840b08559218605cc8ad87710ef21f8439a81870106309499b85892796207429f84c508623054a8d875d0a2644a4235410383da072413d801501460cfc1a086cd0d920a0c08181738202043c8338c14820730940b083110176456c3b891fd11c60d140d881b9182a4cdc40d81370d42134483389bf2a36040ca7885e102e651ba188d0c311f202ec0da89ab10ce419c684881b2132546c081820f00a203c48138032850709ec0f681c9002a0a0c184c1bb02c2456c3b891fd10762e8a141c27b03da05840e480150202043c83381bb171e291c1a3892718fd09f626890992a36144a13dc0a30682307c00a80a30376327202bc28304fa07240f6805704f614944578611068228ba17fc6951b9d0a0e0e481ed05ca015c00a80a30d9e456c3b887e123fa06ec14190631b9e197434994070ab205847dd8541047e10c47b78cb6850709f40dd80150c22297a13ec27b037609ec0e48057002a028c1a08c1b22be300460a81c900ae07b400a80a30682306c17286bb22863d6413e915b0ef21cd43b887e105ca1aec8a183410d2a23fc1418c1d180e05840c38589089e14fa141c637181109f65bb863716dd09ee00a8341184a072402b81ed22b61dc48fe8015014609ec0b08c9c84f724645d142438d063cf20f6c33f002a2fac1a0833f03762f1a0e4c015168e06ec14141858a3a22ca083c3490309015e083805715d904b634986070d4d041e087810120ce2e4c02bc10120ce015c083412782022bcc0879067177d015e1a08057024e043c58941278682015c16b8c1480af09641a38309068e0bac34a877f0f3a20ac9118303060a0dd430e80d5132100ae15081c9048500560518127025a00ac02b80150202419c13d827d03da0d1c17f8773235e1e2487f86c90b2e159c9b08db701aa17ba0f6c27b0202419c13e834705d607b4087877f0f3a20ac9118a5084fb0d1c3648311168209f459c4311868e0bfc184c78902ee5342152c493088909ee0809067068e1b2413d8b3f166e09f6a0d827c84f709ec0878c9884f70d1c2cb85671d5e212c3c4830929a10056015812700ae0d1c17586c9067e005409680a304f60c4417c87710ee644143be91fd0f3a43fca688e3d0dce1a64a1a8eaf20d2490424282a5028250da188cb5b167e0584411878f10a60a1ea0d8eae84f700ac0938057068e028c364801506220964075828704f62d6417f878929a222641a382eb0b2e16642b3857d095e4e6c9b088b5052e213442980d5028220b43c087a325d6488c39342ff8d92212ca0d939a850f1a541a386a7105620a42cb8789220a159ca68939b02c22d0213dc259002a049c0158057278a03ae1a382eb12660be43b8877b0ee61df48fe88330f3a2c7ca68922306ea0a6c0c580eb02820354393920084273c040aec7710b2e4414a05405780ae049c015834f0ace0cfc5fc8b0112423aba02bc33f0202419c495402b824e0cfc1a080a3062204b4015833f16d100ae36486cf0056) (q (ReplayFast.packedGroup 6 0x27b631f904493d31a2491749d788ea3c32433d3c110cd274e2ac8b22939f01441e549cb8ab22a7226dc02f07d6136a4e0c55f151d26fea858a8a9373287c3068bf0936322cc3dec1770f7926b62b28c6893571b1c364828c812309fc048491f8aca247a4d4c4d90aee473a4d3c6e111c9268e26c91ce933f281c28e8a02933b2e8c28e8b9293372eac2ff8bb09323158c2b28b20931f15945c349899756261e3068a16921f243ca084985a7ee2eaa4c1c5630abe320a4c0c15701da05524b4c5651371258e1718b6892bb0a6c9b849598342487239cc4fb0e7221da4a9cb430a3a2cca4a6c6950d262ea236dc6730db525261f4893d0cfe04cc7e7851691e339cca8348e98ac623a245fc8bf11e2317a13dc27b0f6d23e647c85ff0c1a28b24a2cc930a3a32da47dd44911f5250e55b855d1595250635083e909a2184c83344db89b6505249ec6a107d24afa49dc5630abe2e3a49bc5650abe28ea488c563122124d69f48b909267159451f48fd91fa0a32496c563021e39ea495c2e32a51243e6488cb5121e461a17bc6a305ed249e2b28c3a924b1904a8f487d8d1a21f2491c87720cd24862b2855917090f1e83383c707d6184a48fc55918b1247634886d689bf1dc43be916882cf137c0b3854e874f0e9c633460185c607cc8da93df27c247d43b886430ace04843be860108650876111821c9233022423549118aca28da2b9c9110ae6297a488c607196a1474648421d843a0abc146490f9922156c65a456b855e15aa481c0ad018212fa47fc0ad011d23f68b9829091974234465913a91f7274428e89c491f330ac3038a2a91d3159462948db91b623a2478c56118fd23a653386071981236e2ff860d14d52356568808518d1135ea8c803287830f0427d84f9077221da1e0c4d509ae21dc1e084fe91a70a3429c8290878f1fbc1e38d0884d718ec13541f58ab207d2468c5990b2e15e425748cb876e21da461d10323fe490245fc55d0ab6314a44ac33f29050bde32882f6822f03bc08b42f7970222544158773188e2c7417182f703de28ca45dc77311734d9c83341ed86a651cc2b4816103da212a45bc577136122d617182f90ace1be43b8410d821a3132456c353220a47f4410856729a2056449d410d8ca20432288c35302c2227c2d78826821b04345e68b81189e0d4c44a8db71056159c3c494d102b224ec288489f82c2156444f451182c230fa086cc4d187a2f346278c4717020bac1a988ad0a224bd4306810d021e3c0429189330ee21df48fe88b4915b2f346278b8105d61a4458e810f1b9d0e2e370838a821b18341a982eb0d221aa447f88ad105620a408687890efa22d63928b1e915f15dc6c548a98ac21c8a44fc83923fa208a44ec8d91055225635392250d2a2e0a445c6530caa030a247c653264e123c70f48878522450429c487f8d0a25921eac2e307a91bce2ce86930d061bca43ec4d10b4503ce07987ac82bf02b40af487990f221f422584491d4d21f685084511d5121e675590af089a428a402c3a30b791d4e963828c8d1f4c3c2e8440583d6389416388050ea61a3a00bc0170809137e00b84de86fb005c1be47b1802e1ec243bc017110d0dfe00b837e8e9b005c3a645a1802e16822d1c0170b4521d600b936490db005caa0486b802e43e2434c0172051219e00b93c890c7005ca3d4861802e515a42dc0171ff1214600b93fa8957005c2554835802e4efa40ec01711391fe600b929c8feb005c94143cd802e0f3238fc0170e3d1fa600b92c08187005c06144af802e12ba019c0170065135e00b84d6837b06f42a647e78c8243023f2c72f1f351f860f7859d05c648bc81947558b3e1d52393c33f0e4d1f7e128937f01fd03f600b80fd07821f0207cc0f9065e52e207cc63d0882039c317859f1d41026e821867b013502a635b8c4e8137110407394e90a99019600b83c7297205ac07c4063802e3e1a030c63f0da1008e1dc84f88043037c94a4017912a008c48887e100c61f7c00b80a900ca3a14010936d0236026c9a880612316222c45f8945021a07bc6cd8ecb02863bd23f0d37700c71f7c00b80a900ca3a14010936d023601840318ecd28a51f7e03280a91d0a21e23eac56720150196032889485ff18dc17f47d1844a334a3e6c63f0c59019603288e88f1b3be46d082271dd101963c6882b12ba04b44a9806512c51e363c683130ee6253408088c305c60bec0f789488f1b1f343e8887880c7018c7668f048cef180c9d740b7a93e19dc27d40a9816e02a4186474b88ea0f5a032c06500c24adc4ab85670e95171686c902d0b8a433a37fc5c91fb102a605493d685ff1ae4a3c40a9a6a21e344968f59015102e617182fe815302e4054806305ba1f54a4989490dfe0e8c89d8895123e230c49a85650c6e1ae42e846ff929202dc030815102020c3c37f88951186254c3ecc59d05591bfe30a86fe8fab17f441888948f1b138ca4946d98c6e16748a240b78f1a02dc3e886d90f9a21f44368f591a124ea443583a310ea21da36cc7d10faa040436c88788fab02dc3e8895d256e159c032806112ae138c0aa806500c6008400b811b10fe3c4c77d874b10ee17242e28fc68fa3018476747cd80c205523c6c06102aa3b3c43440b7a7ae02e48868615120602dc1b6806311d2258c4a98895069a469237fc06500c61a7437f476d856a) (ReplayFast.packedGroup 6 0x40d47b8882b148e1dcc4a946a598a24f1c3528ab125de20b4397899f0e461c4c4a2472f8e462514184918e8d4b31449e386a510561dcc3ab89531f461cba4a9caaf14f6254c31c8a89146f28fc53a4953a96e2c9a3abd3c70d4a20ac51d8a37148e1d5c35b8aa914cd1cbe3fe8ac312a61cbc184918f18d9254e4948b50917f349c69c822719c922a645788bf01761a8ca7e88a90e462b645ac8a6f198a332432783d4917f23a4488930f13a520b645f882d0d4e20ac3b9895317824ecc3918a6697832f045634ab1955e1a9c28e882b0cbe2ac43b9882d235e2d0a51bca3b146e1eec5004a7b8c6e2abc31d8ac70f7629ea601c1e91fa923b632188ec976720ac35392251765258634189609227244c50048a997262e244548bb689e332a42788c9697ff2f8c2788bda97fb3d9c59a4929821e24a47ba86a497df043c9f288e697db239c55f4be991ce29325f3c90727652f7e7f48e19046241d25ebcdcf276a0b945b449218d4e20ac3b989210bbd2f560b08b3c837b110415a80ff0c52126405f81bc97a3343c0854bcf93da01341384bcb83d2164a490c9211e02274a081c441056a18a4312848d02050c867dd832105d62bb257dc51f09e12aa63f286a5222e2b0a544c6370c722a22525c6bb0bfa0d4c8c9864316e653f24d6d22510521a4435b891f0176177a44fcb71135a2fcc5548bae8e4b1adc34186c30f1e1bdc41c8f710d22287450a889f06a654c452a913f115a159c392491f923e2bec47488ad131d0f1e4a083c68e4b190c2fe82eb06060c1410085c302421c942198523149527d634886b7244a177c41589f525e618dc4f74bc99dfa36941138eec93eb27d431d8a3c9587324c6478a511c4a2b0a5e2c0ab27b10ade12782b68b1f163c5364bc3932a2c8c5c193f89783147455e49578ba6255a16ec0a701660b747d54bbf92063d2a521cdb90b311c6638c90470a2527e6521808513f1163e2c78c348123012c0484ba19742298a5decba517552eee1128302977315942ac8c5c974f07ac5ae46d9875e1b625d2c63717112e8631b8a40948f27dc31d8a409477296c51d8a4727ce1f9254ec6b90d762a725cbcb9715ad2a2e2af8a8a96472c8c65741a184a20682257c4af084d2e7634292b297372b040428c56972f18ec6374b9593da01241384b8f995e18dc630428f80760a3a5b8d57f16e12e3632d8b5c971712643144ad38c722b4a5c2c63902c22b12582c56316092ae62b1855915712e0e59186390a3a2afa5bfcbf10c722a7a238c83b08e243fa5becb910ac22e1a5bdcaa70c7230b25bac6370d852dce2cf93ce956318dc31c8ab088e308fc0ac847096e331a431d8ad086731adc35c8caa83430ce40d0809696db0ccc1b681a18666068419c4995932a2b5a591c63915911886211859880c7169c031862100fe2c8a5b5c0c1219517062e185c120492d8e5b58cc28c4b02b405786568c43018c312862101662d223adc6990dae1d6c4264aaf96c618dc31c8aae96d718dc6374b679fa20a325b1cabd0c76314a5b0c5e5175d0ae631e8eb1057218aa5afc8db199527560da81b3184d26be4ea81bb135d26f64de863713b52d7634290ee9697325c28e8cba9693169459191490cad2d1621f8eb0946b110c68649bb8d762fca05dc0bb159a18ec63349958c72330a478c6790cfe489a387d2f903fd0e9e1d38c8a87930f242894413932a082c4dd440d8b32165c06f848b097910264ed83ab13911006478938c87ef28d42048419081a104c713438187ee0e04200870e96834e0c79283f91e552cfe6d18dac966f3cc49718f229663167c4384b2f9b3608946ce4a35881228d420784071c8528d6715841521c914ae2958ac10a4225fa1e4c0bf25d900be01783c8882f0bdc51a4409882e2cbc204840b1c8d2cbe720841121f523c632e822711e12c962b292f288db18f423645f98bf22c920a1d01d02863d3a592d0a91ada3862007c00f0c590ae615c8256964718b4317808100c52c8610588f09633391c09f8f7c882f43a487184171c511d9e3b393751bc608ac7ef4767a01e1d9c7e64b1580a20f22588cfc51d1e098480142a785420aa4153905a8ed7034414d82cb0ed6480c903947c961b11444514b0b807200dc00241c1819e0702387c3810e1d17e62fc8e1707f6384a2fcc4030bf12c260da8cbc893f127c6374b058ab231e24e9c56513a52bee2b28bd095e3158c2ac8b2e95df158c2ac8c7695cf05846504a538ab2294a56fd46302ee456a56ec6370e452b2e04684b50b3120b694c8b9085b71a9c415882d0ffa0b6a554c6bb0bc9199633284f4954301fc03d8292951f15742ef4a8b8ab2326a539c559167929860bb883a94bb15942f24a598d2a22ec3534939809e4932101c203127122ee45d882a947f07bc8d74a31a9860a32516d50b16112576115895c945708ac83649eb93d627fc0f58a72837306e410489c8878f1a8426883c6945315742f24a278d12523a512c6a30219129e06c84a6849319641244a1187e228424ebc0d713ad0ff606783fc919721bc46547df867e1f7a2f7c0750bdd0cbe19793ba856f0adc31642db8d0a0b6a511c059238d1d7634f875c8e9b0c9c3a64a218906554a0d8c29f036121d603d887484931af4124435f85860d7a509c0d52b6900960c8802481fb21bc07e4a11882e33aa435d55b10d5)))) (q (q (ReplayFast.packedGroup 6 0x198c6e74677aa4a2ae2259c6030965078e2d381e282cf006c0b345f78d1a4b2226ac5a51689008e26a80228a231ae4288432f8d124182194c329065d154e06b913082cf02c40b340f98d121f8204dc0f90135133e03e874c87ab036c43a40f381e642321c5c63f266a3f84431431d91b22bd213ac6371651092628f8928840754944fb416983d60732082c5651139007e0f48acc803300640b4860b0c1a04142068691040609d43518683003e24dc51284cf049226e20b4c019081a09d435181050032007c101934f0d6e05a418e8a5b143a28540f68a5509a62e849fb431d82d21a8c0828019003e17f43088a2507aa53f20b4c6a3020a006400f820304ea4d3c2fb831c803f226442c825113da0b5400f94fd0b3e259c29d87211116216c0b495368407006413a8105065a103435b82030c1a26245268ba11255080e0828019065a09d4474838b063a080c5d0431d8d461944348868317e20926525898884071a4419682590c0e2fc4124898919160b943b88353021e44143be91fd23120c7458f8203111d0e2e08280190bfa1a8c5e794fd2812194200cc38b003209d42a988f714dd154e31b8c7087170064662427397d6212452f41a58ac21a3a00cc275003219dc13981a50716133e31b84cf174106969128829220a20ac3f187890ee64d3c3918b8f0c6a0b9c8ad8101211a0694573951d1f7652bc2a9467780324894415877304ea041433b871307151c8607f853b08890e2e391838b126d1c4e5d08a3f174919de33b86a5979e2e5427f4677a69e1a4435b85df0bef2e3c3dd8c8a80330414196801904ea19dc2fb81b9205d1a3e31b93068cef23a434886b70bbe26f496c8c8a80331a4413a801904e6419c0808bd684e709cc33b85f7099f21245e94273a44a20ac3b988e90e46092626782e680331b84082834100321a346c593ff1262159c6db834507120b4c13987e9066d00663528275020a17dc351885913da2f3c5ca82d3003a006400f91c30492187c34745f7974217da352c1050d4621644f68bcf172a0b4c00e8019003e470c124861f14c61a3e31f8341117e449a33bc6370bef23dc488872284eb2d6435191d1020a2d3413a8b29268e2b722b9c3450c86225213ac275065b1a34555427593222b74594424985a61b840ab88d1065a0dec3ef41cd84922e342ef4105839a09d4082840da7e23312082c6b7079a041430686a323a2262452085652629041605d86a30bfa194408283d587d21b6c59841058d46474447486830d6e20e488286c30ef61a44351859f0ca217f435083e916e61b6c2fb864329861b5c1a2836b0e4a437c9d9944502090f364bc8acc84eb0f543418275079a291c2b986b7244a20ac33b86b713e627bc51489e6879b0f5413a83cd16e20c24206952516b11036124894309362a0a1e6c3d5079a09d4912882b27621adc9a392f2879b0f5413a922510561dcc35286b7079a1a3c53a43cd87aa09d4912882b0ee61a9434886b7151e197c9b98a7884eb09d41e6857284eb2194912882b0ee6103413a8ab2881b489441587730d221adc206863b151e197c5a191af173d1036563855d0e250f561ea840d0e7215ca206c7210ae6291c3489225081a20b4415882907461ff44fa9067123e04042da86670aca373c50047218e4229444fd8a67148a286c50683af0e5e1f567c2938a8e43291c35b922510561c843ea93b114111f564f789e513e215849834721947a29242b089f487ab0f5444f830911521f541248b2510561c82454c30904922dc454c8a5d156d227e1ea886596a22ebc5e58ad08fab549459647218d4e54947b643d587aa1c84912882b0ffa1f549ee8864905b1a4435b913b09fe040449047d58d1a22a420689ac8e4348944158773105a1a94390440d9b161f54206482d956602eca5243d5a44a20ac3fe83d5105a4ec44328b35075e2ca2416d22510561dcc13a863b0e4609d42b08b7d27662cca1ead22510561dcc1ea86a511ee1c8c53b856114e90f5655e8ab30ac21c4a160d30f1321073635194fd039a0b041ea85728cef4ec44898a068ae727ec533952514190f5649b89f4879b296c51e855d13e90b069e382c116e20f34184921b16aa549456a43cd96a22ebc5f38ad08583489441581cd01760b041c5c72311ee4d1a160c0bb0d6e1a0c9a7881484eb2c9c9d98b86839b073413a8a6714d6286c506923107a909d613a81cd0d460c4c1c58b5115a2277c46a810903d23bac04a8e8284eb07343518275058219dc1c5c3090c323faa160c33d079a4ccc1c542758ae607345b886a320ce040413a8677061220b4160859d199120b690d8b548cef073444f4275881a0dec3ba8274839b15cc33b81cd0e73291c912882b0ee61adc41687390a1a2c94500473992d627947c089e6839b291c91288291b16159c6db8345081a27d448f8933039a0e8c2ac8565227628e233bc6770ae51c8647b87230aca29d233bd22510561dcc3fe868d11b61a9447b872313a644ec1d1867710ca29f2206cd8b27fe122c370833d2a7a0e2420680df24e21fe4a9b83330e420bc439c48dba44a20ac3b989ad06b618d4391898f267e4ecc56648a9935a20b431a835a905b489441587730e46263c4b48f81267d1d5e14f84a48e5f27ec53391b5141915ce45485728e2702ec39146a58c722a2431b8a368ae7314435288db0ae6) (ReplayFast.packedGroup 6 0x2c5c57987b704f617940ac846e82cf03f40b386a710561dcc3c4817b2a4a09f405c8aa711ce29840c18a9b06422a8a13eca99150e2b7c542417b81fa059c353882b0f1220a40828aed07ce09ec580883b170a05ec13e43e78f120f9c21cc47116010f9e58b8af316f61adc4568a2c84f709ec58b42738b3a27a20b3c6910d2a15cc7b640fda826041407e860b05ee3d640b3417f8bfe1a14a088cc9176232942888bf482cf041407e860b0b56226417b89a70b6a167c0b3827304a205fc29d921510b6215ca9b904711e109ce4c186a30c1a0f9c4ce8b4b23a209cc52b43e797ca1aa49ca882b0b5a16bc3e784f117fa10e45ff41678b3e18f404d83e7088210f4103800901ce093c0198167111612ac48c45b58bfe243a2d5c0fd0c1604142d585b51eb20bda2dac46301fa183435186850d6e260c2da8b83133a1bb48b58be923a1118e2318cba8b6b40d47b8882b0c721dcc53f8bed152916ae08280fd0c1616aa07ec0fd16b22edc2c981ef14dd16962b992310b25166e31c8a7e8ae7549454c427d8d0a2054997827d03e62a721f3c08b077a1f02160c64312cd0616a8e88ed1235026e22080ff0fbe19ec04d417f84a2521c29d921510b503f60bf922510561dcc07e82c1030a2cec51f855f14a50616160818501fa05fc9128829220a20ac3b9832111720f9a139c27303da287a1f3cb3d168e07b4a8e94730ae62c02190d22510561adc9798773117229fa160c18501fa05fc08282c1244a20a48828b9911d62e8ca8e81b50c86266442e845712450b0616089c127622cea160d22510561adc160418581fa05fc912882b0fc61f3c3b983e7030a28fc5f44185967a2cd45a387bd030903f6082863d244a20a4882882b0f121dcc348844101fa166c269900d2972159c0ac917b1f8e0d1432188950c5e08fc1908b69160228fc50f459b81fa05fc1f3810509b24894414910510561e2434894b9208605642b3882322f63f1c1a28643112a2fac58087bb17b50f9e49d8aed1726267449440fd82fe041407e859f0c76134c32d40fd820a11040bf863d244a20a4882882b0ffa1a44081867b0b3616942d394b92086159c8bd83450cb6198c07e86c10b6a0e8c1f3846d09fa0cf4024886a81fb489441488ad10561dcc35b92f30e462b4c5bf8a7f13d20cf40b5886b01fa0134855466395da549454a465b8cb6260c912882b0ee61adc9798bed14fd196e912882b0d6e24ec160d2f3152905fe082863d244a20ac35b86850dc205fc1a08931065a444c337863b05822c1440a42c1820a05fc31e89310cde1b841a091130c760cb4912882b058216ae4d382f685831f3c3b986c1058209245268a3f17250b0659e831d166905fe35b922510561a141608815020a1dcc0bf859f0b5615642b186770bca196c78095250202198a32dcaf70cb62be233bd22510561adc08286772a4a26fc32d8a8c8cef2b94571865b89a618ea2d5c6e10c7a0cf41ad951f0ce216ac31dc2b52086190ca2045e5a44a20ac3c48e692a2a190c11f926c82ff1adc912882b0d0a0b0440a81050f121dcc2f285630c76196c7809525020205fc4118663953642344e5465b8d6e48944158685102a20a459a8b01115a29ca31dd22510561adc5769525152626fc3798a848bcb1b8431e833d06b6547c33781030b5719dc57842c1820a18f431c922510561dcc4148691152a29fc5f682c10d1a0d6c54f43c784a2259c32a8b6c863b0eac57d426b858609aa082c31d0c1a0414520431d863a02ec0f28593017607945d29372863b2ca4082c31d020a159431b80bb03ca1a0c4c4840d0d6e434218ed1bd020907361728962820b159431b80bb03ca073205dc1050176319a0f1c2f103c50c2641587730f122b7a173c72316c103ae4299088817702ec07542db8d6e26ea075c2db020a229205dc309017603ac8338101020a1a8c17383c70aca0c721e3c6b70d721aec5f98b5f19462cc41e385e926f60bc4465431d89a22612173c1050172263c12140eb820a2d3205dc30905b618ec13a9067020204145d58f2f01d602ec35282e686130c2408288e9063a2d345d58c8b05c654a435b840c863b1c8c647866316a10c2616d863b020a23a435183090bfa0c7413a8c8b17562434087851f11ce03ac17b877317e21e7442c8bcf05865024a028b5e863b04145664309820a09d4184810f01722eaa184c10519150b6e00c810518590b068ad9103020216ac51384c509f505a6a43918510b104162f28169261e0b6c082860d0582274c57086950d4e20a441987a3165a22b41a68af516361a9453a416985b604142f2860d00320c2434a86a7105620cc3b987a3147e0c740b4827110b2036c16192ad0cb60dd20b4c60d14ea1a3c0b4431d8d0609d418e430995c22e9447b42db820a179400c8b6f0d2a18345838907147d04162b286370bca183416d83af039a1c8c47b86370c1a041418486a51671179652080190c6e17942ff85650a961c9450b454b8d46152a392ca6f112e224c32c45e58aca179431b872305b6090c1d183af020213fc52845e58aca18dc16d83a3075e27f450185e50d7244ec502465b868a225232cc6830d6e0d3488f81af036e258489f829f090a39da16dc68305b6196c32c8964820b1a0c5818f6d020a1a9a389c6b70dd909d613a8b4c8d1f18e431b8a748cc7043c121c2430cb2)) (q (ReplayFast.packedGroup 6 0x407c7c58f4f0f7a3f1413281af1c020b2a3dec0f506ba03d4053850b0a060f5c1c687b08e33060477d45a5883a02bc1ca914f01be401c14f8deb01ba3a3c01b80731a5a40740a587190a123d3c2d2847f203211548908577097116960c68395018a029c511813b1c02038c30585a48e3337ac80e80df200e0a7c02c80dd1d1e01cc06280ab203e16242428191257605e429a87191f151ede6f585eb028a4bb477d47858f86360a3b6cd010da11a0e47a8e2489ab1a0c4b844cf9f7e2d5a197c4c7021e0cba249c341290e094444a87df09aa0cdc249912f099d1d361a0863f04a222543ef84930b77189489788fc85f70bec40187790b7619963e986648e731154890879326320f0ca658f9521191ccea1f800911790af615e8223001d1c3e38783f68e5f176c15e931e8e370074a7a424780ee091a278cbb500122eaa1c2c4f115010b460fb8d2704d354141349503273e2a02135d271071109a65329503159d02a605482f71899042683f915a815304244da80a9036a3102084c0a918823a140dd8c008153042460080a906161c6c30d86b4815326d4a59861b01522cc483387ef22c502a658e8b8101520b8c7c087710efa1a7c6278699060a048445b8c3f0ef21f4c61e8141110904265c086dd188e313c5198b1d03de506c9f040a9989e2e041a68c0106a62f3419e8ff505a22ab46278b81069a300458e8353179a0cf41a28c471876249c04280a9136a042439992cb04d102a66238c4f17020d346008b1d05a22ab40f98353179a0cf436f83450d0a02a4185826b07090b466278b81069a0b4460047258d320c0ca1988208e4707a479a46f3a7660b1c91446ef8b5a30b2375cac5058e295a2ebc5d7152d19360ea864c8db3033c03846bb8d7608dc11790088d77380c1168dec8d4b1c2c8f586f10b7e18621ccc0ed07321ec2347c5fd22191a1e4f589ff161e07a45524683836a06cc6124677957a4964599466380f6020423543818a0217720dec3f70dde0e02081c63d037a040a32dc1eb14310f460f983d08cb31a246ee463b8c0616742e7460d87d21a84309460b8a0e14048a044a384da07da0c2c82b10521f8c8828184889311cc224917c87e70fcc251433b807a3e320a3d3a5028e052c19d460181824a1a145d4c31c420a2a017c01b005d179624686568933126495c45b5a02e120480f45ad94c60b1c56643098f0a232c269801d22820c222d5c48d0c51169602980328ae71adc35c8ca28a6f14dc5a8454b8d0e1a2459a4537821e323a288c25111a513c60878ac089570b1c53f449f893e472c4fb449f83d607cc50444718c7227da17cc2f912d607bc4bb446f821225fa231c16111c5113e5a08b3e887b32e42ae8c6e887314849be43e78d0a158436c43d58c7207cc5ae43219972127c626430983c22d9a17cc1f312d906ae445926c8117022c1de81aa84fb167c44593ce84f72e2c3154271a4921fda0bfc915207505a642e926d04aa00ca0b3c61f1af1041e0188ff6820b108c27c40fd83ee0062075c639174d00ae86685c92055002601580fd01d618342ff81052826041c004816702d20b8c0bf817b03ca46bc3b8877d297a103412c8f3523ea4f7c9f0818d0c860a7c24280d512ce25548c8417f82fe09c456c8ca90d72156498a42718bfa18041e6417f8bfe33244a8895515a632942ac865882d346f40154009820e00ac30582f701d617fc082844101363d640bf816900124194231400985c61adc13880090c8642249ef884b03e61dcc5f642718bfe2b4ca948c9082d323144608b5902d22cd42b1865882ff0414015860b05ee3d64075809b15da2a545db89350c7207cc35b8436820f00ac07e854a81d7041c0b386950056182c51280fd020a1a140bf859f04e203ac5f289b9068e09ec3758ca91076209c2ac878f0b5e1b0a13dc60d0d0a144452b40eb8b3e039c11f89b921fe03ac3c5878522d6239c64b42718d0a2f1c61b851106a6307c15a80e70c8608fc79f417f81fa041c0b3802b0bfe041447c8bf502fe11c4220878b0a6e45ac4738c9082cf261c01540eb88e203ac15a4107820a03f401585fd0c162894576869504e250445898b0102ce2d6459e83470f1e041c42985670dae190c39b427188825044589816716b20024075c78f0c8603aa0b4c639013629fa0b3c27b162500ae07e81050056059c0b482710b2607940bd85a484e3041407e802b02ce05a434a80fd0d4e20a43be82e3297a549441987a3220a20ac3b981050b2628fc0f2817b154e229c7579405121242220bdc33f04a2216413884d500f6022c41a886716d60f520b4cb590d2a1a9c41987a3105244140b48b13280a4224161864310b2113c22b853882d31a543538829220a20ac35b8b1314fe3abc84492f30ace190c3b68a7282cf2edc07e802b15da54945bc9225105620cc3b987a3152a059c08782d71725059e17c815b85fa0b840f28168805703f40b3825902f609f434a82e30b2602e435381ef105620a44198789220a1df43d1802b14c22fe434a94bd280a4224757916901aa0a6c24281af11e64642015c6950d4e20ac414877d01722f1c61b87890ee63e04171869506a654544118b1f060a00ac0ad8e8d0eb109f60bd827d244a2eda13ec27d16d20c245db427d81fa2de20bdc0fd020a3db4353882b0f122bb40bd827b88722c045ea883a82f7) (q (ReplayFast.packedGroup 6 0x1f747af8dea83bf036c0ef8245202e0fc480e901b09c61f846f58f5f0fba16342964257a5d63d3a122c41f1a11086e4098dea83bf036c9e9910d29fa40820b6c9db0bfe278a06dcd0901b600040b68173890e12fa0b6c16d07e2036c00084bb202e4074271901902e6407c24584be82e70e4c3f0835482db12e406dc00101b6405c24493b881b7342480e87e108c2115474780db2031050e9758f8a81b737ac057c40301570e4c23d93811025009622383c28007112c25040018156000c0578e8f1bd6036c8038001203e05b480d87e90286400c01282771c021b6410d87048287016403b82990aa500960578e8f1bd6016406d90070002407c0c8816d2036162c23b80250cfa19e433f80c5015a34b40ef82570dce0cac7c5901300ea0dcc8d940a782f205ca001c1370f6d0006012816d2036000480a80031bd6552437d87050f5247343e58819202e142480e8f4f25d63e2c07d858d08923aec80c4003826e00942f580f71d7100060b6901b000211e423a84732046405c80c83650a123d3c6f581431bd6000c37d91cd107e4bac0718ebb1f15000e6f587e910261b6474780db1325000680e8deb0296000401287e902da406c6f5858d00063d3c07b850906ba405c0288f5f0fba14b4271811c800705b480d80030e521f2c6c14003831a00943f4816d2036031441f92eb00063e2c91d8371014100068098deb031e00047478073004a1fa40b6901b018a016401b901d0142215437d91cd0ff6211c1a58179261a3e2c7a7833117c100063f4816d2036031406d8deb200e0dcc0c7901d0142000412240a18b1a052c9028854804b05b480d8025014234b423c847508e6408c80b90190a02141c74b40a1a03a37ac0a5816d20361634ab380a1202a37ac012816d2036029c6968003007200ec77d8fc5051e408c192901707fa3d3c285850307310c960509015015e3a3c06d8deb203a00943f480c50a120d947a78993031a114a147c003000e000480e8deb015e3a3c0a5816d2036163406d9007004a1fa414f84a702761f1c7a791eb0a120f5c80b424580b2284c3c240a1a03a37ac0578e8f029605b480d858d01b6401c3f4833b0e021c1439e87cb0fee02840e0837106e6503c809418788e64062057cdeb006e407401287e902da406c2c688550e0a1f2c0bc8f8b030e40541228447089602ba122c7e902da406c06280ab0302128477d84730b49061e6f5901d006e1fa442a87050f9605b480d858d004a02ac22481810c4d05ce04b8f8a815f53ac80c402582da406c80f80250b0e4072012d01f004a3a3c6f5819102da406c23b87e9018a02bc0b987c70fda1284223844b08a2406480a92e9239105ce01b87e92406208a04fd1eb2b35009604f9017203e009480c8deb02da406c80f818702e640520c3c4490f8a1ee44174173a0320e4c0c880db200e017c0b6901b08ee1fa4062818720060c940b94187809a406406d816d2036061c9278deb1c020a3c7e24187872605b480d84770fd24e02012c0db200e05b480d84770fd2568c02f816d203611dc3f487c70f8647ac1228dd70049027e80f84b7030e406404f8e8f048b036c122409fa03e12dc04f8dea848b401c14f8299048a408a04fc1872032027c0b6901b08ee1fa406287c10df61c143f587cb2a451f0601b87e91045061e0b6901b08ee1fa43e087c70f8a480c3dc8187200e036c7478deb006e208e42a901c830f0a7414f901305861fa46f588232042264c4218187026e17ac92a8efa9047408c0b6901b06ca20bc80a47c18fd205b480d80c50942112c74780db2b46401a25bc16d2036407c23b84b71d1e036c80387f71bd605b480d87e9018a1f04401c0590f8e1f0c9018025000201aa3fbc7e902da568c80d44b7a03e0644039816d203611dc3f480c50fee1fec95d87c30a6a1284223844b096d1fde02c8dea8fd305b480d901d0f7b10546f546279df616960a79018896f44b480c416d818a037c06e8e8f1bd600dc2d290230fc205b4035810b082e51420b6c5a5204637ac0b6901d082f103c20c8403202a40841b2901682db1bec3d4920b01ba3a3c696816d013e02840c8818f0316063480f90131f163d3c5f095970632400c90f8fc50f7a142480b416d81ba3a3c38c901d0df61ea42d2902301ba3a3c06f9007018a02ac3f4816d202e02a420b8423202a4d0c80f814f82f23e2c077814e882f480c6f5805908564484313900302e616d40bc85451f150916313900282db169481180df073a05b4446910d1326105a0b6c7030ede1bec90585a52046037474780df200e02ac21084b71326189c801829904ba217c0bc824506e225bc7c58319130205b23f4c6fd0e12037474780df200e4064aac90170152107480a844d1c2a24bc12c825d1f8a24e480147e19bd61f060a5901c8b4b40742d2901501be401c14f8deb00b20374747803700e6031420788550df61f0480f848503221fea3e0c0dd1d1e169480a8deb006e103c42a87c10fbf05e47c547c18dfa1c2437d85a5202a037c803829f1bd6016406e8e8f006e01cc06287c114261fec809818d1e9e03d43ef844d292240623efc08704ba4c1480147c1815602b4053848308fe405c80c8f410a8a21448ab45a581be401c14f8deb00b20374747803700e6031469685a5202e120c80e840310aa1bec38187a90ff61dbc0c8818b031a) (ReplayFast.packedGroup 6 0x408c123818b031a3e2c7a780f51d71023e0018efb00d202363df809080d340740018efb0fc2406c2c68deb0072559a020c0031df601040558e8f01020004034901f092215140d180c31d7605c4016801b01f6023c046948708ba092c19f82b111a5045e3e389d680d310c408b901b1bd6034c034411781563a3c2188117203e37ac0678068822f151482b4069a03a40640018efb1bd600e43f080692bf6406a034c001090e01a425f80031df61164048c1811d1d01a680e8deb00d212c422a8277202901a62c2901d00063bec6f580390fc2024403486fb0e0247343f587dd08ca3d3c08b925f2029045e2c28deb224214d42b3808100063bec01c87e1000207e43c99021083a405c2da8a210ae2408c0ce8129202502466f58001022e07e44c982290122053e0558e8e822f161480e80031df600e43f09015081e13bca6d40db8c3a3d3a055c0030e31029e0018efb034601060bb8f8a800f552493784488007001c80a80a71e9e03b4001901b066234246f580db0155000e00380031a12029c7a780ed000e405480e8deb081e045a001c007202a407400185850fc21c043ee80411bd6103c2998007202a40746f5840f05ed010637e87a70082405c0039015000600041f884b1084237ac16690210d6a00f4747814f071a0e741f19019089a31ac1da414f8082405c21090211132000c35a84b1014e3d3c0768007202a34b40a7867f0cf21ec47e28229017616c4532414f8082405c000800309620b347479203014e3d3c0bc8f8b0a12029c7a780030f220a5c5f080011bd612c41668e8f018e01cc02c901f0b2e064436486e123da094c242833312b2408a0a1c48908421772053c007202a4074053840f1bd5045e3f08813015755c474740a7a03a04840039015000616143f08deb02aa479438087dd0a5a138c08c40418082001c6844041814e3a3c02080ab1e9d010609080410002029c74790410c820f3c003901500061f8469685170aee15f400a809722563e2c0d6901a814f0f3c00181170a2e15dc05341178082001c041814308d9010608b901908f600041668e8f000e40542268041071e40741fa80030b0a1f8476887ab0f5e1e9c3ee83b5001214ca08bc001059a3a3c1e781431e9e045c2da81792a563e2a0a1d01d000e40541fa87e11bd6204c37d87a92686407ca4887de822f4074003901507ea000c2c287e11da21ebc8a587dd25d614cc7c580bb01de3122003c007202e40746f58403022e406c6f587bf1d1e01443f088130df61c048e687dd029e138c08e80ed01de050c7a7414fa03a000c2c287e10a59045e0039017203a1f8400083fb029e1f1c9018117203205cc10d8e8e82e7116c166414f800e405c440901c822f40741fd9542800f001c6f540a78afa029a003c003000e406c20e8e910655001e0038e8f006e045c80e80030b0a1f8406d844708964064896956708ee15dc80f40db8fc2407420a88130e0a1f2c06380030b0a128423b8473203e406475d87de800f40743f08001059a1efc22d8447203640642398deb01a6105406d87c70f8a480c3dc800700d5045e3f080e301da03bc7a78f8b0326045c74792010e521f2c6f580db8f7e406c00082cd203a000c2c280d3082a036a08bc0ef0fbd036e223845b030e1282057c41d260101be896850e800701bc0018001015e116416640af9bd63a3c06d80ef1f1602bc1f887e110261bec8e680ed04ad036e001806f090e02bc06d8c4907e23a3c3f088130dfa1c240008fc5097e111c451892f04b22c4480392710ff101be037814f1d1d02ae076957080df02ac810889900de045c057842b1bd6405480c839100060fc43f08813018e113437d88a3270e1e9412c85b11f8a013c926900302f209741b78f8b200e408c0cf82b3108102ae6f59019000602bc1f887e10842405c055814f8092036c939806fa032045c80a8003015e0fc40378421203a405c6f5803d07065252037d019022e405405783f1204201bc024804f1d1e37ac7e282290b624e12037cf4f022e405405783f101b61f846f5803d00de1bec8e692eb03bd01be6f587e100de204c4c98229246a3a3a08bc0030002045c22a8172822f40640578003083a405c6f583f10fc21efc055c0ab1d1d000e80d901d0b1a000a008c7a9239a0f5c00892008007406c06b834b203e0cec80a8051203a02bc1f887e11bd60d5474781171026055438281a70f96053c80c847300050d5606b8001059a111c22d901908e612843e387c524061ee442a8007800e10d208bc0db022e1f7a1a5d01b203a161c057807187e237ac762819101ae1f843e387c91006480c39e881300e23d940e08e8f058a3f1491a9006867737ac80d901d0b1a035c05783f10fc2552438287cb066212a20d6c1ad10310cc6000844708a20b34747432b8c3e1944810432585c6137c78040af815e0a3e80a901d1bd609de20780a883bf3dec7c540af83be405c80e8deb04ee111c057901b08ea100c4eb87c723d6480c1eb800710a902be3f0846108aa3a3c057901884ef077c80b80db0fc200041e28397203202bc7aa8e8e83bf01448f980db8fc2036c80d901d03be09dc3de828f02aa26ca147c0db2036163480e4277a03a036c80d87bd203a036c80d8277202e138c3f08509203e161c29687db2ae909de80e80db2036163480e80db20360fec27187e10a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x5407d82852181002e6cf82271dcd000e0a383f103ee00e46cd8ef51d96033c0c680a100063bcc2c685330e7e0702001c421013a002c77780351de211ec00140a1831a033c77a83f11616028432e8ef3084203120d8c637175506b66ce8da100ba36c40d88dac81f70e34111821f04420a2c96d801d11fd03860168e0d043e0e3202ad32d0616046420a83cd00aa06b41e686df10361054996830b0232015419e869f0d160dec1b183611f56216407d842107ca216c14480e081f7383490994150a2e19fc26c879522ce226c9158279084e122c8958d8680ab4cb40ed81f700aa0dec1c640c5a8b20cda02ad32d0dbe07dc0ed833d10361a7c1f8830b0d1654f407d8055066a516413580c507190cde3a28516818b4cb40fb830b06e2003494787f9018a037c0a380391dea3b2c6cd8ef3031a2c2c05040558cfe19f417982f1282a107c1f0838d10d2003402a40fba65a07dc0ed833d06160cdc1b5945901f619f4a558ebb071a46c431941db8446076c3ba836a882b4cb4185810120ce06e21f7d21307110f2626e9422841f083c08c83ef289613441e44413966e11a420943fd882a02a21f1c40301510f561ae811885f715840f78637075e0bea1e8c0f7103d0f3636f869f0c361aba1e2c2e30d361df440389e9060e173c262812122110ed668484d109f6107c1ae43b38c861f321ccce0d2549009e01394ca8723043c574416d82da27821c6c78d165e08c41158ee4870702d42d0849886e720c40db436fa6ba385a1aec4d10c250d565b48b2117e90d2e4ec8b21132d0cee17193e1069a4d84112872486671b0c5ce877b149d0cc65488009152d0cbe2f08dde804f00b401383c1005d0cae2ce83d48623167451f81ef0c063e4a0f5c603058e07ac34142f99b4e3c9420a8f26855b158c141c10f045307bc17e82ad0cca1de210dc6370aba1742106c5270a42320a101ce01036f06dc12441cb85063c020dbc1b71d0a06be51781af0376297a0dbc1af14be06d44ba41af836e08a452b8203145e285c5368897141229bc10681af0202086a0dbca6f040628bc50b822914ae1a641a686dd112e28240d78a4d20ce165c08088b4835f1a2434c834d0d6e131c19788e7021e1dc43b98325220a072c3ce81af036e45ec84483750ade171c9a442f78d2a4f32046c23101190b3631c83d08517377c145400b81ba002a15bc40f23c90ace0488b56852f167c5a4404980922b2a147c63f056d0a1e2b18bee80c7167c031425784561daa125c3f10a5507f602981fc845328245378a17040628bc1258a4d11ce043c114424b94de285c1018a2f211a04047808229841a1dc453691050dba0a1a10dd0671499083650b82e31e0202e43b891050efa3abc84485fd0ace190c34c834d22d20c1410081210b8610cc5344203941208a41068203149a419c457810114ae156410d4203840609261048a6c8407080c74289748407138c09b8119040508a65318635001211c48608a6c84374f4450b420d8d6e29ba104c00914c5080e50b9067149a08245048f010eee1de440087d3296617f44578a5711661484054918b27fa29a4531820d148107e64c182491905077e1a281ad89261d320d4c7951f91069e2f18a6e8347276c2908c8a833b320c4c183ab0871064e9918292824b049454b418ba8b64b120c3d4c3232e0a320c2d09d212e100c70741779456383a0b9ca7113fa279c0f98a14829f0c445338ad103d22d4201cc2f9007104a632f81bb0d0d049632d8bac81eb008c26b40db8ac624a2057caed04162822055c4c70309029e3718060813312ac504409180122d32047c20b000101be6f2806e811b0344906803b24cd01e670e822b20f101c6a458e1c80d31a240924045869a4d7a020c1830dd900e64be898b03d225ca00bc0410072005c5318b4d159a07a42c98baa802f010401c849f002e29fc2c98a94802f00e40208045093e07dc16c8069162612ac00b406980720104a92404584062822020c03903ee0f348e8830f00120b643778c0314c500e616c858f03ee09a400bc30f1fa900466e28f7f04563e0a003c497091a1092001c40300d6004437d4001800202ac7478007202a000c2238f54800702ac7478007202a01340228003002e01a401c901b202e01041fd901c8083010480c839323d600e43a5901a80d30e5470240178072005c80d858b01ae010480c87c72269001e01c80172036162c02090190fc2001c6f54045802e00e480d858b00e100e680e8041203201e401c9015002e11f40c8808f013200e46f5828f00063bec01c9015008a005c3f083f100d61c043ee901d0b12491a01cc003011a3bea00bc0412032000c77d901f203a005c23d847f202e408c0348deb0072215437d91cd0a12036a034c0692039005e0489023203a005c034c4171bd5005e048902300d2404c0c7901d203e010480c807900063bec0008deb0072033c0578847014e005a057c05901e902460a78091202a40740948deb00021054201901b202e1184057412980d2404c155818f203a010480c807900063bec6f580590072033c07ad19b10a9024603490130556063c80e8041203201e4047cdeb00b2103c067919b23c901a680e901f008240640018efb000206a4034848b0fea400c0479015008a13bc1c88deb02ae016420780cf23ca1bf490187a707661134747807b0e3e) (ReplayFast.packedGroup 6 0x2be36e80ae816b02d449f8015298a257a05ac1bb016903ce3428b7481871b7449f40b58112241204bc59909fe13ec3df91210b2e1e542f740898006257a03dc2590d46005a032c05126d60194466403580fe020405980b51f1d006e00d8081014e008c83287ef20ce342400a84d10d1a01ec350859f166203cc01a407b9a12029c00d84550052419483390f30c2e16542be80970e4e07fc086401b814e1904833802902da01ec04481850af615f4061853d040e19d41be801a830b029c68484610b2905b60538641002a1a34235912b014e190423590650fde419c6848029002a134415f8e090c8205b403183510c62093c07a416d81fe19f40d040a7861e419c0148d0929964dac0b1936f0736029c0b68b630346061408641a38bd200540548339177204042fc94d502de45441709143056506161b3943f030905b600480ff01520d9c45e818482c70e549b540f3a282169c14740ef910e0a32057c015124a1d74014c029128234241df80291eb206e40e080af0012419c080811501e203bc196904d16c613340b140af83820cb40dc80291eb213440d1908d01e61eb405780f1209a0b6c0b68cc2834707041968d09077e0edc0148f59002a13440d182510e42219c33e867506c64564a2c9232834707041968029034627444cb89df134a07b44e641a39a12070419681b9077e0edc7ac81a3035a02ea0d1c1b5196105b69a7816d215a253405d81e5034505b60b689dd137a076a0d1c1a3171e09d429481bd21d606c20edc94d0bbd072e92b8294838307040dc8029001213da0e0d067005206e47ac81c1108a02ea0e0cc2f03662772053c0150d1a029a0ded161170e4d3405c41b99a1200a426880030d3e419c309841f061a1aca0b1c2b3039a058a014c0291a11050e018814283471b0c2ef877b133646bc5ee41438c7e169c0d14029a0ce04441db84d10e923d64014837d0372248a014c63f005201fc059886f052e050a0dcc63f076e3d6400a868d049e115c318814308860c2435085ba835b18fc0fd81d70347093c0a1419d806620d4a2f4163887a450a0a3c61b2219050e31682a50c6104d60de80a881f7127c56640f793aa26ba033cb190282019a075c053084d03862ce860301d5037e67f86d0819f1a9406640c583a214e2057c7952a3242c427d409da986388414640678296370a02ac7d52369006e10783d4800706dc001801b265a0c2c02a906703724cb4185898d013a019c02a90671b5e148459a409d8dbe1a74357861501510156996830b0d3a1b7c357811906ba174c996830b02321a2ca1887ef0229006e00180550dbe1a74357932d06161a2c00d8957013a1344833951729e5027605786df0d3a1abc30a80a9265a0c2c08c809d00ce068c6d7409da65a0c2c4ed401b815e1b7c34e86af265a0c2c3459459018a046406780df0fce07dc2cc85971d72006c1e8809d0baa100206fd32d06161b7c34e86af015e031430a868b023202a407080df1d72383401783d1089e17540b1838c81bf0464a2c80a91fe6421c06f84dd026a0e7c79c85890b1a3cea070c11928b202a42e9850907a23fcc09a839f01be3ce4106851b1389037e4e88c83173e326c10681ca819f185405483c3019e12e41d382f8819f1a7426d86150d16033c2848eb90af60f242278e0d097a175406f838c819f1a2c2ca94d5026a137407b814320710316a8d932c815f4cb4185810120ce39e202ac00300aa4cb4185869d0dbe1abc30a868b015e1344833835d2a32174ca7940afa65a0c2c08c81b9015e10bc1e18da6815f4cb418585fd015206e4057811903de1a2c0da82fd0ef21f4c31e819d1262534a02ac6df0d3a1abc30a85fd265a0c2c34580a900ce21ec02a81b9015f27242048563045101562cf84db09a2419c59895190e3600d6a18883505e9002e0f780058c0617b2001c3cd265a0c2c36f869f10360ed4996830b0006516408c84150d3e1a2c78a800503ee0e34938813500364e5c20040058d164cb4185869f0006105408c8f1528b2015436f8015019e0dec002800d246a020c5e48035018a2634057800b063609bc77040359dae3bdc01a831b1349031606280e117620d4c66440e1a2b61de439a820b17262eac41b81ef06363b9a062cbf504162da2002d32d06160464345869f1e2a51640028354815f507c57f4005a65a1b7c1858119002a033c1bd868b0d3e3c54a2c8005131a00d405780c4806b00d46ce40c596aa0eec57540a1815e2d4a002d32d0616046400286df002a033c1bd868b0d3e3c54a2c881b0bfa456c3bb8751014207bc06280591616031c32e8e0d026a02fc0c4912f03de456c3bb8751058608e440082d504b21cb415380e117620eec66440e183de00148c7820b176e18dc3a186451dc5033e1c480e1242503166cd823d1c1a0b0c1f740a1a8b204649c6945902320d2c01a8cbf04162eaa01ac14b1e09000e99680550616046420a86df079a206c2fe869f07e21a8c1b88147131a26948ad82e50eee1dc4400875123fa38f40018259002a00d4002828b0142107c21080c513b2265c1058d9d1dfe2c3478140c5800a07bc06288a305f618dc8c789c6818b00146cb8da71b5a08f46ce818d08a20b0c20981ad1a460e22050c005028e031428a85170696131426c8567271a0b9445182fb03ea270a01ad32d0616046436f868b0512)) (q (ReplayFast.packedGroup 6 0x349c6b18d710233339401d800d1aa208c414e86cd0d8a1a34365818f023211ec6b99551072e115467b89cf03021db208ccce5001a3544068817f03fd030e08c80c282ff100c6bc40e38cde1b2c2d5862a81bf0034117822d19a9030e061868b29fa030c0bf83e90bfa10aa061c17f07e2037c00686cd0d8a1a343658187084255346728d51007a072c3b68f511a7255ec37d80e3018609644ae40e3a39a05346828137031a1a3490080e31891072e0bf81870842558a0c3c17f0396061c215427d801a1b34365826d83a2530c12bc8d303ed061e706868d18921a2c06f86190b7e07dc12c800d0d9a1b14365826d19fa0c3c1898371026e0e2412b818719f509b634580df06261a2c06f86190b7e04dc0fb8259001a1b34362868b0d960c3c1b88389030e15fc69b82571a9d072e6718e0d0d1a15fc6248cce82ff5594054817319ca02ac01c41738d1619420b8c68d072e11541e540df81be04646ab416f8d1a10748f9411980a60034366868d0d9607dc08381fb079611840e540df801a1a2c6a28cd7007a04646ae861f0c3210841f885bf1ab2356c06f80012af604c637d87a91b75037e0068d4501a21b3436286cb0e5e3d446af80df090605246fe4119801a351411b81b6815710642078d688073359c2088d78804b00f401d8d1c801f07cc5a7400d807204dc00781f702320094006868b0d1a19c4098810304d205cc07e8009244a19dc41480ab220a0fc41f491cf134e159c4c1865f10424e8428e84c306ae0d6423c8d6f129e338a081c1031a3504c6006868b0bfa19440bf856b27a502ae34580a90c3e194428f8d788073003c0fb868b0d1a0c4c68d82690072002433b85231ab5003e0558025001a19c400780bf0716473a007c0ab001e009416a82d31416003436686c50d1619c4431893d0626278c66b83871e8e04fc68140ab804a0b54505800d0d16187c3288d5d062604c443181332a8e13040b783eb015505be63a80a88263003433686cb091d003e01282d514160034336868b0d96002400781310c3e05bc247886282df1a2c30f80a90d1a551c11e8d788263009400686cd0d8a1a2c33883e9026224f4189825f070d04c601282d500120b4c505868b0d1a21b4098831311f6356a098c02505aa05c400c8a0b10c610ec00682d310da002400781190ce61a343388ed90262473c2b38db702de0d149a28cb31916147406d400f8d1619c42fe865104fa24f4189800e82e300940048119001a19bc339868b03ca1cb48ca95330c8605fc1b48171068a2ba41b5835315f905fe337868b0bfa23843284171801219cc1b4942b068a0dac2c98b64823304640a8c009198904663458cca82071a2c3388d270c3e3b640a68cf88193164c5a840ab81521a341fb8b1502a1009606480ab0d961b34345800d0cde19c41588f4b258a0a04a9980251d3e473a064c68b061e35540558673290e1cca055d25d0d160c3c0fb8d1b0d0e05cc784814f069a3552012c68b002e096434680a90c3e19446ae8d7719ee339418b840b142204dc6b488bf004a2f42006c68b0c320032007c6cd0d8a1a343658e790232037a006c68b29fa040c6ae837b1ac6063c34580ab198e19bc365826d04b20b4c0b880bf225e003c3148d7f044600342518d3919ee349c02e85c9007e03246b8839d02fe1914665417f855602fc3a181bd088e1fcc22285350b0215d46be4171820602ac13682d31aba0dec0bf866f0ce61b2c431800f290e28d40068cf702e20a260bc8d1284db1a2c16841038d1653f47e140ab801232fc34594fd015619bc365945b001e088c69c8bab0416298a055c66f0d96516c33686710bfe02ac6bf865723624aba055c66f0d96516c00780ab0d1a1a2c888882b0bfe0acc2868103157d02ae365866f0c8618ac2ff86930d9a1b1434680ab088e1f941d7857f1ad21db41cb89ce815717fc5d985ff0d9619bca2d800f0156040e1368d270d160acc0f781b681571f3c2ff86cb0cde1b1434582b30a1a2b6455a922502062b14055831d15922394054417f8cde1b2c0bf41db8d0a18e498840e984163cd49ef80f9067647d419282c50592191407481da850b032c13282ca84f30b647ea42758f76043c5cf8a5b22a632b20fcc1f9168d09be03f80811d61098e178873a847b147c11e40f981f21af4188410d84c604343028e9c84d7082c0db4267a7f232ba130cbc301b7024406d8c8a805700ac2e241db8336076a015c5c1005509760f9816c847b1494641407380e61d5a049c0730125083e03994ba841b01cc8db41ff80e649ea09dc073027507d603984a483db01cc84041db80e646b20e0c0730dd106f6039871c837301cc8f841af80e646420d6c073059d068e31285e5091a1e4c29e409d9bbe02720d0c4e1186d061647083e9112216820b6c639093504be3758c1e810b0bf4360877710020212091c12304c2099469d41239a2e097468c410d84c60d7c1308fd481874a4c95240b587f602a204bc3f50151022638387a508690216301911a80ef2cac0428a8080e701cc004894a80eb046434694f280e702244828073016a229a039c073011206ba039c07303d22312039c2c712be01d4039807704ce1d843b2916b0e6a06ec0918837021a0bf446f88d70202030c846809682470b1c039807704ce1d8c3d088ab02462322086c2e300e601dc16381e9025d) (q (ReplayFast.packedGroup 6 0xfc928804703a607ec02981f704b200e4012868b19c2334c6668cdb01be03342288ce50e221a9430f87cb19ba0fc441e85d919cd00fe3458025049200ee01d803f19a208ac68a403f84621f4201dc00d19aa34641138d2a80730094006868b0c3253f46728d511a7208ac1244025801a1b3434586cb004a1864a7e822319ca354401c803b1a4e0a3411889f68077003436686cb03a2095a01cc25903ee00346a88d2704b6350a012c68b007e00ec0fb802519a2007e15981b7093e007a012c025007e00ec01c81f70d1606dc1188d1b02060c4a01fc039004a178467281b7046209f4693403b804a003c00686cd0d161b2c01d8ce50c3e019c213403b807200ec0db823104fa347a01dc039004a16fc007800d0d9a1b2c03685db1aee31d4054842902ca0a5469395510076037401f8d7280db003c337866d0d1617c430f8427001a1b34365806782ca28c201fd2ab250100e6012800f001a1b343658d511a9a17846a480391462003400785bf004a33546a885e11a92176c6a98d4d007e33c401c8d190cde1a2c365801704d2006422380671a8e5544315406781a61bc48f587c707e500fe0068d511a9a034c01c8d1900760ffc366868b0d96020c14a801704d20064223803f2986048a01fc087013e1c2a01cc00d0d16059406281f71a8e33c412c80ce804b003436686cb04da00340128cd50d16346411a8248804b009411b8046804b003436686cb036e08cc1368cd0801f00fc00780250bfa10ac1f48038808f1a2c124400f801e00942fe803f083a54ea007c00f00ce011c0618025007e10741f8800d088e11840bf806d1a92346411a873080db05fc11b806d1a3e33b401b856c80db00ec06e86fb0dfa1e94384892f19e611ec1c9843480cf011c01f83f101860034033844708aa11846908d4b030233d2033c025007e10742fe953b001f1a3448b804701860034366868b0d960a54ab680bb00ce34646788cfd173601dc007838480cf030c05d86cb001a1b3414a868b00ce09a46764067804a08dc06180bb0d1627e2023c0c3008e337caa8845500cd011e012803f083a17f4a9d80470186019e668800d19aa333413286cb0d9a0a5434689170d1655b405d8385199d011e01f841d19ba0e4c23d80c319a2003466a844708c23334044892e807f05cc0124039aa7200963368671004a122408c4025808e030c34580251af2349421081670c31009605580470072030c071807f00ce108c012806d07e2215437d87a9237602341f8800d007e35246958d47071e089c065403f87e208c4aaa803f1b7634ba036c0c3008e00e405580e300fe019c211802500da07648e2406d80da1bec0e240dd84623c82036c00d0d9a1b2c146842307e21ea4046806d1a7a36ec69f408d87e2347c6dd8d1c80db1ea41f8800d00da35246dd8d4680db0fc4345823101a20a6412d806d0e061dbc1658371002d019e1f8800d1aa2349c11880d10076019a03fc0e30156011c1f8803901860034210841d1aa2349c012823101a2019e03686fb239a46ecaaa8d39011a0aec00686cd0d96076403380dd052a33dc16f828880cf01fc7a3837f1a0a019c9758d1281c7011c1f880c30262107401280ab0842349c0068d510462034403687030ede16fc01c86cd0d8a1b2c2bf876d01c600346a880d104621dd469c829b1f860dc4165828504b2435467b41318156011c1f880c3001a1b3436286cb02623544693842b1ae208c4068803b0afe15b43b68d7300a205c2098c5bf15750466245850e815700e43458ce50c32011c33894211db21c5466b404781861a2c30f8ce51a4e35e405581ca807f00346a495551a6100e601c85bf018605bc01f83f1008e33446938d1f0846009468e8131001a3464068868b00d604dc1898d1a808f00fc1f8816f007216fc006804719aa339466c8cdd0846017c66d838f030e089408c8cd2830f011c01f8ce50846336c01c816f19ba003466a83f10b7e061c66995cd2aa9061e66e842319b60e3c02f8cd907e216fc08cc5db19ce120c1ec91eb001a33540c78092808f00fc1f8816f001a1b34362868b007604646a48d610462034403687030ede0e240234119807e061c21181191ac5061e01d803902de00fc0b383f10b7e003421581871a8e08c4068806d0df61ea48dd95551a5e176cacd8d6a830f00ec1f885bf001a0e3c0c381ff044e34ac2ed83ed1aa507fe01d83f10b7e00340e286fb0f5246ec1ec80cb090634ac2ed8d52838b0fc442a4187871e00ec1f885bf0462034403686fb0f520f6a0b3c3f10b7e00346bc8ce31a9e35bc211803b046203446b3806d071e1bec3d491bb07b2120c6bd85db1a6e032e0e2933c807f05bc061868b0152061c0b380a90186003434681cb19aa336466e829d00be0fd466d83c308aa11842238cdf199a11ec01f80cb04ca063c3a141cb81520034366868b0d1a1b2c20784031aca35241e184610462111c14a8cf304ca2f4409b824a830f334468f84031a4905be01c816f0d1655aa0b7cce51af20fa4055c6cd0d8a1b2c05480ab02de01442bf876c811b02346a14181846209c4497417f801a03440638cf08073003455d8d5119ca030c693823101a2358c0bf8d69004a1b34362868b071200e4381876f008f4b3412c8016807301b415b8038804b009466d804719a105fe345912302fe108c30b417f8186) (ReplayFast.packedGroup 6 0x23842fe89a11f8e15a46574025801201941f486a1004a01bc0b88f590b3e331465780ab1916442c28e94c3076636d2055cbf106a62eaa037c02500de006400480650b3e1a8c35084d907d2031405581510db654cc2fe86430192159c7e38cc48193167c35084d901560fa4326851880df009400c800900ca0d0431f859f0d4600fc0a181510d420fa447095330bfa190c32980c922163f1c1a285670ad252a4370806f28e218c2064c00900ca00942cf814302a223842fe801903ca03220a8c59f2986470c32a87cc804b002445e818f0c8605440128368831f1a842cf87cd2986002403283e90bf5040e055853b01fe0e8419f80ff04a2040a07ec6a301fa005a0c5c591007d061e31f828d03160a4a06ac0d51305060e4d4803e8303152401f417f8a2e10842ca4173949223bc3488c89025a181c46388290b262f643be867703be45d2064c0c9175d05c632080d482df14fc01f4167832e109c054414983821eaa077c69903de180c10584b322ea08ec11c829f0c8a0d6406881ac801b0034077413d801a06a2098c00d070104be006860a80c30034030412b801a4b22091c00d103d047600686ce823300341bc4117801a0d6a084c00d0b45040e006854681d30034a7840e5801a0ca2071c00d2021037e006949a81bb003440e40d5801a24c2069c00d2319033e006916c819b00340f040cb801a4b9a062c00d2281030e00686d08157003434040a5865a006a04fc00900c9024e78082b280cb2eac0328044811303540d74087a06a4402032c0870112134c4378093004644ec032908c8113021c0548089115e08f2044c09101121a5400486a910561dcc4738c8a811300240488b91001e40fa043c0a90012024404f808711de1a4411e8089007e1aa441587cf0fc626c464540878012027c04380910152362c2b380a50a3e322a052c00d00122bbc0558537001e476431a8f6306b62dfa04fc00d0126027c3708599010e02443518d092a8a419c22f912102020d6c052885109e202e4103801281571a8c055409f801215cc04380910d4602a454584d120ce040404f852501573cbc278409f973e2c8c9fb4093810e03f2044c009173e3f4c64140878012021c04880a90112027c5d7809314cd027e054809f0122021c04486a309e202a429288bb2069027e0548091010e02240048a5b173e024e3088a58811300240448a5b0c2207e2044c23d00121eec524861101b5021e0068aaa8107149c054407fa76e06da03dc05f0b9d00fe03d8ca71732020c36e8b3d0d12021c01f8ca9069a1a64a0e815d03063c0201fc03f00fe04bc60f8ca9167a2e645628723036d00fe03d8083007e1b74653403f801a00fc31a8ff0807f01fc60f8b3d195202240db863519422e645f181cd194a07bc1a38699118650bc2cf803e811332a40db808919422e640f780e8811b0eac054408980fe06cc60f408780fe307a041cc9d00fe06ec60f407f8006329c03dc0091941014e342863701e6447c43f91470dee199c5dd40478b4e00b412a82f104c6039c8784045801230b4022840d008e02e40808009008a419c29b4047808a00245a8404580121a8c03d8045008e3abc0dd884b109a1dcc3c4878129fa1bbc657863f00a654b403f8e9f10ae082434a822d291226e2029c23f04a243fc5f8404781060024029807b008a0d3406a86a329fa1bbc4b38209128e26e411682c505d6011a041c009069a01ec0dd85670c8624744258773195e01fe35186510b2a12c405d81e5235e4742022c69526c2011432185670bfa1a8ca7e87370ca101ee029834d0d2a1a9c1b48db7105220cc3be87a306ea0a7c242834d032201b606a80678c961e643f881bd03da0174180405380ce00241a685bf0d2a1a8ca7e8209128e1a9c1b48db7041620a4322877d032206cc04994290602476c02940678b7e1a5435194fd0de9014e1778376804b22f435182b317e2073403d8acd0c7e0092023c75b0e4a121432581910fe206e2012cbab185a00942df9500807703540c881ae804b1a4465f859f007600fc6d5810922de1e2c3c7878110a62c7c17b86d723120a6c09e80e5004900fe11f862d0c86412c324875a80771a449af88c30f0e4d8424281c70ebd00e6a61952c804b121409d401d880e02a2007c391172100363458249007e00e42df8025001e0034366868b0d9600ec0fb8291008e00746708cd301be339430f805300ce0fa466e4067874604aa029c3f1020e1a3466d954b2aa255cc66e8ce319be111ca6c91eb022d0076365800d0d9a07dc469801d05223834345868d11ba08dc1158d351a72187c0298137073233ec0a48d3680a70fc469c85bf00a634bcaa486fb0f521bc41f48d3080a71a3402195511a6234cc940811d0f66019c67d4047807e1b2c00686cd004a00ec0fb88d3003a0a4470680390b7e003c345868d1a9a33546958d4511ba037c6a8861f07e2014c6a38d752aa2353c6a58047250204743d98cfd00cf1c149ab40538b7e003434583e91a9211d4a428dfc808f0034346813702920e6467e403f801e003401f81f703a6494412c81fb00a6013c0238d4d19aa33c46a38cfd08a2102c45181491a9d011e023803f03a607ec027805303ee09649288039004a003c3458067046e08ac69a8cef1a5e33ec69c80cd08a2102c38886a511461f2c6988149107a17646bd4067801e)))) (q (q (ReplayFast.packedGroup 6 0x2c6268869f0006004405682dd07d621dc08881130b42005407480cd030d02b608984d1023e1a7c056802328d63da40a340ad823e1a7c2f38146802300440db40818182033c1c1404980fa0204058401183ee044408984d1026e047c34f800309c602cc2c286dd293e3a44684954501b201242cb814d0046159c2bd81c10a2a166416c861b29ce526422f8767212602b41a187d701ba47340088687029e29c4441833b1141004600892eb02f239aa059c1f70222134408f81010d3e000c0af81290196058c0618831019e034c2f380b301e9030e001810109a204a40fb815f0196058c34f814d0a2a047c30d81710bc20b1c3b380c31bb20ff40b54171823e134434f810102be000c09480cb02c6053428a81f70c3617843b380c302d61634612416383ee000c8868fd50bfa0b1c3778d09100a2c4a0afc00305b1032e0fb8111023e1a7c268817102d6030c06780d3016603d40af40c3823e1a7c26888311c02053435685130a2a12540658d09092a047c001816308aa117c1cf80c325a20c9c1a1417183ee05c43b3858d159105c608984d1023e1a7c06f80cf01a602cc43b81af07d63da47f180b517bd05ae268811f0d3e3f9c6f08ffd1fba05340ee822b0a2a3ffc10c8fca823f1a7c08f84d102d6426440d814d048a14520b5c0290d3e07dc00182d909a205ac38b80df040505ae014869f023e07dc00182d909a21ab40a68ed901be0dca08fc69f00060d74684841f1f3902c605892d0823b187c7ff409b8cb213bc07f4077858204b2028c0e7013e01da005c00b02e253f4096800900a2036c04d400b801203940db812d00a2002c159409b8b3a004c4bd82b2810f015c04d8087035a16f2076c59d023a0caa028c2d70006050a015c0ed03d2122c02885fd035200ac34e949f11320e7c25c8739039a0ee496884d120ce05ac08f41e98bfa06a4015869d293e44342689067224a0e7c3a3416b82d60372028c05120cd01de32c8076808f027c02341a98ca203b601583bf076e107444c85fd09a21a84355906701da168401980d311c105460a8809a81ff1a1419940b7801207bc1594047808e03fc0d4402ba9fa00ac0f481b703c232fa015c0b70466448c2fe8f59178a240c00185e506da084c65f8c2d198a0d34110802a8427000c5e2890306da06dc7a582210c061aec664834d186502de11980b7169a06dc3018b52816f17f4a7e80b70202000c36e8235185a084c6624235800608dc11a8c32846f17f405b81010dba3c040ae8cc9046b180c0db4233976208be0db8603175508b65d881e983d206da113c6b502b6386c0a590ba805b071c15c81cb030200b4a6742158262060201fc1c7007d01ae1f8806a81730fc405c420987e20f5a103c3f107b902a620d80a883ff0f4c05441f987f202a20f6c40b015107a630480a883c3183c05441df875a02a20eec4190151076628d80a8839b14d42c141758a6a05d201fc54d007d072e2a7803e838f110401f41c58af200fa0e0c577007d05ae0b5803e8263136401f40cb819604c206cc6dd0eb901ce06c807283731a1417f41b18d3645d20d7c6a1042901ce23c807280930124521416984de05a2012c56700490476360897a814b1a84268863d0b3e029408e409f835e159404f41af835e156401f41afa0ca157c04841ad875202a20d5c70f015106a602393d10661065e2f08e0080130024661418f80122c220b9c009069d01de004807682b700244f141258012049207bc00901ed054600485d682870024267412d8012331a081c009280103fe004846e81fb002419040e780122e5a072c00916c5036e004899481ab002426640c98012077205dc00912b502e60048530815b002429740ab80122caa04fc00918dd026e0048ada8123002465c408b8012332a043c00918e501be0048bfa80cb00245fb405780122d6a023c009150101160048c948027002456b400f8b124f82006c20b176d00260488013001a06dc004894d001e011c0228b7717522ebc02b860720c620ac4198dcf16ca1dcc3d1815a80af00340db8009025a2ea2023c0130c7e0024032802901aa003c048800d0d4653f405c8243172206c413a8171170d003e004801300ca00a40078045012200340db804702e202ec0f294ff0b25011e004801300ca00a40078045001a024413a8172804b15a40c54013812200340db80090d4607dc05d8025008e181c0098ba9191201144d38274808f06dc02381e9004a07dc05d800d00121a8c30c8017013e322c06d8d29134e2f0c21b404780122b32012c1f701763d6404f4019858e2de2006c019001a03f200cc00900ca0034351801909624ffc00b4019801201947ac8267003218f400686a1001201941f487550c86021c4149105198a00241918db50ace32cc2c8951d007d006600686a3002e011c0128018808f167c13780ad017a094c0d54025801201942cf8441056a039c4d192cf0d42039200cc00900ca3d642b9863d022e0cf4006859f0d462bbc02391c311c217f413082e6801b00944b3865504a2167c07f853b067e4cd431f800900ca1a841f4806f0206379417982f1001a015c98d801901d607ea00cc019030d015e1f486a113523b6402b9415026612ba037c59f004a03fc19f93350012019421f806f011605c441a83c680df009404d803f0b3e0024032802912ce190c19f804702a2) (q (ReplayFast.packedGroup 6 0x2400181b7008600c430a802b1fce008c0f7803d006e00cc85c403d800600ac7f382d90d0e12ac8394037805606dc321863f08ae00dc00480430062185401580150439008e0048003036e010c018861500563f9c01e864f169a30b45668457009641cc42c8225004600041a4944f2135012e0048043006200ac7f3864f159a18fc30a8cbf1e52023c5d5403d8012000c0db8043006218540158fe7006752fc839822527220002018d10d001100ae00480430e2e0024015807d008600cc85b8e0d03ee096402690b5007a429c0758517207212040fd819f0262070c0e981d102ea414c000831900620a84921875923d6082410383930b9242bc69190b8807b002400580430d3e00cc85b8e0d083e428c70b803d03f60314282804b02aa046a025d0b300aa3c5c0a984ef139100f601e804321660154025804f1d563c5c06384ef00d64b5c05c404d8012010c99b86c721663a4434f800b0056015443990af009a107c284812f0a02428c23381fb01d2012c1088f1710f226da026c1f704b200ac02190a701d611ec1c981fb0412070c0e981d1018a1eac82980010a8647bc1508df280671a3c004402b800600ac7f3803305b21a1c839849f0b5900ce01581b7006600de1b780008067002402187170c7e005404e402b9216041c70681f70056067401981c303a6074482981b7000609640218fa700aa385c9c9907324ba09fc9228eab2136031c01b8241250a01aa015c04b009e00aa021c00b0012018483e90b31c2e0f8c85385e1000209dc8518365217216fc02a804323e63f9c1b7804d26823aac8dd86fb021501860a3800880af002c50740559c2e052c8594031806220d412685b280a3000c0d38278806b00d44c18559009100d664580351906002459a80490d7252cc2fe825d00121b740238abe809305bc0044047802a0182022c015025500d600181bb182900b600184d48053023411440279d220022001c0030011008e0db81ef17e1004e70c90a503f242a2004c00b01161adc15980090025007e0e3863d007e072c33d827a8037082c3ad400981ca022c15984f10d3206dc06d80450176002431c8a3f0eee1dc43a8880d220a1df400d84c70316159c19d88890daa03bc03b8064803706dc2788009147e1de43e9877105c61a6402286c10d7a1afc33585a9028613d200bc8d303a226aa009c09f09e2050c9e84011838e119a005c011003e1944008801306260044005801f0026056c00b906701221da40418b310391004e26884fb002e007c083890b0022004c30f887703ae07540e98871026a4dac320862d034606aa005c013002e004426890670036002c35080e8802f008c00b849d27fe0044013802902b5009e008801f002e03f424e80130c82198c00a8d09006a419a009c01100260024268802d074613f40808026805b004c159805509e1009e00882b301b6002404f81f302da19844bd40238022002400f93dd008e012406d802320ce040401386b70d72021c0e0818a804f027c00486850d86451c3bd80930249008e00880db002e127400f84d101fa3424011863d20ce0244a8c80270cc60df407a8051005901260088048808f00440238049814e005400d86e30bed011e0088315003e011c07b87ef044e045430b819501e2048a023c011001203240818eea806b015c1e0401780ea007c2688049002e3424a8c802708aa117c04084ad006a018c1e086310c521a840664017808e004407b801b002d011e0248075008e342422a845f002201bc040cd0920ce007c46783c10102005402b4081803e233c1e08011012234241d1906709a2036c1be863104aa00b2023c04900ea505c26884f900ea012422a8011008e01be00581170149011e03a804908c20e8c008815b003e01bc09385f3008e1adc0c7406f803e01d41cf804908aa11841d1801102b61344245848d03021ae40238015052a0c4c30f811900de42f485f86d3031d011e04f800901b6011c8a3406f9c1e1b940a292ed1e21012603a801f0972004403782b30022029c68483a320ce040400f80490012027c34287ff0e26021a037c0110102027c03780aa81031b842cb81c10022155c159806f8dc2165c0e086b91a120e8c8338101009200440048685218d015e3208aa1049e0df4149845b0c61014631e883502d2078c43e82bc805b027c004868501aa00b43618815228e1e3c425812500a251cc037846300ad01d60088075016e06da03ac01f00220472023c15b008e07cc0da8b4680a30494004815103e605cc1a9805680930044072402b9d563e9c0be8f16805306d4048401f8022012400f800b0052005a00fc0491a12419c08080291eb200442688183012a1ae400b801f03ee4ffc028810500563a2a024d06709a201d4306811102260fa402485fd11321b6c084404989a201d435090670c1a044c088872b0052004400f8081001201d4008802920ce134430681110226027c39586a11eb2039c684804907460edc06e80d5228d01d600880291eb2039c09680090c3253f42ce801100121a1400f81f70b6e34a4400809f0e810046833869f00220d7408f800309a25464186910d0c36174c03a4011802202bc00880150222044c268811f0d3e000c05682dd0162421c3558f6902664cdc36380e90102342405992d110c21e5c0c940b38b42005434f84d117c204f406e802316cd) (ReplayFast.packedGroup 6 0x191c34b800b007e173c4048811101e203440587cf0f461ed442783751d5e0b240c8813b0ace06f409c813f028206fc3f98571037222cc0398c8302fe02a201fc121079e145c2b39361036604ea01dc6850b3a007c01882ef05da082c2fe834d002a191432386970b7e1dfc3c186f70f021ff440688530f3e18ec7578375059206440de86230f66010c01d81ff041a07c40ef85b8807717f41048423071e16e41188def044637ea018c6970d6e20943bf9428803f167418f834d0c8a191c34b84c50cd2007c10594290e4a1e0c2b3880d2aae18ea00fc6690bfa0d3434b801f060a1e0c018880d00ba01ea00fc4c5063e016c0909221007d005632286470d2e1adc34482e3008a167402880410bfa0c7c00a834d003e0174105803120d2048401f803b0ace1e7441284c50a250056022801501f206da00ac015098a010418f85fd00a201142ce82e30d2e1adc32184c700ca0f3c2e4850f0a2a0f140e081210ee20c1c37b885300e2014c031407185c624b42728f0080cb17f42ce82e30d2e09ac2e788110dee014c181404184d60102031c00b01160ebc0418055004a208202bc217235d0106028804505c61a2432286470d6e015c8b4801f064a1dfc3c08773235e16bc020405780a2011417186970d6e190c005808b007a014c02a83030e4a00943bf81a50105014e1a28061112a032a028c04505c61a2435b91b50c7207cc3bb877122d620043be8273059a463c26283a30b8645a437684e709f2022a022c07d069a0114171807e808b0b8c3228647036e01f41a6833b28521dfc3c081910ee61e243cf91af06ea07940f382c9018e01144a3805117e10116321804480a3188ca8a404590b222547f28251019219f460b403b80760dd201fd3610077063404440318dee1e04429879f22f600ec1ba401f8b3a0b8c1a6869706061c940c8877f0f061e043b9880d0f3e28fc2e7837500be0222000c0950001006603788eb036e18d457681ef00622da41a4942f104e06ec11f815902c22e8c0e3803f003218bc00f81c5111500c60378635067e029c0dd8ba2805f2ef454a80b916d100b631b83af0d6e03fa013c55901261ae4013802d011a06dc5768b5903c20d3434c805303b62ca40228a7e805b2d34013c4c70ab2024c0138bab198a05744734027811a0a1c0db82830bfa08b404780ae801f0d2418c802703ee004c0168ac901022a540078fee805b031c9c78093004e057454a4027858e06da011c0650001005e36486c72986005c157919501990056005808a8027193c07d400d81820322000c0a50d8e1b2400080152986003400b80c3102e0a02006c001298600c4013800b00d6008c016800d03b200bc10c8013021a2b22009c013019e034a017c32f03fa025a006c00100d6530c006905522fe4a22006c061004e00045648091001a06dc54a8a7f06760d342b4909d0262038a016c00b157e002c0458001040200c42fe81b717261bcc59a4023814a000404880e501be1b1ca61803107be19ec3164015817a00040188027001608848e180750bc255741cf8166800300540608189017e02f401885fd004e002c00686b7036e000402e802d01ca195ca28807905520144011842104be00bc0bb405181ae163423c8c83196a32bc1f381f4805f005405f80bd036e00b407286570182003403880d500ed00b600a80c1017e009c1cf94510046037405a401d96ba17442ce8b52802b00540db8e01004e00b4706800b1892055a009c09700250056013800b002a02ec011801d005e0144005956d02ad0146013802c802b06dc00a8001041601bc02b8015001a1a5c03182c30062003418c834924824a6c84e879b00a21be2031c1b7002a000410580e5016201ac064889516d1015e0db80150002082c0138ba280a3159c2b485870262008c21080aa802b06dc0728cbf01ca0b0c006807716a607bc79a8bb0801b06dc028805701ca0304061806b014a00543638063000200346644063902e49fa02bc1b701d2002c5ac8c97198a07bc0468fe900ae4292028c051013e01d404780630126002c0db8cc501b2325c04680db2149014666481b701ce088c05286c90d8e005c02840e98016009c06c40e7801a0002038c00100f201c42e4906e80a307dc0a7805081cb01d404f40dd813e00740678057032d036ea28816517bd036665d81d9192d03561a68bb0803b035400e83fd1c21035685281ed1c31034e8838022812f025c7098277213d025e04b83e31c2102d600e83fd016a384497b8e12819f0ff405a8e12803312d401b400380060062066c0030ea5032e00181a08013430c00440c980063c22063c0030ddd031600188b08187000c30040c18006497205dc0030a8102e6001817a816f000c5df40b380062dea058c003297d02bea4f8008815b462c00440aba0720022053d0930011029699b8008813f41f4004409d8d5e002204ac6ad0011024e36e800881231a7c004408f8d3a0022045c0031829021e00189008107000c604408180060d9a03ec003185901de0018c3280eb1854004406f80062de2035c00305b10196001830c80c71ac4004406180062a9a02ac0031849013e0018c36809b206c00440438086012e0dd802a808700dc5a3403da966002201bc70d001100ce576834d0057000c58940118c7a0042011c02b1fce06dc011803303de3312019cb590047))) (q (ReplayFast.packedGroup 5 0xb45c44011802200fc001800703ca1adc00c8436802f0044003804d002e156c01f8259036e1adc34c800f010e28fc3bb87710ef61d4440691050efa03cc077808300ee167c012906b283100460fb8002800f2eac00181e5169a46bc3b8877d00fa0b8c0db800303ca00fc1a693df1e6a47d49f09429090a0a7c164818d00cd000e0058007000600ec44c803f0d6e06dc0f08011001202b44c18041002e006c010806f00c202cc0344021836e00fc35b81db001e2a5200dc00b000e00ec0db81e10022002444c80ad0082005c4c18003007e1adc01581db14fd00460db8603007e08cc5a9800f00ed001e003808f015e0312003c1b7000600fc5a68bab197e0b8c006801a8007000c03e800b000600ec0198689007e1adc0db801100de28fc0f086030ef645ac03b80ad130603cc3768083017202ca001c043007e0d241a680030c7200ba001c00b0076008c01f834d008608cc0db81e100121b2401981ef011e02bc008822f00062e4c4c188990d6e03fc04d83a3277a4fbc003894900420102021c03f069a2eaa020c023030a0fa4215842d10620ef405b4033806600fa01dc03d001600fc0208c83168e2e8c02a810f007501060058035036e012c4c1803f0d6e010442580c504ba086c0dd828300de0184041806301720042020c00b0a9600fc35b8983102a1dcc0db804b018a4e3c0628639147e00ba01fc03d197606ec027403b869a3c043b88773220a1df43ce90891d5e41a41ba800d090a0a7c0cd806c8073002c64b4031807a2d1a008c01105465092014c03d1745007e0f08028802b02448348eaf02424882008c0cb00dd003e0f793df069a003451f81ef06761dc479a84850efa064414f806c80071adc5d8800f175606dc0f08aed03de259c03581f700162a545c9800304ba3f7c04684ed0b79003e0478075013a1b1c01c80750be900360068bab00de06dc008864315da07bc0078b69002a2a5403581f700061bfc0f5401588ae18fc19f8251007e2252007c1ef0146230c5d28019001d00462df80150c36003400a85fd0d6e06dc210841f17562bb40f78011152a002c03581f7000603840768b9309da3f7a008c6b700162e4c1f38b89002200642aa849a802b06dc00f86030029007e0068baa802b00f400581b7001a1adc4c180e117462a54576821b0ba200645c4400d801a0054015400d801a00540db84051699003600a8643003e29fc22b8b4d0c7e0d342df81b70142087c301902b001a020419f8510803f00545a681b70b3a17f41a686970416007c02d805f26f1007e00f820b069a00ec0188300807f0034469403182421a142ce803105de082c2fe834d0c8a) (q (ReplayFast.packedGroup 4 0x340ec8007195d0036005803511ce1de43e987710efa4414087856309e6131400a8cc48007000c2fe8001036e00340084009800201f40db80090006002c04585fd00ea003604682ac801301dc002c00500fa003400280030bfa06dc0048baa801b3314002c00b000a022c00681b70c0600245c9400d80720016000810f000206dc00981ef000a006430181ef274e167435e87d9003e0bf41d283b10ee22edc34b800d0d120ba4265866a803307bc042400d9096202400686d50b961734240805f040a052410440138002008c09b81b70b3a180c0f7805701f21324265820b03de180c34d82e30b3a0ec427490951c8a4e9c3b880590e9e1dfc4048239036252c4183820f096618ec06891db0332073c2418246800300040db4009801a082c1a690890eb62134333855080032d345ac800b0032006c2cd806b03ee00ac04c8003000217f435b80131fbe0074004808d03b2451c7eb8b470aaa0f0c01b84550382085200ec00b000600ac00d809900d607dc0098fdf0d6e00642cd80010bfa186c00e898309d618847eb401b80060004023401980162cd200bc075000500460058034800f009c0244003800600c402580038016001c0db803f0006022c0078b928007000c0148007036e00fc007803d00a9000e00b855b000e000c0f2803f0022) (ReplayFast.packedGroup 1 0xc00b8005000e000400481b7197e003c5d84007800a3322001c00b000600d400480011756)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37009 : (runProg 6 (evenMask 217) (s37009,get4 s37009 0) p37009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h56 h64 h68 h80 h84 h90 h91 h107 h108 h110 h114 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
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
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37009 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R Z7561 u108 108),(R u1 Z4 1)⟩,⟨Z917,(R (R Z5077 u84 84) u90 90),Z917,Z917⟩,⟨Z1826,(R (R Z5595 u56 56) u120 120),Z1826,Z1826⟩,⟨Z2669,(R (R Z6829 u28 28) u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4122 u84 84),Z7706,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,(R Z5206 u90 90),Z1115,Z1115⟩,⟨(R u7 Z1995 7),Z5769,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6928 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z440,(R (R Z4457 u56 56) u120 120),Z440,Z440⟩,⟨(R Z1362 u28 28),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2226 107),Z6162,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3355,Z7101,Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z4785 u90 90),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1643,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1643,Z1643⟩,⟨(R u107 Z2440 107),(R Z6713 u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3575,Z7308,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,(R Z7595 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5113 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1850,Z5630,Z1850,Z1850⟩,⟨(R u117 Z2746 117),(R (R Z6852 u68 68) u108 108),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4192 u90 90),(R Z7742 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5233,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R (R (R Z5825 u56 56) u114 114) u120 120),Z2052,Z2052⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6986,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z493,Z4546,Z493,Z493⟩,⟨(R Z1472 u30 30),(R Z5363 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2257,Z6378,Z2257,Z2257⟩,⟨Z3424,Z7145,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),Z4816,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5489 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6737 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,(R Z7353 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,Z7621,(R u1 Z42 1)⟩,⟨Z1044,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1044,Z1044⟩,⟨(R u117 Z1905 117),(R (R Z5690 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 Z2818 126),(R (R Z6874 u68 68) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4301 u56 56) u90 90) u120 120),Z7769,(R u71 Z332 71)⟩,⟨Z1177,Z5275,Z1177,Z1177⟩,⟨(R Z2081 u120 120),(R (R Z5856 u114 114) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z3191 62),(R Z7023 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u16 Z553 16),(R (R Z4664 u56 56) u120 120),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u126 Z1541 126),(R (R Z5396 u90 90) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2320,Z6470,Z2320,Z2320⟩,⟨Z3477,(R Z7178 u28 28),Z3477,Z3477⟩⟩,⟨⟨(R u16 Z783 16),(R Z4858 u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1756,Z5513,Z1756,Z1756⟩,⟨Z2619,(R (R Z6760 u68 68) u108 108),Z2619,Z2619⟩,⟨Z3675,(R Z7393 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3986 u90 90),Z7667,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z5178 u84 84) u114 114),Z1082,Z1082⟩,⟨Z1963,(R (R Z5735 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u57 Z2942 57),(R Z6897 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4344 u91 91),Z7801,(R (R Z386 u68 68) u80 80)⟩,⟨Z1235,(R (R Z5316 u90 90) u91 91),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z6010 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),(R Z7064 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4724 u56 56) u120 120),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1581,(R Z5423 u91 91),Z1581,Z1581⟩,⟨(R u62 Z2365 62),Z6574,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3530,(R Z7251 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4895 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1793 107),Z5559,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2649,(R Z6801 u68 68),Z2649,Z2649⟩,⟨Z3733,Z7520,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,Z7579,(R u1 Z12 1)⟩,⟨Z924,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z924,Z924⟩,⟨Z1830,(R (R Z5605 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2676,(R Z6834 u68 68),Z2676,Z2676⟩⟩,⟨⟨Z289,(R Z4144 u84 84),(R Z7714 u108 108),Z289⟩,⟨Z1121,(R Z5211 u91 91),Z1121,Z1121⟩,⟨(R u71 Z2010 71),(R Z5774 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6955 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4467 u127 127),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R Z1366 u28 28),(R Z5342 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2233 107),Z6269,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3373,Z7112,Z3373,Z3373⟩⟩,⟨⟨Z705,(R Z4791 u90 90),Z705,Z705⟩,⟨(R Z1656 u80 80),(R (R (R Z5461 u56 56) u91 91) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u16 Z2461 16),(R Z6718 u68 68),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3591,(R Z7316 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R Z7601 u108 108),(R u65 Z29 65)⟩,⟨Z974,(R Z5120 u84 84),Z974,Z974⟩,⟨(R Z1867 u68 68),(R Z5637 u127 127),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u117 Z2764 117),(R (R Z6859 u68 68) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4244 u56 56) u120 120),(R (R Z7750 u28 28) u108 108),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z5245,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2056 u56 56),(R (R (R Z5836 u56 56) u120 120) u127 127),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6995 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4568 u114 114),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1481,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1481,Z1481⟩,⟨Z2261,Z6395,Z2261,Z2261⟩,⟨Z3430,Z7152,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),Z4827,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R (R Z5494 u91 91) u114 114),Z1724,Z1724⟩,⟨Z2566,(R Z6741 u68 68),Z2566,Z2566⟩,⟨Z3642,(R (R Z7358 u28 28) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R Z7633 u28 28),(R u65 Z66 65)⟩,⟨(R Z1049 u53 53),(R (R Z5151 u84 84) u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1925,(R Z5696 u114 114),Z1925,Z1925⟩,⟨(R (R Z2847 u53 53) u56 56),Z6884,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4311 u90 90) u127 127),Z7777,(R u16 (R u7 Z336 7) 16)⟩,⟨Z1199,(R (R Z5295 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u57 Z2091 57),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3203 126),Z7037,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z561,(R (R (R Z4682 u56 56) u114 114) u120 120),Z561,Z561⟩,⟨Z1557,(R Z5401 u90 90),Z1557,Z1557⟩,⟨(R (R Z2342 u110 110) u125 125),Z6506,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3503,(R Z7184 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4865 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u114 114),Z5519,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2632,(R Z6770 u68 68),Z2632,Z2632⟩,⟨Z3692,Z7495,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z162,Z4002,Z7675,Z162⟩,⟨(R Z1101 u30 30),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1972 u110 110),(R (R Z5742 u114 114) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2947 57),Z6901,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z7813 u108 108),(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),(R (R (R Z5321 u90 90) u91 91) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2145,Z6030,Z2145,Z2145⟩,⟨Z3319,Z7084,Z3319,Z3319⟩⟩,⟨⟨Z641,(R Z4732 u127 127),Z641,Z641⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5428 u56 56) u91 91) u120 120),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2404,Z6622,Z2404,Z2404⟩,⟨Z3546,Z7259,Z3546,Z3546⟩⟩,⟨⟨Z875,(R Z5059 u84 84),Z875,Z875⟩,⟨(R u107 Z1799 107),Z5567,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2656,(R Z6807 u68 68),Z2656,Z2656⟩,⟨Z3741,(R (R Z7527 u28 28) u108 108),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3792,Z7586,(R u1 Z16 1)⟩,⟨Z938,(R (R Z5094 u84 84) u91 91),Z938,Z938⟩,⟨Z1834,Z5610,Z1834,Z1834⟩,⟨Z2686,(R (R Z6840 u28 28) u68 68),Z2686,Z2686⟩⟩,⟨⟨Z296,(R Z4172 u84 84),Z7721,Z296⟩,⟨Z1126,(R (R Z5216 u91 91) u114 114),Z1126,Z1126⟩,⟨(R u71 Z2018 71),(R (R Z5780 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z6964,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z470,(R (R Z4502 u56 56) u120 120),Z470,Z470⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5347 u90 90),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6277 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3380,(R Z7128 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4799 u91 91),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u1 Z1666 1),(R (R Z5467 u91 91) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,(R Z6724 u68 68),Z2488,Z2488⟩,⟨Z3608,(R Z7328 u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,Z7606,(R u65 Z33 65)⟩,⟨Z982,(R Z5131 u84 84),Z982,Z982⟩,⟨Z1871,(R (R Z5642 u114 114) u127 127),Z1871,Z1871⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6864 u68 68),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4274 u90 90),(R (R Z7755 u28 28) u108 108),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),Z5261,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2067,(R Z5841 u114 114),Z2067,Z2067⟩,⟨(R Z3120 u108 108),Z7003,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4588 u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1490,(R Z5375 u90 90),Z1490,Z1490⟩,⟨(R Z2266 u43 43),Z6422,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3449,Z7158,Z3449,Z3449⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R Z4837 u127 127),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1732,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1732,Z1732⟩,⟨Z2576,(R Z6747 u68 68),Z2576,Z2576⟩,⟨Z3649,Z7367,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R Z7646 u28 28),(R u65 Z70 65)⟩,⟨(R u117 Z1058 117),(R (R Z5156 u84 84) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z5710,Z1937,Z1937⟩,⟨(R Z2851 u53 53),Z6889,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4326 u91 91),Z7782,(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),(R (R Z5302 u114 114) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5974 u68 68),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7047,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R (R Z594 u68 68) u80 80) u108 108),(R (R Z4697 u56 56) u120 120),(R (R (R Z594 u68 68) u80 80) u108 108),(R (R (R Z594 u68 68) u80 80) u108 108)⟩,⟨Z1565,(R (R (R Z5407 u90 90) u114 114) u127 127),Z1565,Z1565⟩,⟨(R Z2347 u125 125),Z6526,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3512,Z7221,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z840 65),(R Z4883 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1766,(R Z5536 u114 114),Z1766,Z1766⟩,⟨Z2640,(R (R Z6775 u68 68) u108 108),Z2640,Z2640⟩,⟨Z3710,(R Z7502 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z166,Z4018,(R Z7691 u28 28),Z166⟩,⟨Z1105,(R (R Z5193 u90 90) u91 91),Z1105,Z1105⟩,⟨Z1977,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z6918,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4368 u91 91) u127 127),(R Z7828 u108 108),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2157,Z6058,Z2157,Z2157⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩,⟨⟨(R Z649 u78 78),(R Z4761 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1606,(R Z5433 u91 91),Z1606,Z1606⟩,⟨(R Z2423 u43 43),Z6646,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3563,(R Z7268 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z880,(R Z5063 u84 84),Z880,Z880⟩,⟨Z1818,(R (R (R Z5574 u56 56) u114 114) u120 120),Z1818,Z1818⟩,⟨Z2660,(R Z6811 u68 68),Z2660,Z2660⟩,⟨Z3756,Z7540,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3822,(R Z7591 u28 28),(R u65 Z20 65)⟩,⟨Z956,(R (R Z5100 u84 84) u91 91),Z956,Z956⟩,⟨Z1838,(R Z5616 u127 127),Z1838,Z1838⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z6844 u28 28) u68 68) u108 108),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7735 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z5221 u91 91) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z5788 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),Z6976,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4530 u114 114),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1447,(R Z5353 u90 90),Z1447,Z1447⟩,⟨(R u107 Z2241 107),Z6358,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3386,Z7137,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6732 u68 68),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3613,(R Z7339 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R Z7614 u108 108),(R u1 Z37 1)⟩,⟨(R Z992 u28 28),(R Z5140 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1897 u53 53),(R Z5652 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 Z2790 62),(R (R Z6870 u68 68) u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4287 u90 90),(R Z7762 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z5269,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u120 120),(R (R Z5850 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7016,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u16 Z547 16),(R Z4648 u127 127),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R Z1498 u125 125),(R (R Z5381 u90 90) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2313,Z6442,Z2313,Z2313⟩,⟨Z3470,(R Z7163 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z4853 u114 114),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1743,(R (R Z5508 u91 91) u127 127),Z1743,Z1743⟩,⟨Z2584,(R (R Z6754 u28 28) u68 68),Z2584,Z2584⟩,⟨Z3663,(R Z7379 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3907,(R Z7656 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R Z5171 u84 84) u127 127),Z1076,Z1076⟩,⟨Z1954,(R Z5726 u114 114),Z1954,Z1954⟩,⟨(R u57 Z2938 57),Z6893,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4332 u91 91),Z7796,(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5994 u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3234 u64 64),Z7056,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,(R Z4706 u127 127),Z599,Z599⟩,⟨Z1572,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1572,Z1572⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6542 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3521,Z7242,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z849 65),(R Z4889 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5545 u114 114),Z1788,Z1788⟩,⟨Z2645,(R Z6795 u68 68),Z2645,Z2645⟩,⟨Z3726,Z7515,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4038 u56 56) u120 120),(R Z7696 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,(R Z5201 u90 90),Z1109,Z1109⟩,⟨(R u7 Z1987 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z6922 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4422,(R Z7843 u108 108),(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5332 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6114,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3341,Z7096,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4772,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1634,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1634,Z1634⟩,⟨Z2431,(R Z6694 u108 108),Z2431,Z2431⟩,⟨Z3569,(R Z7283 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5071 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1822,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1822,Z1822⟩,⟨Z2664,(R Z6816 u68 68),Z2664,Z2664⟩,⟨Z3762,Z7552,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R Z7568 u28 28),(R u1 Z5 1)⟩,⟨Z919,(R (R Z5078 u84 84) u90 90),Z919,Z919⟩,⟨Z1827,Z5600,Z1827,Z1827⟩,⟨Z2670,(R Z6830 u68 68),Z2670,Z2670⟩⟩,⟨⟨Z247,(R (R Z4128 u84 84) u90 90),(R Z7708 u108 108),Z247⟩,⟨Z1116,(R (R Z5207 u90 90) u127 127),Z1116,Z1116⟩,⟨(R u7 Z1996 7),(R (R Z5771 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u14 Z441 14),(R (R Z4458 u56 56) u120 120),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R Z1363 u28 28),(R (R Z5339 u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2228 107),(R Z6194 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3357,Z7102,Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z4786 u90 90),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1650,(R (R Z5453 u91 91) u127 127),Z1650,Z1650⟩,⟨(R Z2451 u127 127),(R Z6714 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3577,Z7309,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R Z7596 u28 28),(R u65 Z26 65)⟩,⟨(R Z969 u91 91),(R Z5115 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1856,(R Z5631 u127 127),Z1856,Z1856⟩,⟨(R u117 Z2757 117),(R Z6856 u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4196 u91 91),(R Z7743 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z5234 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u56 56),(R (R Z5827 u114 114) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,(R Z6988 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z499,Z4560,Z499,Z499⟩,⟨Z1475,(R Z5365 u90 90),Z1475,Z1475⟩,⟨Z2258,Z6382,Z2258,Z2258⟩,⟨Z3425,Z7146,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),Z4818,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R Z7355 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,Z7622,(R u1 Z43 1)⟩,⟨(R Z1046 u53 53),(R Z5146 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1911 117),(R Z5692 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2825,(R Z6876 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4302 u56 56) u90 90) u120 120),Z7770,(R u71 Z333 71)⟩,⟨Z1182,(R Z5276 u127 127),Z1182,Z1182⟩,⟨(R Z2082 u120 120),(R (R (R Z5860 u56 56) u114 114) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7026,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z555,Z4666,Z555,Z555⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5397 u90 90) u114 114),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2334,Z6486,Z2334,Z2334⟩,⟨Z3498,Z7179,Z3498,Z3498⟩⟩,⟨⟨Z811,Z4860,Z811,Z811⟩,⟨(R Z1759 u114 114),Z5514,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2620,(R Z6762 u68 68),Z2620,Z2620⟩,⟨Z3689,Z7490,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3988 u90 90),Z7668,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z1086,Z1086⟩,⟨Z1966,Z5736,Z1966,Z1966⟩,⟨(R u57 Z2944 57),Z6898,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z387,(R (R Z4346 u91 91) u114 114),(R Z7808 u108 108),Z387⟩,⟨(R u57 Z1239 57),(R (R Z5317 u90 90) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R (R Z6014 u68 68) u108 108),Z2136,Z2136⟩,⟨(R (R Z3315 u120 120) u127 127),Z7067,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z615,(R (R (R Z4726 u56 56) u120 120) u127 127),Z615,Z615⟩,⟨Z1582,(R Z5424 u91 91),Z1582,Z1582⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6594,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3531,(R Z7252 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z859,(R (R Z4901 u56 56) u120 120),Z859,Z859⟩,⟨Z1794,(R (R Z5563 u56 56) u120 120),Z1794,Z1794⟩,⟨Z2651,(R (R Z6802 u68 68) u108 108),Z2651,Z2651⟩,⟨Z3735,(R Z7524 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,Z7581,(R u1 Z13 1)⟩,⟨Z926,(R (R Z5086 u84 84) u90 90),Z926,Z926⟩,⟨Z1831,Z5606,Z1831,Z1831⟩,⟨Z2680,(R (R Z6835 u68 68) u108 108),Z2680,Z2680⟩⟩,⟨⟨Z292,(R Z4150 u84 84),Z7715,Z292⟩,⟨Z1123,(R Z5212 u91 91),Z1123,Z1123⟩,⟨(R u71 Z2012 71),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6957,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4468 u127 127),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1439,(R Z5344 u90 90),Z1439,Z1439⟩,⟨(R u107 Z2234 107),Z6270,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3375,(R Z7114 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4793 u90 90) u114 114),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1658 u80 80),(R (R Z5463 u91 91) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u16 Z2463 16),(R Z6719 u68 68),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3593,(R Z7322 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,Z7603,(R u65 Z30 65)⟩,⟨Z976,(R (R Z5121 u84 84) u114 114),Z976,Z976⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5638 u114 114),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6861 u68 68),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4255 u90 90) u91 91),(R Z7751 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z5248,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,(R Z5837 u127 127),Z2057,Z2057⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6996 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4570,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1484,(R Z5371 u90 90),Z1484,Z1484⟩,⟨Z2262,Z6406,Z2262,Z2262⟩,⟨Z3443,Z7153,Z3443,Z3443⟩⟩,⟨⟨(R Z754 u80 80),Z4828,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1726,(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),Z1726,Z1726⟩,⟨Z2567,(R Z6742 u68 68),Z2567,Z2567⟩,⟨Z3644,(R Z7360 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,Z7636,(R u65 Z67 65)⟩,⟨Z1051,(R Z5152 u84 84),Z1051,Z1051⟩,⟨Z1928,(R (R Z5699 u56 56) u120 120),Z1928,Z1928⟩,⟨(R (R Z2848 u53 53) u56 56),Z6885,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4312 u90 90) u127 127),(R Z7778 u108 108),(R u7 Z337 7)⟩,⟨Z1203,(R Z5297 u127 127),Z1203,Z1203⟩,⟨(R u57 Z2093 57),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3204 126),Z7039,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u16 Z564 16),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1558,(R (R Z5402 u90 90) u127 127),Z1558,Z1558⟩,⟨(R (R Z2344 u110 110) u125 125),Z6510,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3505,Z7209,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z825 1),(R Z4867 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1763 u114 114),(R Z5520 u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2634,(R Z6771 u68 68),Z2634,Z2634⟩,⟨Z3696,Z7496,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,Z4006,Z7676,Z163⟩,⟨(R Z1102 u30 30),(R (R Z5186 u84 84) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1974 u110 110),(R (R Z5744 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2948 57),Z6903,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4360 u56 56) u91 91) u120 120),(R Z7819 u108 108),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R Z5322 u90 90) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2147,Z6038,Z2147,Z2147⟩,⟨Z3322,(R Z7085 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z644,(R Z4751 u84 84),Z644,Z644⟩,⟨(R Z1603 u127 127),(R Z5429 u91 91),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2409,Z6626,Z2409,Z2409⟩,⟨Z3547,(R Z7261 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z877,(R Z5060 u84 84),Z877,Z877⟩,⟨(R u107 Z1805 107),(R (R Z5569 u56 56) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2657,(R (R Z6808 u28 28) u68 68),Z2657,Z2657⟩,⟨Z3750,(R Z7529 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3800,(R Z7588 u28 28),(R u1 Z17 1)⟩,⟨Z940,(R (R Z5095 u84 84) u91 91),Z940,Z940⟩,⟨Z1835,(R Z5611 u114 114),Z1835,Z1835⟩,⟨(R Z2691 u56 56),(R (R Z6841 u28 28) u68 68),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7723 u108 108),(R Z297 u78 78)⟩,⟨Z1127,(R Z5217 u91 91),Z1127,Z1127⟩,⟨(R u71 Z2019 71),(R Z5782 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6965,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z481,Z4506,Z481,Z481⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6286,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3382,(R Z7130 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R Z4800 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6725 u68 68),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3609,Z7332,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R Z7608 u108 108),(R u65 Z34 65)⟩,⟨Z983,(R (R (R Z5135 u56 56) u84 84) u120 120),Z983,Z983⟩,⟨Z1876,(R (R Z5644 u56 56) u120 120),Z1876,Z1876⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6865 u68 68) u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4276 u90 90),(R (R Z7759 u28 28) u108 108),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z5262 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,(R (R Z5842 u114 114) u127 127),Z2069,Z2069⟩,⟨(R Z3121 u108 108),(R Z7005 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u107 Z526 107),Z4624,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1495 u125 125),(R (R Z5376 u90 90) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2267 u43 43),Z6426,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3454,(R Z7159 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4842,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1734,(R (R Z5502 u91 91) u127 127),Z1734,Z1734⟩,⟨Z2579,(R Z6748 u68 68),Z2579,Z2579⟩,⟨Z3651,Z7370,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R Z7647 u28 28),(R u65 Z71 65)⟩,⟨(R u117 Z1064 117),(R Z5165 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1950,(R Z5711 u114 114),Z1950,Z1950⟩,⟨(R u117 Z2863 117),Z6890,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4328 u91 91),(R Z7783 u108 108),(R u7 Z341 7)⟩,⟨Z1210,(R (R Z5304 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u121 Z2115 121),(R Z5978 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3231,(R Z7049 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R (R Z596 u68 68) u108 108),(R (R Z4698 u56 56) u120 120),(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨Z1566,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1566,Z1566⟩,⟨(R u62 Z2351 62),Z6530,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3515,(R Z7223 u108 108),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4886 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,(R (R Z5539 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2642,(R Z6777 u68 68),Z2642,Z2642⟩,⟨Z3713,Z7506,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4022,(R Z7692 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R Z5195 u90 90),Z1106,Z1106⟩,⟨(R u7 Z1981 7),(R Z5752 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z6919,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4411 u56 56) u120 120),(R Z7833 u108 108),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5327 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2159,Z6074,Z2159,Z2159⟩,⟨Z3328,Z7090,Z3328,Z3328⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4762 u84 84) u114 114),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u16 Z1614 16),(R Z5435 u91 91),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2426 u43 43),Z6666,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3564,Z7273,Z3564,Z3564⟩⟩,⟨⟨Z882,(R Z5066 u84 84),Z882,Z882⟩,⟨Z1819,(R (R Z5576 u114 114) u127 127),Z1819,Z1819⟩,⟨Z2661,(R Z6812 u68 68),Z2661,Z2661⟩,⟨Z3757,Z7546,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7592 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5101 u84 84) u91 91) u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1843,Z5625,Z1843,Z1843⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z6846 u28 28) u68 68),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4182 u84 84),(R Z7736 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z5225,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,(R Z5817 u114 114),Z2024,Z2024⟩,⟨(R u57 Z3033 57),(R Z6978 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4532 u114 114),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1461,(R Z5356 u90 90),Z1461,Z1461⟩,⟨Z2253,(R Z6362 u28 28),Z2253,Z2253⟩,⟨Z3388,Z7139,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4812 u91 91) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z5486 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z6734 u68 68),Z2507,Z2507⟩,⟨Z3614,Z7346,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,Z7618,(R u1 Z38 1)⟩,⟨(R Z994 u28 28),(R Z5141 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1899,(R (R Z5660 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u62 Z2792 62),(R Z6871 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4288 u90 90),(R (R Z7764 u28 28) u108 108),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z5270,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2078,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2078,Z2078⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7017,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z548,(R Z4652 u114 114),Z548,Z548⟩,⟨(R Z1499 u125 125),(R Z5390 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2316,Z6450,Z2316,Z2316⟩,⟨Z3471,Z7164,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4854,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1749,Z5509,Z1749,Z1749⟩,⟨Z2585,(R Z6756 u68 68),Z2585,Z2585⟩,⟨Z3665,Z7383,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3923,Z7659,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R Z5172 u84 84) u114 114),Z1077,Z1077⟩,⟨Z1957,(R (R Z5729 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z6894,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4337 u91 91),Z7798,(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5312 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5998 u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3235 u64 64),Z7059,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4721 u56 56) u120 120),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1574,(R (R Z5417 u90 90) u127 127),Z1574,Z1574⟩,⟨(R u62 Z2360 62),(R (R Z6554 u28 28) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3522,(R Z7244 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4891 u56 56) u114 114) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u43 43),(R (R Z5548 u56 56) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2646,(R (R Z6796 u28 28) u68 68),Z2646,Z2646⟩,⟨Z3727,Z7516,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4040 u56 56) u120 120),Z7698,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,(R (R Z5202 u90 90) u114 114),Z1110,Z1110⟩,⟨(R u7 Z1990 7),Z5766,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6923,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4429,(R Z7844 u108 108),(R u65 Z430 65)⟩,⟨(R Z1312 u28 28),(R Z5333 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6118,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3351,(R Z7097 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4774,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1637,(R Z5441 u91 91),Z1637,Z1637⟩,⟨(R u107 Z2432 107),(R Z6698 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3570,(R Z7287 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5072 u84 84) u127 127),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1823,(R Z5586 u127 127),Z1823,Z1823⟩,⟨Z2665,(R Z6821 u68 68),Z2665,Z2665⟩,⟨Z3763,(R Z7553 u108 108),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,Z7572,(R u1 Z6 1)⟩,⟨Z921,(R (R Z5080 u84 84) u90 90),Z921,Z921⟩,⟨Z1828,Z5601,Z1828,Z1828⟩,⟨Z2674,(R Z6832 u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4131 u84 84) u91 91),Z7712,(R u14 Z267 14)⟩,⟨Z1118,(R Z5208 u91 91),Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z5772,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6952,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4459 u56 56) u120 120),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R Z1364 u28 28),(R Z5340 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2230 107),Z6226,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3359,(R Z7103 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z4788 u90 90),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1654,(R Z5456 u91 91),Z1654,Z1654⟩,⟨Z2454,(R Z6715 u68 68),Z2454,Z2454⟩,⟨Z3579,(R Z7310 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,Z7598,(R u65 Z27 65)⟩,⟨Z971,(R Z5116 u84 84),Z971,Z971⟩,⟨(R Z1865 u108 108),(R (R Z5635 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2758 117),(R Z6857 u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4242 u56 56) u120 120),(R (R Z7744 u28 28) u108 108),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z5241 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2054 u56 56),(R (R Z5829 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3092 u64 64),(R Z6992 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z505,Z4562,Z505,Z505⟩,⟨Z1476,(R Z5366 u90 90),Z1476,Z1476⟩,⟨Z2259,(R Z6386 u108 108),Z2259,Z2259⟩,⟨Z3427,Z7147,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4823 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1720,(R Z5492 u91 91),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6739 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,(R Z7356 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R Z7623 u108 108),(R u1 Z44 1)⟩,⟨(R Z1047 u53 53),(R (R Z5147 u84 84) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1919,(R Z5693 u114 114),Z1919,Z1919⟩,⟨Z2842,(R Z6877 u68 68),Z2842,Z2842⟩⟩,⟨⟨Z334,(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7772 u108 108),Z334⟩,⟨Z1187,(R (R Z5289 u56 56) u120 120),Z1187,Z1187⟩,⟨Z2083,(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),Z2083,Z2083⟩,⟨(R u126 Z3200 126),(R Z7031 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u16 Z557 16),(R Z4674 u114 114),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1553,(R Z5398 u90 90),Z1553,Z1553⟩,⟨Z2336,(R Z6494 u28 28),Z2336,Z2336⟩,⟨Z3500,Z7181,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),(R Z4862 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,(R Z5515 u114 114),Z1760,Z1760⟩,⟨Z2623,(R Z6765 u68 68),Z2623,Z2623⟩,⟨Z3690,(R Z7491 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3992 u91 91),Z7673,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R (R Z5181 u84 84) u114 114),Z1088,Z1088⟩,⟨Z1969,(R Z5737 u127 127),Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z6899,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4348 u91 91) u114 114),Z7810,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R Z5319 u90 90) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,(R Z6022 u68 68),Z2140,Z2140⟩,⟨Z3317,Z7082,Z3317,Z3317⟩⟩,⟨⟨Z625,(R (R (R Z4728 u56 56) u120 120) u127 127),Z625,Z625⟩,⟨(R Z1600 u91 91),(R (R Z5425 u91 91) u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6602,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3533,(R (R Z7253 u28 28) u108 108),Z3533,Z3533⟩⟩,⟨⟨Z864,(R (R Z5057 u84 84) u90 90),Z864,Z864⟩,⟨(R u107 Z1796 107),(R Z5565 u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2652,(R Z6804 u68 68),Z2652,Z2652⟩,⟨Z3737,(R Z7525 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,Z7582,(R u1 Z14 1)⟩,⟨Z928,(R (R (R Z5087 u84 84) u90 90) u127 127),Z928,Z928⟩,⟨Z1832,(R Z5607 u127 127),Z1832,Z1832⟩,⟨Z2681,(R Z6837 u68 68),Z2681,Z2681⟩⟩,⟨⟨(R Z294 u78 78),(R Z4162 u84 84),Z7718,(R Z294 u78 78)⟩,⟨Z1124,(R Z5214 u91 91),Z1124,Z1124⟩,⟨(R u71 Z2013 71),(R Z5777 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6959,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z456,Z4487,Z456,Z456⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5345 u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2235 107),Z6271,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3376,Z7122,Z3376,Z3376⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1659,(R Z5465 u91 91),Z1659,Z1659⟩,⟨(R u16 Z2472 16),(R (R Z6721 u28 28) u68 68),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3595,Z7325,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,Z7604,(R u65 Z31 65)⟩,⟨Z977,(R Z5122 u84 84),Z977,Z977⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R (R Z5640 u56 56) u114 114) u120 120),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6862 u68 68),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4256 u90 90) u91 91),(R Z7752 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R Z5255 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R Z5838 u114 114),Z2058,Z2058⟩,⟨Z3115,(R (R Z6997 u28 28) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4578 u56 56) u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1485,(R (R Z5372 u90 90) u127 127),Z1485,Z1485⟩,⟨(R Z2264 u43 43),(R Z6410 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3445,(R Z7154 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),(R (R Z4835 u56 56) u120 120),(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨Z1728,(R (R Z5497 u91 91) u114 114),Z1728,Z1728⟩,⟨Z2572,(R Z6743 u68 68),Z2572,Z2572⟩,⟨Z3645,Z7364,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,Z7637,(R u65 Z68 65)⟩,⟨Z1054,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1054,Z1054⟩,⟨Z1931,(R (R Z5705 u56 56) u120 120),Z1931,Z1931⟩,⟨(R (R Z2849 u53 53) u56 56),Z6887,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4320 u91 91),Z7780,(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5300 u56 56) u114 114) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2100 57),(R Z5954 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3206 126),Z7040,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z575,(R (R (R Z4684 u56 56) u114 114) u120 120),Z575,Z575⟩,⟨Z1560,(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),Z1560,Z1560⟩,⟨(R (R Z2345 u110 110) u125 125),Z6514,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3506,(R Z7211 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z827 1),(R Z4877 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1764 u114 114),(R (R Z5529 u56 56) u120 120),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2635,(R Z6772 u68 68),Z2635,Z2635⟩,⟨Z3707,(R Z7497 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z164,Z4010,(R Z7688 u28 28),Z164⟩,⟨Z1103,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1103,Z1103⟩,⟨(R Z1975 u110 110),(R Z5746 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2949 121),Z6911,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4362 u91 91),(R Z7823 u108 108),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2149,Z6046,Z2149,Z2149⟩,⟨Z3323,Z7086,Z3323,Z3323⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4752 u84 84) u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5430 u91 91) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2411,Z6634,Z2411,Z2411⟩,⟨Z3548,Z7265,Z3548,Z3548⟩⟩,⟨⟨Z878,(R Z5061 u84 84),Z878,Z878⟩,⟨(R u107 Z1808 107),Z5570,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2658,(R Z6809 u68 68),Z2658,Z2658⟩,⟨Z3753,Z7533,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R Z7589 u28 28),(R u1 Z18 1)⟩,⟨Z942,(R (R (R Z5096 u84 84) u91 91) u114 114),Z942,Z942⟩,⟨Z1836,(R (R Z5614 u56 56) u120 120),Z1836,Z1836⟩,⟨Z2700,(R (R Z6842 u28 28) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7727 u108 108),(R Z298 u78 78)⟩,⟨Z1128,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1128,Z1128⟩,⟨(R u71 Z2021 71),(R (R Z5786 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),(R Z6967 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4516,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5350 u90 90),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6350,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3384,(R Z7131 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R Z4802 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R Z5471 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R Z6727 u68 68) u108 108),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3610,(R Z7333 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7612,Z35⟩,⟨Z986,(R Z5136 u84 84),Z986,Z986⟩,⟨(R Z1894 u53 53),(R (R Z5650 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2772,(R Z6867 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z326 71),(R Z4284 u90 90),(R Z7760 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z5265 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,(R (R Z5844 u56 56) u120 120),Z2071,Z2071⟩,⟨(R Z3123 u108 108),Z7009,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4638 u56 56) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1496 u125 125),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2295,Z6430,Z2295,Z2295⟩,⟨Z3456,Z7160,Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R Z4846 u56 56) u120 120),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1735,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1735,Z1735⟩,⟨Z2581,(R Z6750 u68 68),Z2581,Z2581⟩,⟨Z3658,Z7377,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3895,(R (R Z7648 u28 28) u108 108),(R Z87 u68 68)⟩,⟨(R u117 Z1067 117),(R (R Z5166 u84 84) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1951,(R (R Z5714 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u117 Z2864 117),(R Z6891 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4330 u91 91),Z7784,(R u16 (R u7 Z342 7) 16)⟩,⟨Z1222,(R Z5306 u127 127),Z1222,Z1222⟩,⟨(R u121 Z2117 121),(R Z5986 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3232 u64 64),Z7054,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z597 u68 68) u80 80) u108 108),(R (R Z4699 u56 56) u120 120),(R (R (R Z597 u68 68) u80 80) u108 108),(R (R (R Z597 u68 68) u80 80) u108 108)⟩,⟨Z1569,(R (R Z5411 u90 90) u127 127),Z1569,Z1569⟩,⟨(R u62 Z2354 62),(R Z6534 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3517,Z7232,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z845 65),Z4887,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,Z5543,Z1771,Z1771⟩,⟨Z2643,(R Z6793 u68 68),Z2643,Z2643⟩,⟨Z3715,(R Z7512 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4026 u114 114),(R (R Z7693 u28 28) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R Z5197 u90 90),Z1107,Z1107⟩,⟨(R u7 Z1984 7),Z5761,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z6920,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4412 u56 56) u120 120),(R Z7837 u108 108),(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5329 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2161,Z6078,Z2161,Z2161⟩,⟨Z3333,(R Z7091 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z651,(R (R (R Z4765 u56 56) u84 84) u120 120),Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5436 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u43 43),Z6678,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3566,(R Z7274 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5067 u84 84) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1820,(R (R Z5578 u56 56) u120 120),Z1820,Z1820⟩,⟨Z2662,(R Z6813 u68 68),Z2662,Z2662⟩,⟨Z3759,Z7547,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R (R Z7593 u28 28) u108 108),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R Z5109 u84 84) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1845,(R Z5626 u114 114),Z1845,Z1845⟩,⟨(R (R Z2716 u84 84) u114 114),(R (R Z6847 u28 28) u68 68),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4186 u84 84) u127 127),(R (R Z7737 u28 28) u108 108),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),Z5227,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R (R Z5820 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u121 Z3046 121),(R Z6982 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4534,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2254,Z6370,Z2254,Z2254⟩,⟨Z3390,(R Z7141 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),Z4813,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R (R Z5487 u91 91) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),(R Z6735 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z7347,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R Z7619 u108 108),(R u1 Z39 1)⟩,⟨(R Z996 u28 28),(R (R Z5142 u84 84) u114 114),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1902,(R (R Z5669 u56 56) u120 120),Z1902,Z1902⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6872 u68 68),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4292 u90 90) u114 114),(R Z7766 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z5271 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u120 120),(R Z5852 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z3181 62),(R Z7018 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z550,(R (R Z4662 u56 56) u120 120),Z550,Z550⟩,⟨(R u126 Z1530 126),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2318,Z6462,Z2318,Z2318⟩,⟨Z3472,Z7165,Z3472,Z3472⟩⟩,⟨⟨(R u16 Z775 16),(R (R Z4856 u56 56) u120 120),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1751,Z5510,Z1751,Z1751⟩,⟨Z2586,(R Z6758 u68 68),Z2586,Z2586⟩,⟨Z3668,(R Z7384 u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3947,Z7660,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5173 u84 84),Z1079,Z1079⟩,⟨Z1960,Z5730,Z1960,Z1960⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4340 u91 91),(R Z7799 u108 108),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5313 u90 90) u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6002 u68 68),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3302 126),Z7061,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4722 u56 56) u120 120),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1577,(R Z5418 u91 91),Z1577,Z1577⟩,⟨(R u62 Z2362 62),(R Z6562 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3524,(R Z7248 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z853 65),(R Z4892 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u43 43),Z5549,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2647,(R Z6799 u68 68),Z2647,Z2647⟩,⟨Z3729,Z7517,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4042,Z7699,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,(R Z5203 u90 90),Z1113,Z1113⟩,⟨(R u7 Z1992 7),(R Z5767 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6925,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4431,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5334 u90 90) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2187 u110 110),Z6126,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3352,Z7098,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z657 14),(R Z4778 u114 114),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1639,(R (R Z5442 u91 91) u127 127),Z1639,Z1639⟩,⟨(R u107 Z2434 107),Z6702,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3572,(R Z7288 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5073 u84 84) u90 90) u91 91),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1824,Z5590,Z1824,Z1824⟩,⟨Z2666,(R Z6823 u68 68),Z2666,Z2666⟩,⟨Z3776,(R Z7557 u108 108),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R Z7578 u28 28),(R u1 Z7 1)⟩,⟨Z922,(R (R Z5081 u84 84) u90 90),Z922,Z922⟩,⟨Z1829,(R Z5602 u114 114),Z1829,Z1829⟩,⟨Z2675,(R Z6833 u68 68),Z2675,Z2675⟩⟩,⟨⟨Z270,(R Z4142 u84 84),Z7713,Z270⟩,⟨Z1119,(R Z5209 u91 91),Z1119,Z1119⟩,⟨(R u71 Z2007 71),(R Z5773 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6953,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4460 u56 56) u120 120),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R Z1365 u28 28),(R Z5341 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2232 107),Z6266,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3372,Z7109,Z3372,Z3372⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4789 u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1655 u80 80),(R (R Z5458 u91 91) u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2459,(R Z6717 u68 68),Z2459,Z2459⟩,⟨Z3589,Z7314,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,Z7599,(R u65 Z28 65)⟩,⟨Z973,(R Z5117 u84 84),Z973,Z973⟩,⟨(R (R Z1866 u68 68) u108 108),Z5636,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u117 Z2761 117),(R Z6858 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4243 u56 56) u120 120),(R Z7749 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R Z5244 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u56 56),(R (R Z5835 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6993 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z514,Z4564,Z514,Z514⟩,⟨Z1479,(R (R Z5367 u90 90) u114 114),Z1479,Z1479⟩,⟨Z2260,Z6394,Z2260,Z2260⟩,⟨Z3428,(R Z7148 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),(R Z4825 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,(R (R Z5493 u91 91) u127 127),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6740 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3633,(R Z7357 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R Z7627 u108 108),(R u1 Z45 1)⟩,⟨(R Z1048 u53 53),(R Z5150 u84 84),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1924,(R (R (R Z5695 u56 56) u114 114) u120 120),Z1924,Z1924⟩,⟨Z2843,(R (R Z6879 u68 68) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z335 7),(R Z4306 u90 90),Z7776,(R u7 Z335 7)⟩,⟨Z1193,(R Z5292 u114 114),Z1193,Z1193⟩,⟨(R u57 Z2089 57),(R (R Z5866 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3201 126),(R Z7033 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u16 Z559 16),(R (R (R Z4681 u56 56) u114 114) u120 120),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1554,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1554,Z1554⟩,⟨Z2339,Z6502,Z2339,Z2339⟩,⟨Z3501,Z7182,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),Z4863,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u114 114),(R (R Z5518 u56 56) u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2626,(R (R Z6769 u28 28) u68 68),Z2626,Z2626⟩,⟨Z3691,Z7494,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z161,Z4000,(R Z7674 u108 108),Z161⟩,⟨(R Z1097 u30 30),(R (R (R Z5182 u84 84) u114 114) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1971 u110 110),(R (R (R Z5740 u56 56) u114 114) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2946 57),Z6900,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4350 u91 91),(R Z7812 u108 108),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R (R Z5320 u90 90) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2141,(R Z6026 u68 68),Z2141,Z2141⟩,⟨Z3318,Z7083,Z3318,Z3318⟩⟩,⟨⟨Z638,(R Z4730 u127 127),Z638,Z638⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5426 u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2401,(R Z6614 u108 108),Z2401,Z2401⟩,⟨Z3545,Z7258,Z3545,Z3545⟩⟩,⟨⟨Z866,(R (R Z5058 u84 84) u91 91),Z866,Z866⟩,⟨Z1797,(R Z5566 u114 114),Z1797,Z1797⟩,⟨Z2655,(R Z6806 u68 68),Z2655,Z2655⟩,⟨Z3739,(R Z7526 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3791,(R Z7584 u108 108),(R u1 Z15 1)⟩,⟨Z935,(R (R Z5092 u84 84) u91 91),Z935,Z935⟩,⟨Z1833,Z5609,Z1833,Z1833⟩,⟨Z2682,(R (R Z6839 u28 28) u68 68),Z2682,Z2682⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4168 u84 84) u114 114),(R Z7719 u108 108),(R Z295 u78 78)⟩,⟨Z1125,(R Z5215 u91 91),Z1125,Z1125⟩,⟨(R u71 Z2016 71),(R (R Z5778 u114 114) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R Z6961 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u14 Z459 14),Z4494,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5346 u90 90) u114 114),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6274,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3378,(R Z7124 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4798 u90 90) u127 127),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u1 Z1663 1),(R Z5466 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2475 u64 64),(R Z6723 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3596,Z7326,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7605,(R u65 Z32 65)⟩,⟨Z980,(R (R (R Z5124 u56 56) u84 84) u120 120),Z980,Z980⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5641 u114 114),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6863 u68 68),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4264 u90 90),(R Z7754 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z5258,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2061,(R (R (R Z5840 u56 56) u114 114) u120 120),Z2061,Z2061⟩,⟨(R Z3118 u108 108),Z7002,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z519 u43 43),Z4582,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1487,(R Z5374 u90 90),Z1487,Z1487⟩,⟨(R Z2265 u43 43),Z6418,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3447,Z7155,Z3447,Z3447⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4836,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1729,(R (R (R Z5498 u91 91) u114 114) u127 127),Z1729,Z1729⟩,⟨Z2573,(R (R Z6744 u68 68) u108 108),Z2573,Z2573⟩,⟨Z3647,(R Z7366 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R Z7639 u108 108),(R u65 Z69 65)⟩,⟨(R u117 Z1056 117),(R Z5155 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1934,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1934,Z1934⟩,⟨(R Z2850 u56 56),Z6888,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4324 u91 91),Z7781,(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1206 u56 56),(R Z5301 u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2102 57),(R Z5958 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3208 126),(R Z7043 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z593 u68 68) u80 80),(R Z4686 u114 114),(R (R Z593 u68 68) u80 80),(R (R Z593 u68 68) u80 80)⟩,⟨Z1563,(R (R Z5406 u90 90) u114 114),Z1563,Z1563⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6518 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3509,(R Z7217 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z833,(R Z4882 u127 127),Z833,Z833⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨Z2637,(R Z6773 u68 68),Z2637,Z2637⟩,⟨Z3708,Z7499,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z165,Z4012,(R Z7690 u28 28),Z165⟩,⟨Z1104,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1104,Z1104⟩,⟨(R Z1976 u110 110),(R (R Z5750 u56 56) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2951 121),(R Z6913 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4364 u91 91),Z7825,(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),(R (R Z5325 u90 90) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2151,Z6050,Z2151,Z2151⟩,⟨Z3325,Z7088,Z3325,Z3325⟩⟩,⟨⟨(R Z647 u78 78),(R Z4755 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5432 u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2415,(R Z6638 u108 108),Z2415,Z2415⟩,⟨Z3550,Z7266,Z3550,Z3550⟩⟩,⟨⟨Z879,(R Z5062 u84 84),Z879,Z879⟩,⟨Z1814,(R Z5571 u127 127),Z1814,Z1814⟩,⟨Z2659,(R Z6810 u68 68),Z2659,Z2659⟩,⟨Z3754,(R Z7535 u108 108),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R Z7590 u28 28),(R u65 Z19 65)⟩,⟨Z943,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z943,Z943⟩,⟨Z1837,Z5615,Z1837,Z1837⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z6843 u28 28) u68 68),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7734 u28 28),(R u7 Z304 7)⟩,⟨Z1129,(R Z5220 u91 91),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3029 57),(R Z6972 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4524,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5351 u90 90) u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6354,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3385,(R Z7132 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4807 u91 91) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R (R Z5472 u91 91) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6731 u68 68),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3611,Z7337,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,Z7613,(R u1 Z36 1)⟩,⟨Z989,(R Z5138 u84 84),Z989,Z989⟩,⟨(R Z1895 u53 53),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u62 Z2789 62),(R Z6869 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4285 u90 90),(R Z7761 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R Z5267 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,(R Z5846 u127 127),Z2074,Z2074⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7010,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z546,(R (R Z4640 u56 56) u120 120),Z546,Z546⟩,⟨(R Z1497 u125 125),(R Z5380 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2310,(R Z6434 u108 108),Z2310,Z2310⟩,⟨Z3469,Z7162,Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4849,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1740,(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),Z1740,Z1740⟩,⟨Z2582,(R Z6751 u68 68),Z2582,Z2582⟩,⟨Z3661,Z7378,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,(R Z3903 u84 84),Z7654,Z88⟩,⟨Z1070,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1070,Z1070⟩,⟨Z1953,Z5715,Z1953,Z1953⟩,⟨(R (R Z2876 u120 120) u127 127),Z6892,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4331 u91 91),(R Z7787 u108 108),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1229 u84 84),(R (R Z5310 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),(R (R Z5990 u28 28) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3233 u64 64),Z7055,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z598 u68 68) u80 80) u108 108),Z4702,(R (R (R Z598 u68 68) u80 80) u108 108),(R (R (R Z598 u68 68) u80 80) u108 108)⟩,⟨Z1571,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1571,Z1571⟩,⟨(R u62 Z2356 62),(R Z6538 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3519,Z7241,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z847 65),(R Z4888 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),Z5544,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2644,(R Z6794 u68 68),Z2644,Z2644⟩,⟨Z3725,Z7514,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4030,(R Z7695 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5198 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z5762 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z6921,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4420 u127 127),(R Z7839 u108 108),(R u65 Z427 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5330 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2162,Z6094,Z2162,Z2162⟩,⟨Z3339,Z7095,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4768 u90 90),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1633,(R (R Z5437 u91 91) u114 114),Z1633,Z1633⟩,⟨(R u107 Z2428 107),Z6682,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3568,(R Z7279 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1821,(R (R Z5584 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2663,(R (R Z6814 u68 68) u108 108),Z2663,Z2663⟩,⟨Z3760,(R Z7548 u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R Z7594 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1847,(R (R Z5629 u56 56) u120 120),Z1847,Z1847⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6850 u68 68),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4187 u84 84) u127 127),(R Z7741 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R Z5232 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z5821,Z2041,Z2041⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6985,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4542 u56 56) u120 120),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1470 u30 30),(R Z5361 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2256,Z6374,Z2256,Z2256⟩,⟨Z3422,Z7142,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),Z4815,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R (R Z5488 u91 91) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6736 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3616,(R Z7349 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,Z7620,(R u1 Z41 1)⟩,⟨Z1023,(R Z5143 u84 84),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R (R Z5684 u56 56) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6873 u68 68),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4294 u90 90),(R Z7768 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),(R (R (R Z5854 u56 56) u114 114) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3188 62),Z7022,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u16 Z551 16),(R (R Z4663 u56 56) u120 120),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u126 Z1535 126),(R Z5395 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2319,Z6466,Z2319,Z2319⟩,⟨Z3475,(R Z7167 u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u16 Z777 16),Z4857,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1753,Z5511,Z1753,Z1753⟩,⟨Z2613,(R Z6759 u68 68),Z2613,Z2613⟩,⟨Z3670,Z7385,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3978 u84 84),Z7661,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1080,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1080,Z1080⟩,⟨Z1962,(R Z5732 u114 114),Z1962,Z1962⟩,⟨(R u57 Z2941 57),Z6896,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4343 u91 91),Z7800,(R u71 Z370 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5314 u90 90) u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R Z6006 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),Z7062,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4723 u56 56) u120 120),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1578,(R Z5421 u91 91),Z1578,Z1578⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6566 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3525,(R Z7250 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4893 u114 114) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),(R Z5550 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2648,(R Z6800 u68 68),Z2648,Z2648⟩,⟨Z3732,(R Z7518 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4046 u127 127),Z7705,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z5768 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6926,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,Z4440,Z436,Z436⟩,⟨Z1358,(R Z5335 u90 90),Z1358,Z1358⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6130 u28 28),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3353,Z7099,Z3353,Z3353⟩⟩,⟨⟨(R u14 Z659 14),Z4782,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1641,(R Z5447 u91 91),Z1641,Z1641⟩,⟨(R u107 Z2438 107),Z6710,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3574,Z7307,Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5075 u84 84) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1825,(R Z5592 u114 114),Z1825,Z1825⟩,⟨Z2668,(R (R Z6825 u68 68) u108 108),Z2668,Z2668⟩,⟨Z3778,Z7559,Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37009 ok37009)
