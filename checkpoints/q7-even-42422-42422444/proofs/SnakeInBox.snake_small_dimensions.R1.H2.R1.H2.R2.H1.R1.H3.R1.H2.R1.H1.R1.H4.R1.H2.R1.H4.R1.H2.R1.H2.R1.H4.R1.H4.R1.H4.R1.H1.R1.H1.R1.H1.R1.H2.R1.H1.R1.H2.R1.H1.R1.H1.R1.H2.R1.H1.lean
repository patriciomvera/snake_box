import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s39061 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490145) (lf 6494001588452941152268) (lf 155653)) (node (lf 125905692565637) (lf 9150593950447406153752) (lf 1071971072872398928) (lf 125905692565637)) (node (lf 58829979607107) (lf 8265060181606887161914) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030211084363) (lf 134705744969832) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 900803498022609030) (lf 10200743947) (lf 7674638249566820237332) (lf 900803498022609030)) (node (lf 103915728511117) (lf 1035937872303685660) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724066449) (lf 9150611991234194735176) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988264484952) (lf 1130517867491098672) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1812111379) (lf 139647305891892) (lf 792718201376342042) (lf 1812111379)) (node (lf 11585104751532957909018) (lf 13690830888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761947) (lf 16643981418) (lf 761947) (lf 761947)) (node (lf 3318163) (lf 1103512766159634536) (lf 3318163) (lf 3318163))) (node (node (lf 981886983751221386) (lf 16644104312) (lf 8781695104366632828964) (lf 981886983751221386)) (node (lf 15235342531) (lf 136350985551916) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 1103472078591655956) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 792708305771692040) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335431) (lf 3506539) (lf 1044936278015803404) (lf 1335431)) (node (lf 57727112241189) (lf 125351036780572) (lf 122052099637316) (lf 57727112241189)) (node (lf 59928820162635) (lf 125356808634426) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315497005) (lf 1130517866685792292) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 125351036682247) (lf 891794095985967124) (lf 112711552868493)) (node (lf 7449468971) (lf 1117012562409111580) (lf 7449468971) (lf 7449468971)) (node (lf 5973368901) (lf 9371954907919625748556) (lf 5973368901) (lf 5973368901)) (node (lf 1007725) (lf 138003608961118) (lf 1007725) (lf 1007725))) (node (node (lf 3556974613) (lf 1144016569262653498) (lf 101166211137574) (lf 3556974613)) (node (lf 105565801365676) (lf 15435874344) (lf 105565801365676) (lf 105565801365676)) (node (lf 53332690034719) (lf 1130493675550572552) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326221) (lf 6124985639985762959368) (lf 3326221) (lf 3326221))) (node (node (lf 12819112095) (lf 1143997876691763224) (lf 909818390100131878) (lf 12819112095)) (node (lf 12027736542807803314182) (lf 1026926274868150324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041039229092) (lf 1130534358286712852) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244351) (lf 1044909887320522760) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 8559982885914686996500) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 109955995041820) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062970472298815628) (lf 8265123235300205346880) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 17047609550) (lf 1103496269055787046) (lf 17047609550) (lf 17047609550))) (node (node (lf 647215) (lf 123154362794024) (lf 127554087092246) (lf 647215)) (node (lf 12886352016) (lf 139646433312796) (lf 12886352016) (lf 12886352016)) (node (lf 14899888326) (lf 125358956118106) (lf 14899888326) (lf 14899888326)) (node (lf 1941693) (lf 134703462531140) (lf 1941693) (lf 1941693))) (node (node (lf 13745439023113) (lf 13691347020) (lf 909835987118014534) (lf 13745439023113)) (node (lf 17114325151) (lf 9150422824656682041388) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 1130517864806744072) (lf 14967070927) (lf 14967070927)) (node (lf 3522841) (lf 720660611901636616) (lf 3522841) (lf 3522841))) (node (node (lf 1008911880453079184) (lf 981868287690702872) (lf 1044928579018358826) (lf 1008911880453079184)) (node (lf 57729796874311) (lf 1117004865827602484) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777095) (lf 138004682096662) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211591) (lf 6272559594774731063308) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 83571943604235) (lf 6272631656766815633428) (lf 1368199)) (node (lf 59926403915789) (lf 12482723868) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893198023) (lf 139650862661696) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 1130517867088445482) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 105557411659787) (lf 122052099637270) (lf 3288473609)) (node (lf 12819308711) (lf 123151745187880) (lf 12819308711) (lf 12819308711)) (node (lf 104576584825608357357961290) (lf 9371981940512506298464) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153061709118423230) (lf 1130534361642156102) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 32437673631771) (lf 15033524320) (lf 7453277329477995986980) (lf 32437673631771)) (node (lf 141300197695665) (lf 981879283881033772) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025113761) (lf 1103475376589717516) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211559) (lf 738665110243147784) (lf 3211559) (lf 3211559))) (node (node (lf 11476983971) (lf 8265042148516679974936) (lf 8781695110963702595632) (lf 11476983971)) (node (lf 128107132035271) (lf 15435874356) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273269289) (lf 134701181567012) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424597) (lf 1071933684510277644) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 8560036924712169029644) (lf 286731)) (node (lf 1026915284114751620) (lf 9371981900930087698456) (lf 1071978769453793374) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 9150503897146556252218) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 1130494776941264932) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 9060122652) (lf 855785094202769428) (lf 352267)) (node (lf 6936768500368374268044) (lf 981896874993221660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 941365585509941392) (lf 136352864600136) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956185273) (lf 1103509463866605616) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10403094675) (lf 981886979388424203) (lf 1044936278955327514) (lf 10403094675)) (node (lf 103916399583387) (lf 1035947767908483112) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321741) (lf 16442679364) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 720652915320127496) (lf 3383707) (lf 3383707))) (node (node (lf 1279072873654468628) (lf 1144050654123114616) (lf 8560081975002093977638) (lf 1279072873654468628)) (node (lf 42336097181763) (lf 900822184887795764) (lf 42336097181763) (lf 42336097181763)) (node (lf 1876069) (lf 792714906532446228) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 8560081958509419560968) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597579) (lf 3260783) (lf 1044912086343942156) (lf 1597579)) (node (lf 26940786647049) (lf 139646432772124) (lf 999910174259609674) (lf 26940786647049)) (node (lf 59928551710733) (lf 9371981919621785370682) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906480301) (lf 1130534359360454692) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 1105948) (lf 936830092259754004) (lf 7527046280383705464964)) (node (lf 1450033) (lf 123152416636956) (lf 1450033) (lf 1450033)) (node (lf 6241853461) (lf 9371981929517390020684) (lf 6241853461) (lf 6241853461)) (node (lf 2105595) (lf 138004682702958) (lf 2105595) (lf 2105595))) (node (node (lf 83572884127876) (lf 1035933476740448320) (lf 93469226500138) (lf 83572884127876)) (node (lf 69823350956091) (lf 17046683688) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913153249393756454942) (lf 1103478674856214536) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260687) (lf 7305577260705321746440) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 1026904284635398168) (lf 8560289140584953397286) (lf 14966841503)) (node (lf 13893181639) (lf 1144019866924613684) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 137999849668630) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 909801897425715208) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 792721505279934484) (lf 10000343173)) (node (lf 102266125508746) (lf 125351036878876) (lf 102266125508746) (lf 102266125508746)) (node (lf 6376005711) (lf 8486511185782886891584) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 1130525563401519142) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 9329000488) (lf 101166210138134) (lf 1302673)) (node (lf 1532083) (lf 94561490010152) (lf 1532083) (lf 1532083)) (node (lf 8120901705) (lf 9371981937213971415130) (lf 8120901705) (lf 8120901705)) (node (lf 69826975227999) (lf 16845045828) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1261056275853262868) (lf 1035947770391609434) (lf 114359947427920) (lf 1261056275853262868)) (node (lf 21475369022) (lf 9150449846254446313516) (lf 21475369022) (lf 21475369022)) (node (lf 17114587295) (lf 1103509461182251016) (lf 17114587295) (lf 17114587295)) (node (lf 3293467) (lf 747685508200841224) (lf 3293467) (lf 3293467))) (node (node (lf 2617548835) (lf 83569997676568) (lf 101166881636400) (lf 2617548835)) (node (lf 57729259986953) (lf 119853881704500) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526567) (lf 1130496975293464602) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 666609715228344332) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926082057) (lf 83564762955787) (lf 738671708655091732) (lf 40134926082057)) (node (lf 11068532859376786243596) (lf 918839882200645660) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714439) (lf 9150503904843137646664) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 1103509463463952426) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 119856096297012) (lf 738678310154043418) (lf 10805715085)) (node (lf 12349489318) (lf 864793387331960872) (lf 12349489318) (lf 12349489318)) (node (lf 122610379350171) (lf 139653010145376) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067201) (lf 1103509465611436106) (lf 17249067201) (lf 17249067201))) (node (node (lf 50031738724379) (lf 15301640203) (lf 8781442902787499622436) (lf 50031738724379)) (node (lf 9445602264933595480224) (lf 8412724198492798189612) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214564942032) (lf 138001058463756) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326247) (lf 8781388844198808289288) (lf 3326247) (lf 3326247))) (node (node (lf 15235113123) (lf 9150485864056349065240) (lf 114361557975108) (lf 15235113123)) (node (lf 127557309112518) (lf 16643981364) (lf 127557309112518) (lf 127557309112518)) (node (lf 66527500509225) (lf 134701986873392) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359067) (lf 738678309214519308) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3408231) (lf 8560054939110678544396) (lf 548899)) (node (lf 10846892702916925472774) (lf 139648178307096) (lf 936853182003937342) (lf 10846892702916925472774)) (node (lf 8043708269824413548682) (lf 981886980462428218) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288167125515646877738) (lf 792723702625468452) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1400971) (lf 102258473926667) (lf 1044936278552674324) (lf 1400971)) (node (lf 8707709974640019669132) (lf 112157300195356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 8486484170782192386124) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 138001461477438) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 102263910383674) (lf 999883785980543002) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 1144034160575987752) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241755165) (lf 1103463281693196296) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 828739306377019400) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 837753097467166744) (lf 909828290939273254) (lf 1302559)) (node (lf 6778593349) (lf 102261695397940) (lf 6778593349) (lf 6778593349)) (node (lf 13134568226422340206660) (lf 134700107071508) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522869) (lf 936849886690279432) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 792714901499068436) (lf 7158066364012550996100)) (node (lf 10920940892388331929636) (lf 981879282806915100) (lf 8781695128555888640080) (lf 10920940892388331929636)) (node (lf 59928551661581) (lf 136351925076026) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291535) (lf 134702523793446) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385041) (lf 136348770959388) (lf 1044916484390453268) (lf 385041)) (node (lf 11215841098488869093392) (lf 1035953265466703900) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531272257321074708) (lf 139651667968076) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 2105589) (lf 1130514569895690302) (lf 2105589) (lf 2105589))) (node (node (lf 10000416900) (lf 1144019867797536832) (lf 108864000491590) (lf 10000416900)) (node (lf 11732696719070832476190) (lf 94565113954348) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101321435) (lf 1103486371437723656) (lf 15101321435) (lf 15101321435)) (node (lf 3211543) (lf 87970057207816) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454623) (lf 7084324427007554584600) (lf 8560081977201117233194) (lf 123708011454623)) (node (lf 15503843527) (lf 1026930672914726964) (lf 15503843527) (lf 15503843527)) (node (lf 65428391780423) (lf 16845832214) (lf 65428391780423) (lf 65428391780423)) (node (lf 3506497) (lf 1044909887320686600) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 891800697082265620) (lf 11074183301)) (node (lf 26941055131685) (lf 136347495333916) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 9371954901322555981888) (lf 7449731147) (lf 7449731147)) (node (lf 1007699) (lf 1130500274902138922) (lf 1007699) (lf 1007699))) (node (node (lf 1302663) (lf 837764092583575559) (lf 96761587040278) (lf 1302663)) (node (lf 12550824083) (lf 1035922479140667432) (lf 12550824083) (lf 12550824083)) (node (lf 53332287234073) (lf 136354072559706) (lf 53332287234073) (lf 53332287234073)) (node (lf 14093884496544902529118) (lf 138004682096708) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094446217) (lf 14630469643) (lf 747687704002871332) (lf 101715094446217)) (node (lf 106115691421857) (lf 109962706092076) (lf 106115691421857) (lf 106115691421857)) (node (lf 12986944728738600517712) (lf 666609718919331852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473693) (lf 87970057584648) (lf 3473693) (lf 3473693))) (node (node (lf 3422871587) (lf 7379535382582227583000) (lf 855780692129726512) (lf 3422871587)) (node (lf 57730333745221) (lf 1026943867054456884) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071984270166999206) (lf 137999044608026) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3244363) (lf 666609716570521612) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760605869319544422404) (lf 83572212269080) (lf 747678907909849108) (lf 79791760605869319544422404)) (node (lf 130304007577771) (lf 1035933474257109020) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395977) (lf 9150566955237920948296) (lf 53331750395977) (lf 53331750395977)) (node (lf 1126034062429536434) (lf 138001058758704) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 11879456905) (lf 126453166161972) (lf 891800697484918810) (lf 11879456905)) (node (lf 16711688377) (lf 102261695397928) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 1144039658134257764) (lf 120410684874907) (lf 120410684874907)) (node (lf 1157564758855778496) (lf 1103509466014089296) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 85232590957989897477251082) (lf 15435874315) (lf 101166076330020) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 9371954890327439704108) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564843680) (lf 1130517865075179532) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195179) (lf 747672310840082440) (lf 3195179) (lf 3195179))) (node (node (lf 55528357437477) (lf 981868288764755992) (lf 936857586492899398) (lf 55528357437477)) (node (lf 1044949476249747592) (lf 8265006138411358617658) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108608659657) (lf 16845635652) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539291) (lf 855771899526365196) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 101164465553420) (lf 1204357)) (node (lf 15503515811) (lf 105557411561500) (lf 108857557303364) (lf 15503515811)) (node (lf 981897982089117834) (lf 123157785346106) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742797) (lf 134701180813348) (lf 7315742797) (lf 7315742797))) (node (node (lf 80999653353768227677749252) (lf 112155286536203) (lf 936830091722784788) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1008926169741606940) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 8412724216084984234060) (lf 1728707) (lf 1728707)) (node (lf 1007675) (lf 138002266783818) (lf 1007675) (lf 1007675))) (node (node (lf 1946329107) (lf 1116994971229945914) (lf 792723705108496420) (lf 1946329107)) (node (lf 9224227823600260169882) (lf 15301640232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160135155916) (lf 1130488177992351752) (lf 123160135155916) (lf 123160135155916)) (node (lf 3195149) (lf 8559919828922833928200) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 1026904284635299864) (lf 1044936279760633894) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 900825483422728244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474425509) (lf 134700107235348) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473723) (lf 855758701897170952) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 720660612706942996) (lf 2483101701)) (node (lf 58827831894059) (lf 1116987273641295900) (lf 58827831894059) (lf 58827831894059)) (node (lf 990906280989769868) (lf 109964048269376) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773452495) (lf 137999849914406) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 253959) (lf 9060122664) (lf 12349341718) (lf 253959)) (node (lf 106114751766673) (lf 1144039658134208540) (lf 106114751766673) (lf 106114751766673)) (node (lf 14899888326) (lf 1008926170412744794) (lf 14899888326) (lf 14899888326)) (node (lf 2007277) (lf 1130525565012131902) (lf 2007277) (lf 2007277))) (node (node (lf 1252013892092182534) (lf 981896878281670732) (lf 108862389141572) (lf 1252013892092182534)) (node (lf 140200686117023) (lf 7527109346167288709164) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114603743) (lf 1103490769484300296) (lf 17114603743) (lf 17114603743)) (node (lf 3326231) (lf 101164196741128) (lf 3326231) (lf 3326231))) (node (node (lf 123708011454609) (lf 9371720692151699734552) (lf 1071957877793341482) (lf 123708011454609)) (node (lf 48933166964805) (lf 1008918473160097844) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214755541699262988326) (lf 138002668584982) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227973) (lf 5682263784414951669772) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 3383707) (lf 999887088139354132) (lf 188423)) (node (lf 59926403964965) (lf 981886979388424220) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448523) (lf 12885770304) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 138000118349866) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 11543863340) (lf 127555697704982) (lf 1187857)) (node (lf 1387137825643986964) (lf 1144008871808172072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 125359358771296) (lf 1794139) (lf 1794139)) (node (lf 141304358756543) (lf 1103503967784779846) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 101165808427156) (lf 1144034160575987723) (lf 765702102512386084) (lf 101165808427156)) (node (lf 141300197744817) (lf 8412634126500250615852) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401323098192) (lf 1103472078054785036) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195173) (lf 1071944681372106760) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 102264782405656) (lf 891809489148756016) (lf 11208532131)) (node (lf 48933703852041) (lf 1144037459110920244) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755045) (lf 137999044771866) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244369) (lf 87970325643276) (lf 3244369) (lf 3244369)))) (node (node (node (lf 684626317392527492) (lf 981868290710913048) (lf 765693306419363860) (lf 684626317392527492)) (node (lf 103915460059277) (lf 1144019866924613660) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858317001) (lf 123158724870216) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147495) (lf 1103490772168654896) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 1138740) (lf 828753601236353050) (lf 14027202705)) (node (lf 1531963) (lf 12885426216) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1144040757645885542) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227907) (lf 134706147213400) (lf 3227907) (lf 3227907))) (node (node (lf 120409073868947) (lf 868363) (lf 936838887815807012) (lf 120409073868947)) (node (lf 5570650179) (lf 126455380754476) (lf 5570650179) (lf 5570650179)) (node (lf 7181475939) (lf 1130534357749841932) (lf 7181475939) (lf 7181475939)) (node (lf 3440941) (lf 765686709349597192) (lf 3440941) (lf 3440941))) (node (node (lf 88253503491431971867082756) (lf 8412724187497681911832) (lf 936859785516154954) (lf 88253503491431971867082756)) (node (lf 50032947060803) (lf 9371810782835944980538) (lf 50032947060803) (lf 50032947060803)) (node (lf 128108541542600) (lf 138002669240400) (lf 128108541542600) (lf 128108541542600)) (node (lf 3318163) (lf 87970326183948) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 828753600296828940) (lf 286725)) (node (lf 94569074278532) (lf 125354526933016) (lf 122058139484248) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 8486421110491804434490) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084331) (lf 138004279853160) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1138699) (lf 10201686040) (lf 792714904183635988) (lf 1138699)) (node (lf 130304007577741) (lf 109958276907036) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556881) (lf 126457259802696) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161192) (lf 134701986283568) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1812127763) (lf 864793387331960843) (lf 792718202718519322) (lf 1812127763)) (node (lf 11585104751532957843482) (lf 1117004865827602472) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869901) (lf 17046683754) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 1130534363923857512) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539877081226) (lf 16643981323) (lf 828755801064947750) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 139649520484396) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 1103473178103300116) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 7305703361494888349704) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3244397) (lf 855760900920426508) (lf 1597575)) (node (lf 26940786663433) (lf 7113867292) (lf 127550328864836) (lf 26940786663433)) (node (lf 44535388921869) (lf 9371972912422530613306) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429720636300764741676) (lf 134701180977188) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552835717) (lf 125353386082332) (lf 8560181044298291658772) (lf 112711552835717)) (node (lf 4228243495) (lf 1144034160575987740) (lf 4228243495) (lf 4228243495)) (node (lf 5973368853) (lf 125358016593996) (lf 5973368853) (lf 5973368853)) (node (lf 1007709) (lf 134705745166440) (lf 1007709) (lf 1007709))) (node (node (lf 1946329093) (lf 918839886428602432) (lf 891803996422455334) (lf 1946329093)) (node (lf 1564735) (lf 868392) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 1103473177297993736) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162383) (lf 6493920521460625080328) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 774702701744554008) (lf 8560199068592405823526) (lf 14966595743)) (node (lf 12027736546106405347334) (lf 1035933474257109044) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1099005867797004452) (lf 137999044263958) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3277119) (lf 7674737322161552801800) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 738678309751390228) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 112155286732828) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 119859653066816) (lf 1695823) (lf 1695823)) (node (lf 139654017630414) (lf 1130517866820010022) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 81605370723245044590002182) (lf 125353654517800) (lf 792723697592205334) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 16643981340) (lf 1466419) (lf 1466419)) (node (lf 6510288969) (lf 1035947768177016922) (lf 6510288969) (lf 6510288969)) (node (lf 1810621) (lf 138001997414468) (lf 1810621) (lf 1810621))) (node (node (lf 48929945346069) (lf 1117004867103031372) (lf 936857584882286662) (lf 48929945346069)) (node (lf 1144019871287689374) (lf 9371783753541599313964) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 17114587355) (lf 134699301928968) (lf 17114587355) (lf 17114587355)) (node (lf 3195163) (lf 693629115311538184) (lf 3195163) (lf 3195163))) (node (node (lf 8265006124671624741008) (lf 1008889885857579032) (lf 1071950177185234986) (lf 8265006124671624741008)) (node (lf 44535120453641) (lf 1144026463994478644) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777063) (lf 137999447965722) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 6493920523659648335884) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 9060024331) (lf 6493992585651732906004) (lf 1630343)) (node (lf 11068262641749675245580) (lf 1116994970222805020) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 8265060189303468556360) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 134701583630378) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 105562444922932) (lf 127550328864790) (lf 5435957257)) (node (lf 12819259559) (lf 426024) (lf 12819259559) (lf 12819259559)) (node (lf 104576584825608357357961242) (lf 15033253984) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1148555359906676926) (lf 1130517869235929162) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 50029859676187) (lf 1117015861950873696) (lf 7674638258362913259556) (lf 50029859676187)) (node (lf 7121298999747529801888) (lf 119858310889516) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490593) (lf 1130496974353940492) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227943) (lf 7453223270889304653832) (lf 3227943) (lf 3227943))) (node (node (lf 12013854883) (lf 8412616101106624823320) (lf 1044939579503476798) (lf 12013854883)) (node (lf 114912455614601) (lf 1144040757645852724) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500738633) (lf 137999716450340) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490133) (lf 720660612170072076) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 828755799320117260) (lf 548875)) (node (lf 125355869642884) (lf 10201415704) (lf 1071984267011932264) (lf 125355869642884)) (node (lf 113813212455107) (lf 9371864826031473524794) (lf 113813212455107) (lf 113813212455107)) (node (lf 58830516477995) (lf 1103475378200330276) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 614411) (lf 3489890315) (lf 909828289731313684) (lf 614411)) (node (lf 8707709976289488486564) (lf 1008918473160097820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322190992) (lf 139651399532616) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140754200461544) (lf 1130531061630828592) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12013707411) (lf 981886982677020730) (lf 855768597501820954) (lf 12013707411)) (node (lf 105015911276699) (lf 119853881704488) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321693) (lf 134705744666728) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 6124949611188743929864) (lf 3178761) (lf 3178761))) (node (node (lf 1279072873654468620) (lf 83565568294936) (lf 855785095410728998) (lf 1279072873654468620)) (node (lf 4899512387) (lf 918836583665713204) (lf 4899512387) (lf 4899512387)) (node (lf 59930162520101) (lf 134702523645972) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424565) (lf 8781442887394336833544) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1071933684510818316) (lf 1335443)) (node (lf 57727649128485) (lf 94561490010140) (lf 1044946171204403274) (lf 57727649128485)) (node (lf 59928820162629) (lf 12483117114) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1130496976098770982) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401546) (lf 229387) (lf 8560226080294565445652) (lf 918828891648401546)) (node (lf 35737416605737) (lf 15033171996) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973254165) (lf 13691076684) (lf 5973254165) (lf 5973254165)) (node (lf 2056429) (lf 138001460527166) (lf 2056429) (lf 2056429))) (node (node (lf 83572884127876) (lf 12886007872) (lf 101166882226224) (lf 83572884127876)) (node (lf 69823350956063) (lf 918828887084269612) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357932669026334) (lf 1130500272620437512) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3293455) (lf 7674512142180183867400) (lf 3293455) (lf 3293455))) (node (node (lf 999903581619609754) (lf 10200875032) (lf 8781695105466144456742) (lf 999903581619609754)) (node (lf 127007486189767) (lf 918844280247222324) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616135) (lf 138000118136854) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408193) (lf 936823495189987336) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 101165808386068) (lf 11074084997)) (node (lf 837764100167843978) (lf 126450682724380) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449747535) (lf 1008911876761583680) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 1103509463195516966) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 1105960) (lf 1044926379994693654) (lf 1695889)) (node (lf 1466531) (lf 837764092583575592) (lf 1466531) (lf 1466531)) (node (lf 5973286937) (lf 14630600794) (lf 5973286937) (lf 5973286937)) (node (lf 69826975227967) (lf 138003608223812) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1261056275853246472) (lf 119856096428122) (lf 127554087092312) (lf 1261056275853246472)) (node (lf 21475369008) (lf 7527172396562072010796) (lf 21475369008) (lf 21475369008)) (node (lf 9371954918371161129118) (lf 1103512759717183496) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375389) (lf 765699906710355976) (lf 3375389) (lf 3375389))) (node (node (lf 2885984291) (lf 10200973336) (lf 999900284157935664) (lf 2885984291)) (node (lf 48933703852101) (lf 14630469684) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008828350631) (lf 1130500273828397082) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408201) (lf 7305577262904345001996) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79790579942186610048679940) (lf 83572212072472) (lf 6494001592850987663380) (lf 79790579942186610048679940)) (node (lf 97318390292645) (lf 981890277923356700) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 8265123239698251857992) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 1130531061228175402) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 123154362794036) (lf 765699907918315546) (lf 11879456909)) (node (lf 12752191654) (lf 981886979388424232) (lf 12752191654) (lf 12752191654)) (node (lf 122610245066955) (lf 9372063005305799114848) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018081) (lf 1130534361910591562) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738740763) (lf 15301959780) (lf 101166076166180) (lf 50031738740763)) (node (lf 9445602264933327044768) (lf 1008900881645305900) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1013431976714698912) (lf 1130507969470382092) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408169) (lf 6494001586253917896712) (lf 3408169) (lf 3408169))) (node (node (lf 8338730055520019054755) (lf 9371846792941266337816) (lf 12348751940) (lf 8338730055520019054755)) (node (lf 114362699792520) (lf 17046683700) (lf 114362699792520) (lf 114362699792520)) (node (lf 13282128667113555558440) (lf 138000521756720) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391835) (lf 765699906978791436) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 792710504794947596) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 94560953106460) (lf 999903577189843006) (lf 88859811084653856798556166)) (node (lf 927853687049044106) (lf 119859250413626) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176132714901618730) (lf 1130500274499485732) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1663115) (lf 102263909990428) (lf 855765298966937620) (lf 1663115)) (node (lf 8707709976289488437388) (lf 13690830876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 745555) (lf 119860458373196) (lf 745555) (lf 745555)) (node (lf 1040507) (lf 16443179076) (lf 1040507) (lf 1040507))) (node (node (lf 945853788618653843) (lf 12483354682) (lf 1044919782925336602) (lf 945853788618653843)) (node (lf 9224227824150620029082) (lf 1026943867054456872) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305051) (lf 1130484879457419272) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 7010393326728413020168) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 864774695634042904) (lf 936849888703545382) (lf 2080595991)) (node (lf 6778626117) (lf 12482723892) (lf 6778626117) (lf 6778626117)) (node (lf 13134568226422340206628) (lf 1130512368053829652) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3359035) (lf 101164197281800) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3391859) (lf 101165002047508) (lf 1089541)) (node (lf 10920940892388331913224) (lf 1008900880973791260) (lf 1044957166320730200) (lf 10920940892388331913224)) (node (lf 114912724082829) (lf 139650460008506) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 138001058676774) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647185) (lf 139646432673803) (lf 1071938082557329428) (lf 647185)) (node (lf 11215908654132681342992) (lf 125351439925276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531274456344330260) (lf 9372062994310682837068) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 2105581) (lf 1130517868430622782) (lf 2105581) (lf 2105581))) (node (node (lf 10201768068) (lf 1008916276754251848) (lf 12349341784) (lf 10201768068)) (node (lf 12953575611) (lf 11543150636) (lf 12953575611) (lf 12953575611)) (node (lf 123710025195727) (lf 1130507969201946632) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 738665108095549448) (lf 3227927) (lf 3227927))) (node (node (lf 106113677861009) (lf 8264916047727113371672) (lf 891813892698193962) (lf 106113677861009)) (node (lf 8486430125394151096454) (lf 13422362676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 138001460477974) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 1071931485487562760) (lf 3522881) (lf 3522881)))) (node (node (node (lf 738671712145571973) (lf 3506557) (lf 909815095591780372) (lf 738671712145571973)) (node (lf 26941055131661) (lf 139646432870428) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 125357211287616) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 138001058709546) (lf 1007667) (lf 1007667))) (node (node (lf 1695879) (lf 94567328989228) (lf 96762929217558) (lf 1695879)) (node (lf 29140480991253) (lf 94565113888808) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769369) (lf 139652607492186) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902529086) (lf 1130514570432561222) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715631349897) (lf 14630871130) (lf 8560036937906308562980) (lf 101715631349897)) (node (lf 106115691389105) (lf 9150485875051465343020) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348696) (lf 1130484879725854732) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490077) (lf 936836692550746120) (lf 3490077) (lf 3490077))) (node (node (lf 6644097059) (lf 7527109335172172431384) (lf 891809487940780080) (lf 6644097059)) (node (lf 48933166948361) (lf 1035951066443415604) (lf 48933166948361) (lf 48933166948361)) (node (lf 1044962122311188646) (lf 1130512368456482842) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3293515) (lf 8191020978444014092300) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79791760605869320014209030) (lf 837753097467133963) (lf 8560036929110215540756) (lf 79791760605869320014209030)) (node (lf 103915460059301) (lf 105560230330396) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553310987325458780586000) (lf 9371927884122838220872) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 1103486374122078256) (lf 2040053) (lf 2040053))) (node (node (lf 14026940553) (lf 425991) (lf 936836693758705690) (lf 14026940553)) (node (lf 16711622809) (lf 12482723880) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675210) (lf 136354743648356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 1130534362313244752) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 15436177510) (lf 999900283352629284) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 125355869110316) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214430625952) (lf 1130525561656688652) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3244331) (lf 8560036922513145774088) (lf 3244331) (lf 3244331))) (node (node (lf 55528894308389) (lf 119856968712216) (lf 108863999901766) (lf 55528894308389)) (node (lf 127557309112456) (lf 864793390150582330) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835915977) (lf 134703463268422) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244383) (lf 87970326020108) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 909828289194442764) (lf 1335429)) (node (lf 126455045701766) (lf 112155286634524) (lf 1044943972181000260) (lf 126455045701766)) (node (lf 1679437) (lf 9150593969139103825978) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 1103490771363348516) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000833945388945089052676) (lf 119855827861532) (lf 81369766592532) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 1026940568519524380) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 1008918473831350348) (lf 1728659) (lf 1728659)) (node (lf 2089211) (lf 134704134553680) (lf 2089211) (lf 2089211))) (node (node (lf 3556941843) (lf 1116994971498381370) (lf 891802896910827556) (lf 3556941843)) (node (lf 12953559227) (lf 1117018059967332392) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 134700912934920) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 666607513118081032) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 83569997479960) (lf 1071957877524906022) (lf 6375596055)) (node (lf 1630279) (lf 918839882200645684) (lf 1630279) (lf 1630279)) (node (lf 130307497681061) (lf 1130525562193559572) (lf 130307497681061) (lf 130307497681061)) (node (lf 3506491) (lf 891787497708224520) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 6493947549655459119124) (lf 4630585349)) (node (lf 58827831861283) (lf 1144008871808172060) (lf 58827831861283) (lf 58827831861283)) (node (lf 1062963875027697804) (lf 9150485886046581620800) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139654017630414) (lf 1103490771497566246) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 385031) (lf 9328558120) (lf 108862389141526) (lf 385031)) (node (lf 105564995944592) (lf 15435874332) (lf 105564995944592) (lf 105564995944592)) (node (lf 1818834) (lf 123159932829786) (lf 1818834) (lf 1818834)) (node (lf 2007261) (lf 1103509464806129726) (lf 2007261) (lf 2007261))) (node (node (lf 1252017190694215686) (lf 1035940073810214988) (lf 114359947362372) (lf 1252017190694215686)) (node (lf 12819325087) (lf 8043618180232095678508) (lf 12819325087) (lf 12819325087)) (node (lf 15101321375) (lf 1130512367248523272) (lf 15101321375) (lf 15101321375)) (node (lf 3408153) (lf 74771354271752) (lf 3408153) (lf 3408153))) (node (node (lf 864779649745617040) (lf 837753097467363352) (lf 855777393594843178) (lf 864779649745617040)) (node (lf 57729259987013) (lf 1026932871938015284) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777123) (lf 16442392598) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293509) (lf 720657313635139596) (lf 3293509) (lf 3293509)))) (node (node (node (lf 319495) (lf 3408255) (lf 1044923084413141012) (lf 319495)) (node (lf 26941055082509) (lf 1008908577555300380) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1116998268758081600) (lf 14027448519) (lf 14027448519)) (node (lf 13651140118577370775602) (lf 1103490771766001706) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1140957193) (lf 1116987274648551468) (lf 104459510726678) (lf 1140957193)) (node (lf 169328347742228) (lf 102258474123304) (lf 169328347742228) (lf 169328347742228)) (node (lf 51133398212635) (lf 9371972933313251541088) (lf 51133398212635) (lf 51133398212635)) (node (lf 140203773386943) (lf 1130525565549002822) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101165338624136) (lf 1144034161448697946) (lf 8560054952304818077732) (lf 101165338624136)) (node (lf 106115557171377) (lf 112161729380396) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025212113) (lf 1130493675819008012) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227941) (lf 6125057697579801018376) (lf 3227941) (lf 3227941))) (node (node (lf 11476967587) (lf 9371783742546483036184) (lf 909823887658270768) (lf 11476967587)) (node (lf 57729796874249) (lf 15301640244) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498665) (lf 1130525562596212762) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342673) (lf 747674506507763724) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7379382255801213173892) (lf 981868287690473483) (lf 828759098391920660) (lf 7379382255801213173892)) (node (lf 103915728511141) (lf 918844280247222300) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573325) (lf 9150593976835685220424) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800679) (lf 1130512369932877872) (lf 8523800679) (lf 8523800679))) (node (node (lf 7674638256168252833928) (lf 136348770959412) (lf 747682206444732442) (lf 7674638256168252833928)) (node (lf 34638576050203) (lf 1116998268757737512) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 136354877866086) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 138004682096728) (lf 3252619) (lf 3252619))) (node (node (lf 837756402512576650) (lf 1138794) (lf 909817290588504100) (lf 837756402512576650)) (node (lf 6644392003) (lf 9371981911925203976236) (lf 6644392003) (lf 6644392003)) (node (lf 7181492323) (lf 1130488178797658132) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 8560054936911655288840) (lf 3457325) (lf 3457325))) (node (node (lf 88255274378863047984037892) (lf 8486511163792654336024) (lf 999910180299456586) (lf 88255274378863047984037892)) (node (lf 58829040083011) (lf 8265042167208377647162) (lf 58829040083011) (lf 58829040083011)) (node (lf 136355080093896) (lf 16442982488) (lf 136355080093896) (lf 136355080093896)) (node (lf 3342687) (lf 1071944681640542220) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 747674508521160716) (lf 548869)) (node (lf 125355869642914) (lf 9371972893730832941080) (lf 127555697705048) (lf 125355869642914)) (node (lf 99740291179273090748661770) (lf 918836585679126586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930564976683) (lf 138004682506350) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 106507) (lf 1116976279532273688) (lf 8560081965106489327636) (lf 106507)) (node (lf 103915460010125) (lf 13422362652) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085524113) (lf 13422641224) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307161176) (lf 138000521166896) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3422773267) (lf 864793392365174842) (lf 8560081968405024210970) (lf 3422773267)) (node (lf 11585104749883086422042) (lf 1144026463994478632) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869853) (lf 1144050653250650218) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 5460866824533992112136) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 16644137080) (lf 828759099599880230) (lf 15944730714125)) (node (lf 15235375299) (lf 9372062976718496792620) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 1130496974890811412) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 7453277314084833198088) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3309933) (lf 909804096448970764) (lf 1204363)) (node (lf 57727649128487) (lf 327708) (lf 936857580050448454) (lf 57727649128487)) (node (lf 59928551710789) (lf 1035930175990972474) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676941) (lf 1130525563267301412) (lf 15906676941) (lf 15906676941))) (node (node (lf 774698310208405636) (lf 126453166161948) (lf 7674755343157132083220) (lf 774698310208405636)) (node (lf 7449468967) (lf 1026943867054456860) (lf 7449468967) (lf 7449468967)) (node (lf 6241804309) (lf 9150611993433217990732) (lf 6241804309) (lf 6241804309)) (node (lf 893021) (lf 138004280049768) (lf 893021) (lf 893021))) (node (node (lf 3557007381) (lf 981890277923356683) (lf 91270203244582) (lf 3557007381)) (node (lf 35738356244527) (lf 139646433312808) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451407) (lf 1130494775062216712) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 828743704423596040) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 83566373699608) (lf 999890383050309670) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 12885426228) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099008066820260004) (lf 16845635606) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3309887) (lf 891787498916200456) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 747685509006147604) (lf 4630814725)) (node (lf 102815948431523) (lf 119852807651356) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 9150566950839874437184) (lf 5436465227) (lf 5436465227)) (node (lf 139654017630414) (lf 134701315194918) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1187979) (lf 126452897726504) (lf 90165859352598) (lf 1187979)) (node (lf 3959857203) (lf 17046683676) (lf 3959857203) (lf 3959857203)) (node (lf 8120967257) (lf 126458467762266) (lf 8120967257) (lf 8120967257)) (node (lf 9445858999802391134396) (lf 138002265882692) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 48929945346057) (lf 1008926169741606923) (lf 108862389289030) (lf 48929945346057)) (node (lf 1581121) (lf 8412580083304722071596) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 137997836812296) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 8559982879317617229832) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880453030032) (lf 1026904284635496472) (lf 101166881472560) (lf 1008911880453030032)) (node (lf 57730333745223) (lf 1008926169741606964) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608413863) (lf 1130493676758532122) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 828743704692031500) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 112159246352395) (lf 828752501322055700) (lf 1122313)) (node (lf 11068532859376786292772) (lf 1144016568389681180) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714443) (lf 918844282260521032) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 138000118513706) (lf 2056419) (lf 2056419))) (node (node (lf 5436219409) (lf 112159514787892) (lf 130849266401302) (lf 5436219409)) (node (lf 104465954128038) (lf 136347495333928) (lf 104465954128038) (lf 104465954128038)) (node (lf 104576584825608357357895706) (lf 1144037459111002208) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249067257) (lf 138002265997386) (lf 17249067257) (lf 17249067257))) (node (node (lf 32437539397651) (lf 125353654567012) (lf 792723700276658212) (lf 32437539397651)) (node (lf 9445602264933595545776) (lf 9150566939844758159404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709890896033) (lf 1103478675124649996) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260711) (lf 738665111585325064) (lf 3260711) (lf 3260711))) (node (node (lf 15235080355) (lf 900803495471939608) (lf 108863999754308) (lf 15235080355)) (node (lf 128106595147913) (lf 868404) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500738601) (lf 137999850668070) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539285) (lf 6272586616372495335436) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 7453250294686092181516) (lf 286739)) (node (lf 1368103) (lf 1143997876692402200) (lf 104459510775870) (lf 1368103)) (node (lf 120410416455883) (lf 8265123232001670463546) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176133265261609034) (lf 1130496975964553252) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1155211) (lf 9328558108) (lf 936849887495585812) (lf 1155211)) (node (lf 8707655931444491223180) (lf 1026932871938015260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322158224) (lf 9372062992111659581512) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140754200461496) (lf 1103512762401538096) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14161191059) (lf 1026922976333217799) (lf 909811793030365210) (lf 14161191059)) (node (lf 105015911211163) (lf 14630469672) (lf 105015911211163) (lf 105015911211163)) (node (lf 761933) (lf 1103458883646619656) (lf 761933) (lf 761933)) (node (lf 3211529) (lf 6272523563778688778248) (lf 3211529) (lf 3211529))) (node (node (lf 10478164980977407000588) (lf 774702701744455704) (lf 101166210383910) (lf 10478164980977407000588)) (node (lf 6778560579) (lf 981886979388424244) (lf 6778560579) (lf 6778560579)) (node (lf 57731139018789) (lf 138001058529300) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 101164197117960) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597587) (lf 3309935) (lf 87970862514196) (lf 1597587)) (node (lf 57727112224777) (lf 837764092583575580) (lf 1071967769371279434) (lf 57727112224777)) (node (lf 44535388872717) (lf 1116994970223198266) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 1103478676869480486) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 918828891447050372) (lf 1138716) (lf 8781587009179482718228) (lf 918828891447050372)) (node (lf 35737416572945) (lf 1117015860944044060) (lf 35737416572945) (lf 35737416572945)) (node (lf 1531274456747098180) (lf 1144026463994724428) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 2056413) (lf 1103490773108179006) (lf 2056413) (lf 2056413))) (node (node (lf 10201768082) (lf 12885426187) (lf 891809493980594224) (lf 10201768082)) (node (lf 11732417495893935505438) (lf 1008900880973856812) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913288357932668928030) (lf 134702523547656) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326223) (lf 666607517547266056) (lf 3326223) (lf 3326223))) (node (node (lf 106113677910169) (lf 1116976278524985368) (lf 828759099868315690) (lf 106113677910169)) (node (lf 15503794375) (lf 981894675969933364) (lf 15503794375) (lf 15503794375)) (node (lf 61029942616103) (lf 134701985955862) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440961) (lf 8560226073697495678984) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 855771900063236116) (lf 10000375941)) (node (lf 102266058326154) (lf 7113965596) (lf 102266058326154) (lf 102266058326154)) (node (lf 5302214727) (lf 123158187999296) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 1130534359494672422) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 327691) (lf 93464394285078) (lf 1302667)) (node (lf 1466515) (lf 1008900880973791272) (lf 1466515) (lf 1466515)) (node (lf 8120901657) (lf 1117012562409242714) (lf 8120901657) (lf 8120901657)) (node (lf 69826975096895) (lf 134705744511044) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 88520954912905) (lf 14630469639) (lf 6494001601647080685604) (lf 88520954912905)) (node (lf 106115691421881) (lf 8265042159511796252716) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 1130534357481406472) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 792721504474628104) (lf 3391773) (lf 3391773))) (node (node (lf 6644080675) (lf 1116976278525083672) (lf 1044936280431722544) (lf 6644080675)) (node (lf 57729796874309) (lf 1117012562409111604) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 138001058578458) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162443) (lf 7453151215494289850380) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79791760533807327459983364) (lf 83571943735320) (lf 828753600833699860) (lf 79791760533807327459983364)) (node (lf 103915728511147) (lf 1008911876090232860) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092566125297862) (lf 981894677043822664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859763) (lf 1130534359763107882) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 123154631229492) (lf 101165808435226) (lf 14026940557)) (node (lf 12752142502) (lf 1008908577555300392) (lf 12752142502) (lf 12752142502)) (node (lf 122610245066907) (lf 126459138850916) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249018049) (lf 134704133767248) (lf 17249018049) (lf 17249018049))) (node (node (lf 85231410240267290920763402) (lf 126453166194790) (lf 891813892295540772) (lf 85231410240267290920763402)) (node (lf 9445602263833815416992) (lf 123156845821996) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214564941984) (lf 1130512367516958732) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457321) (lf 828753600028393480) (lf 3457321) (lf 3457321))) (node (node (lf 1351717) (lf 8412634115505134338072) (lf 127555697705028) (lf 1351717)) (node (lf 1044949476249747592) (lf 1144050653250650164) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282196222757367775272) (lf 16845832352) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3440987) (lf 792721504743063564) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 792710506137124876) (lf 1106053)) (node (lf 10847144907794660253702) (lf 3489988636) (lf 1044939574134636606) (lf 10847144907794660253702)) (node (lf 981897982156300426) (lf 9150566947541339553850) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1941613) (lf 138001058660388) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 105562444922908) (lf 891794094777991188) (lf 1155085)) (node (lf 3288719403) (lf 1117004865827602460) (lf 3288719403) (lf 3288719403)) (node (lf 679955) (lf 9150566957436944203852) (lf 679955) (lf 679955)) (node (lf 1007723) (lf 134703463465030) (lf 1007723) (lf 1007723))) (node (node (lf 1220629) (lf 12482723851) (lf 1071941381092212762) (lf 1220629)) (node (lf 9224227824150619963546) (lf 15033172008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853197) (lf 134699301388296) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 630578719186059272) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 981868287690506264) (lf 101166210547750) (lf 4228112411)) (node (lf 5167947781) (lf 1116994970222805044) (lf 5167947781) (lf 5167947781)) (node (lf 13134550210374361710628) (lf 1130514567077117972) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391803) (lf 1044936277747367944) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3252619) (lf 81369766215700) (lf 872488965)) (node (lf 1400875) (lf 1026915279751708700) (lf 1071978764487606360) (lf 1400875)) (node (lf 121510062301325) (lf 9372062984415078187066) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503584176538449985582) (lf 1130507971215212582) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 253963) (lf 139647305891868) (lf 84668301131798) (lf 253963)) (node (lf 11215908654132681310224) (lf 15301640220) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1531274456746983444) (lf 8412724223781565628506) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 2105565) (lf 134702925807678) (lf 2105565) (lf 2105565))) (node (node (lf 10256524826167014998022) (lf 13422878792) (lf 127555698163816) (lf 10256524826167014998022)) (node (lf 140200686117051) (lf 1116987273641361452) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202833862875) (lf 134699301765128) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277079) (lf 747672307484508168) (lf 3277079) (lf 3277079))) (node (node (lf 123705863905425) (lf 8412490000317058220056) (lf 999900283755282474) (lf 123705863905425)) (node (lf 1646665) (lf 1117002666804314164) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 138001997414422) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 8781695088973470040072) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3539325) (lf 936836693356052500) (lf 1105927)) (node (lf 59926672416811) (lf 864793387331960860) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731143) (lf 9371972915721065496640) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 1130507971483648042) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 11543830572) (lf 1044931877552914454) (lf 1695903)) (node (lf 169328347856932) (lf 11543085096) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426767385) (lf 9372063002007264231514) (lf 66526426767385) (lf 66526426767385)) (node (lf 14093884496544902398014) (lf 1130517868967493702) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 828750302635262088) (lf 1117012563415990362) (lf 8781397866791225835556) (lf 828750302635262088)) (node (lf 106115691389089) (lf 8043699245025388494892) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457348688) (lf 1130488178260787212) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522845) (lf 87970057748488) (lf 3522845) (lf 3522845))) (node (node (lf 3422904355) (lf 8412553050711841521688) (lf 936845484885573680) (lf 3422904355)) (node (lf 57729259970569) (lf 15033172020) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071983720075411622) (lf 1130514567479771162) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178833) (lf 8559955859918876213260) (lf 3178833) (lf 3178833)))) (node (node (node (lf 110511187370117) (lf 837753102903230488) (lf 6494019607249497178132) (lf 110511187370117)) (node (lf 95119232770189) (lf 12885426204) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396576851988690042896) (lf 8412724213885960978504) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007269) (lf 1130507971886301232) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 1105972) (lf 87971265708058) (lf 11879587985)) (node (lf 136902151184537) (lf 1144016568389681192) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029675162) (lf 139653278580836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 134705744511064) (lf 3187075) (lf 3187075))) (node (node (lf 102815008776339) (lf 1144040757645852683) (lf 1044936279626416164) (lf 102815008776339)) (node (lf 5033746499) (lf 9150611975841031946284) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 1103509461450686476) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 8781397851398063046664) (lf 3260715) (lf 3260715))) (node (node (lf 55528894341157) (lf 9150566928849641881624) (lf 1044943977549987910) (lf 55528894341157)) (node (lf 1663051) (lf 105565599039546) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 138001998151750) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277151) (lf 891800696545394700) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597573) (lf 3441003) (lf 936849886958714892) (lf 1597573)) (node (lf 26940786663461) (lf 119852807553052) (lf 114355115524164) (lf 26940786663461)) (node (lf 44535388921925) (lf 9371954898024021098554) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693645) (lf 1130512369127571492) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017446539126980612) (lf 119852807454731) (lf 1044916484390289428) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 119853881704476) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 123158993305676) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 138002669437008) (lf 2056411) (lf 2056411))) (node (node (lf 29139004497941) (lf 1144016568389681159) (lf 90170691616804) (lf 29139004497941)) (node (lf 12685107373) (lf 1144039658134208552) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034767) (lf 137999447818248) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260685) (lf 720657313366704136) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 10200776728) (lf 936839987327434790) (lf 6375858207)) (node (lf 12027628456416746422278) (lf 981890277923356724) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130307766132901) (lf 1103509461987557396) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522875) (lf 936823494653018120) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 828747003763834900) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 102258474123292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132620) (lf 8265060184905422045248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17047609574) (lf 1130512369261789222) (lf 17047609574) (lf 17047609574))) (node (node (lf 385055) (lf 102258474024967) (lf 114359947362326) (lf 385055)) (node (lf 12886352044) (lf 1144040757645852700) (lf 12886352044) (lf 12886352044)) (node (lf 1720518) (lf 9150593986731289870426) (lf 1720518) (lf 1720518)) (node (lf 2007229) (lf 1130531062570352702) (lf 2007229) (lf 2007229))) (node (node (lf 1252017190627065862) (lf 13691314252) (lf 10738139204) (lf 1252017190627065862)) (node (lf 17114325179) (lf 837764095804915756) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862863) (lf 1130514566271811592) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424537) (lf 74772696449032) (lf 3424537) (lf 3424537))) (node (node (lf 1008894837821472912) (lf 864774695634239512) (lf 909820589123387434) (lf 1008894837821472912)) (node (lf 40136939708425) (lf 112157300195380) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643271) (lf 138003608223766) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342661) (lf 6051198665889813790732) (lf 3342661) (lf 3342661)))) (node (node (node (lf 581639) (lf 3441023) (lf 1071944682177413140) (lf 581639)) (node (lf 59926672416805) (lf 1026922976333217820) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966989007) (lf 1144019866924957760) (lf 14966989007) (lf 14966989007)) (node (lf 2056437) (lf 1130512369530224682) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 1116987274916986924) (lf 5906137110) (lf 3288473613)) (node (lf 12819308723) (lf 105557411659816) (lf 12819308723) (lf 12819308723)) (node (lf 52232909840411) (lf 126458870415456) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061709118554334) (lf 1103509465343000646) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 101165808427144) (lf 15033491552) (lf 828759099465662500) (lf 101165808427144)) (node (lf 106115557171361) (lf 9150503889449974857772) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025212065) (lf 1103473177566429196) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309861) (lf 6493992579054663139336) (lf 3309861) (lf 3309861))) (node (node (lf 12013838499) (lf 105563317338136) (lf 999895880608448560) (lf 12013838499)) (node (lf 57730333745161) (lf 1117018059967332404) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755017) (lf 1103509462390210586) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375445) (lf 76971719704588) (lf 3375445) (lf 3375445)))) (node (node (node (lf 900799099506311300) (lf 1008889888475185176) (lf 7010555462912068419604) (lf 900799099506311300)) (node (lf 97318390243469) (lf 1008916274136809500) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 9371954905720602493000) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 1130514568956166192) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 139646432870407) (lf 8560036932408750424090) (lf 1204243)) (node (lf 32439015923739) (lf 13422362664) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810525) (lf 139653412798566) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 1103509466953613406) (lf 3260675) (lf 3260675))) (node (node (lf 981871590588432522) (lf 136348770959466) (lf 999889283538681892) (lf 981871590588432522)) (node (lf 13624729795) (lf 11543593004) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 87970863341588) (lf 15504023779) (lf 15504023779)) (node (lf 3506477) (lf 8781415865796572561416) (lf 3506477) (lf 3506477))) (node (node (lf 88255274414894044026257412) (lf 1008889886529028120) (lf 1044946176573243466) (lf 88255274414894044026257412)) (node (lf 58829979623499) (lf 8486403096093294919738) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355080077512) (lf 16845635672) (lf 136355080077512) (lf 136355080077512)) (node (lf 3408225) (lf 738667310608580620) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155659) (lf 3391845) (lf 747674509863337996) (lf 155659)) (node (lf 125355399856260) (lf 126454038577176) (lf 130854232637528) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 112162668904506) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801067) (lf 1103473179177041956) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 221195) (lf 1143997877296545816) (lf 8781442893991406600212) (lf 221195)) (node (lf 130303739076749) (lf 1144024264971190300) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322191048) (lf 1144024264971468872) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 206716307046488) (lf 1130525564072607792) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5570256915) (lf 981886982408585274) (lf 101165405241370) (lf 5570256915)) (node (lf 105016045559963) (lf 1008926169741606952) (lf 105016045559963) (lf 105016045559963)) (node (lf 794717) (lf 139654620758136) (lf 794717) (lf 794717)) (node (lf 3514795) (lf 5682227753418909384712) (lf 3514795) (lf 3514795))) (node (node (lf 51129237069837) (lf 17046683659) (lf 792724799788285990) (lf 51129237069837)) (node (lf 1017928978064261315) (lf 864793387331960884) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1035953273856082082) (lf 1103478675661520916) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375413) (lf 792708307113869320) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335435) (lf 3244399) (lf 999876089399148556) (lf 1335435)) (node (lf 57727112241161) (lf 136347495235612) (lf 1044943972181147718) (lf 57727112241161)) (node (lf 42336231399437) (lf 126456320278586) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 1103509463061299236) (lf 15906676909) (lf 15906676909))) (node (node (lf 918813498284261508) (lf 9329000476) (lf 909808494495481876) (lf 918813498284261508)) (node (lf 7449600047) (lf 1035951066443415580) (lf 7449600047) (lf 7449600047)) (node (lf 6241853509) (lf 126457528238156) (lf 6241853509) (lf 6241853509)) (node (lf 208915397443676) (lf 134706147819630) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 3556941829) (lf 981890281211904064) (lf 891806195445710890) (lf 3556941829)) (node (lf 35738356244511) (lf 16643981352) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364451359) (lf 1130496974085505032) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244303) (lf 666607516205088776) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 837753097467265048) (lf 1071947978161979430) (lf 14966579355)) (node (lf 13490512067) (lf 1116998268757737524) (lf 13490512067) (lf 13490512067)) (node (lf 1099008067021611172) (lf 134701180551190) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3350935) (lf 8560181037701221892104) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 765699907515662356) (lf 9463472261)) (node (lf 94569476931722) (lf 123151745187868) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465223) (lf 8412724209487914467392) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 137999850078246) (lf 1007735) (lf 1007735))) (node (node (lf 1187975) (lf 126450682626059) (lf 792724797103849494) (lf 1187975)) (node (lf 3557187603) (lf 1144050653250650140) (lf 3557187603) (lf 3557187603)) (node (lf 6510288921) (lf 9150621008329054142554) (lf 6510288921) (lf 6510288921)) (node (lf 2089087) (lf 16442392644) (lf 2089087) (lf 2089087))) (node (node (lf 48929945329673) (lf 1035947770123173978) (lf 111061412544586) (lf 48929945329673)) (node (lf 175926223028272) (lf 105564659515436) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587343) (lf 1130525561388253192) (lf 17114587343) (lf 17114587343)) (node (lf 3277083) (lf 738678308946083848) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 1035911484024455192) (lf 891813893100847152) (lf 1335331)) (node (lf 48933166964745) (lf 1035947767908483124) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526599) (lf 1130494776270176282) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 7010429357724455305228) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926016521) (lf 83571943637016) (lf 7674584206371291693076) (lf 40134926016521)) (node (lf 11068532857727317475340) (lf 900825483422728220) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972615) (lf 112163608428616) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 1130525563669954602) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 119852807651339) (lf 1044957166320730134) (lf 9731940489)) (node (lf 12752191666) (lf 139646432870440) (lf 12752191666) (lf 12752191666)) (node (lf 104576584816600607743361050) (lf 136354475212896) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249067233) (lf 1130525565817438282) (lf 17249067233) (lf 17249067233))) (node (node (lf 50029725442067) (lf 15301927012) (lf 8560081973902582349860) (lf 50029725442067)) (node (lf 9445602264933595545760) (lf 9371927868729675431980) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345375905) (lf 1130500272888872972) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309863) (lf 8560027915313891016712) (lf 3309863) (lf 3309863))) (node (node (lf 12013887651) (lf 109961363914776) (lf 111063023042628) (lf 12013887651)) (node (lf 128107132035209) (lf 139646433312820) (lf 128107132035209) (lf 128107132035209)) (node (lf 57731139051561) (lf 138000119103530) (lf 57731139051561) (lf 57731139051561)) (node (lf 3277145) (lf 828747003226963980) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 765688908372852748) (lf 548883)) (node (lf 56627600613411) (lf 136349643374616) (lf 909831584239665214) (lf 56627600613411)) (node (lf 120410282221763) (lf 8486484160886587736122) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261609002) (lf 1103478676735262756) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1269899) (lf 102263641554972) (lf 101165002588180) (lf 1269899)) (node (lf 8707709976289488486540) (lf 1035940071326973980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229187940496) (lf 8265123241897275113548) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905574121656) (lf 1130534360165761072) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 12013756563) (lf 1035930178205564986) (lf 936833390794637338) (lf 12013756563)) (node (lf 102816351084699) (lf 1117012562409111592) (lf 102816351084699) (lf 102816351084699)) (node (lf 761885) (lf 1130480481410842632) (lf 761885) (lf 761885)) (node (lf 3227913) (lf 6493884492663606050824) (lf 3227913) (lf 3227913))) (node (node (lf 1279072873654419468) (lf 83566373601304) (lf 891813892429758502) (lf 1279072873654419468)) (node (lf 5167980613) (lf 1008908577555300404) (lf 5167980613) (lf 5167980613)) (node (lf 59930162274341) (lf 1130507970007253012) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506485) (lf 891813890416492552) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597603) (lf 3482023) (lf 747678904554274836) (lf 1597603)) (node (lf 57727649128457) (lf 918828887084204060) (lf 1044949469739286608) (lf 57727649128457)) (node (lf 59928820162573) (lf 1144016568390074426) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324303) (lf 1130500274633703462) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253969) (lf 136348502523932) (lf 999880487445659668) (lf 253969)) (node (lf 91880723694654925561987088) (lf 1144037459110920220) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531274456747098132) (lf 136353133035596) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 2056381) (lf 1130512370872401982) (lf 2056381) (lf 2056381))) (node (node (lf 83572884127876) (lf 1116998270033264704) (lf 96767761383472) (lf 83572884127876)) (node (lf 11732696719620923834398) (lf 1026915279751774252) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 12913288357382577569822) (lf 138001058430984) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162391) (lf 8559955857719852957704) (lf 3162391) (lf 3162391))) (node (node (lf 123705863954585) (lf 774702702281457688) (lf 792726998811541546) (lf 123705863954585)) (node (lf 15503777987) (lf 1008916274136809524) (lf 15503777987) (lf 15503777987)) (node (lf 57731273252903) (lf 138000520839190) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473729) (lf 999873890375893000) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 87970862891028) (lf 11074117765)) (node (lf 1417261) (lf 426012) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 9150593972437638709312) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 1103478677137915946) (lf 1007715) (lf 1007715))) (node (node (lf 1695883) (lf 1138728) (lf 1044928579017981974) (lf 1695883)) (node (lf 12550824099) (lf 1026915279751708712) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 1144034160576118874) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826438225983) (lf 134706147213380) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715631349909) (lf 14630838362) (lf 828753601907441700) (lf 101715631349909)) (node (lf 106115691421873) (lf 900814490588217388) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690018385) (lf 1103463281961631756) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440925) (lf 101165808287752) (lf 3440925) (lf 3440925))) (node (node (lf 2886000675) (lf 1143997876691959832) (lf 855780690787549232) (lf 2886000675)) (node (lf 44535120437257) (lf 1144034160575987764) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071984270166999238) (lf 1130507970409906202) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3195211) (lf 7674512144379207122956) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79791760605864921497911300) (lf 83571943833624) (lf 7674593213570546450452) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 1026926274868150300) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 119860189937736) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 134702523875376) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 125353654517812) (lf 87971265544218) (lf 10805715081)) (node (lf 12953526425) (lf 1035930175722176552) (lf 12953526425) (lf 12953526425)) (node (lf 122610245001371) (lf 15301689444) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248821441) (lf 1130525566220091472) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590831888008332066826) (lf 15436144742) (lf 936849888569327652) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 9150593961442522431532) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005126304) (lf 1130514566540247052) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162411) (lf 747672309497905160) (lf 3162411) (lf 3162411))) (node (node (lf 29140078370853) (lf 112160387203096) (lf 130854232637508) (lf 29140078370853)) (node (lf 127556839325832) (lf 7379562422871689527354) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835916005) (lf 138001461280830) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490139) (lf 101165808320524) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 8560081960708442816524) (lf 1138821)) (node (lf 10847144907794593103878) (lf 102258474024988) (lf 936857579513495620) (lf 10847144907794593103878)) (node (lf 981896882577490058) (lf 9371927876426256826426) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742821) (lf 1130507971080994852) (lf 7315742821) (lf 7315742821))) (node (node (lf 42334217805837) (lf 109960223064092) (lf 909808493555908628) (lf 42334217805837)) (node (lf 3288719399) (lf 1144026463994478620) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 9371927886321861476428) (lf 1794259) (lf 1794259)) (node (lf 1007707) (lf 138001998348358) (lf 1007707) (lf 1007707))) (node (node (lf 29139004465171) (lf 12483387450) (lf 747687708834709540) (lf 29139004465171)) (node (lf 9224218816401005428890) (lf 1117015860944044072) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305037) (lf 137997836271624) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 630578720528236552) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 1008889885857382424) (lf 999900283486847014) (lf 6375596059)) (node (lf 6778560517) (lf 1144016568389681204) (lf 6778560517) (lf 6778560517)) (node (lf 13134568224772871192612) (lf 1130517865612050452) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3440955) (lf 1071957875511640072) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1044916484389912596) (lf 1409359877)) (node (lf 58827831877675) (lf 11543085084) (lf 1071984262045827160) (lf 58827831877675)) (node (lf 1062970472298815690) (lf 8265042170506912530496) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13503584176538181550126) (lf 134701315031078) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 385035) (lf 94560953106443) (lf 91270202834966) (lf 385035)) (node (lf 11215908654132547092496) (lf 1117018059967332380) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14967005383) (lf 8486511200076538052698) (lf 14967005383) (lf 14967005383)) (node (lf 2105533) (lf 138001460691006) (lf 2105533) (lf 2105533))) (node (node (lf 10256524826167014998022) (lf 13422911560) (lf 891817190561988670) (lf 10256524826167014998022)) (node (lf 17114341567) (lf 1144008871808237612) (lf 17114341567) (lf 17114341567)) (node (lf 15101321423) (lf 137997836648456) (lf 15101321423) (lf 15101321423)) (node (lf 3293463) (lf 792708304429301768) (lf 3293463) (lf 3293463))) (node (node (lf 123708011454617) (lf 94568200896536) (lf 1044936280029069354) (lf 123708011454617)) (node (lf 44535120453701) (lf 1144024264971190324) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 138002265882646) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 666609712141336588) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 3359103) (lf 87970863054868) (lf 73735)) (node (lf 24741897609229) (lf 918836583665713180) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 126456722931776) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 134701583466538) (lf 811059) (lf 811059))) (node (node (lf 927828394321723526) (lf 11543085067) (lf 12348751894) (lf 927828394321723526)) (node (lf 169328347856916) (lf 1116987273641295912) (lf 169328347856916) (lf 169328347856916)) (node (lf 12691900407449987383320) (lf 1026943867457142880) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544365527102) (lf 134703462678598) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 87971199090824) (lf 1117012563684425818) (lf 828755800930730020) (lf 87971199090824)) (node (lf 106115691323553) (lf 8265060173910305767468) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457315920) (lf 137999447851020) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178789) (lf 1044923083607834632) (lf 3178789) (lf 3178789))) (node (node (lf 6644129827) (lf 837753100688637976) (lf 96762929381424) (lf 6644129827)) (node (lf 57730333810761) (lf 1117015860944044084) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 1130517866014703642) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 8781316788803793485836) (lf 3211601) (lf 3211601)))) (node (node (node (lf 110511187435657) (lf 900803497418096664) (lf 7674611227969055965204) (lf 110511187435657)) (node (lf 130303739125925) (lf 1116998268757737500) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632502259728) (lf 1008916274808094792) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 134701986119728) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027071633) (lf 425995) (lf 1071944682580066330) (lf 14027071633)) (node (lf 136352328261784) (lf 1008911876090232872) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224371956933029609626) (lf 15435907174) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 127551604064344) (lf 3195139) (lf 3195139))) (node (node (lf 120409073901723) (lf 1106026) (lf 855774095059959844) (lf 120409073901723)) (node (lf 5570617411) (lf 9371972904725949218860) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 1044912087619141644) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 828755799051681800) (lf 3309867) (lf 3309867))) (node (node (lf 55528894275589) (lf 9371927857734559154200) (lf 1071965575314260038) (lf 55528894275589)) (node (lf 58829174317131) (lf 9150449853951027707962) (lf 58829174317131) (lf 58829174317131)) (node (lf 136355080093924) (lf 138002266587210) (lf 136355080093924) (lf 136355080093924)) (node (lf 3293535) (lf 936836692819181580) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 101164465717260) (lf 1204359)) (node (lf 22542605918217) (lf 123151745089564) (lf 1044949469739221060) (lf 22542605918217)) (node (lf 51132727140427) (lf 1026922976736215098) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315693613) (lf 1130514568150859812) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017453136196747268) (lf 119856096296988) (lf 7674737328758622568468) (lf 81000834017453136196747268)) (node (lf 4228243499) (lf 14630469660) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 9150593979034708475980) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 16443179096) (lf 2056379) (lf 2056379))) (node (node (lf 1946361877) (lf 1144016568994218042) (lf 792724804620124198) (lf 1946361877)) (node (lf 12953559213) (lf 126450951569448) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 1103472077786349576) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 6051198663690790535176) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 1116976278524887064) (lf 91265371242534) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 1008911876090232884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008067021611234) (lf 1130531059751780372) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3211583) (lf 74772696825864) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 693635712381304852) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 105557411659804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097464460) (lf 9150503900445091135552) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040902862) (lf 1130514568285077542) (lf 16040902862) (lf 16040902862))) (node (node (lf 647199) (lf 105562176487464) (lf 10738139158) (lf 647199)) (node (lf 11879678096) (lf 868380) (lf 11879678096) (lf 11879678096)) (node (lf 1818822) (lf 1026940568922259546) (lf 1818822) (lf 1818822)) (node (lf 1941725) (lf 1130534361105285182) (lf 1941725) (lf 1941725))) (node (node (lf 1253401) (lf 13690830859) (lf 130852622024772) (lf 1253401)) (node (lf 140200551866527) (lf 102266124582956) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862815) (lf 1103496267042521096) (lf 140202833862815) (lf 140202833862815)) (node (lf 3490073) (lf 1044909887320145928) (lf 3490073) (lf 3490073))) (node (node (lf 1008911880453079192) (lf 918817891967991832) (lf 999892582073565226) (lf 1008911880453079192)) (node (lf 48933703852103) (lf 13690830900) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608643239) (lf 134705744510998) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162439) (lf 6124985642184786214924) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122439) (lf 3539327) (lf 6125057704176870785044) (lf 1122439)) (node (lf 59926672416781) (lf 102261695397916) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040730831) (lf 136352327729216) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 1130514568553513002) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 102258474123275) (lf 111056580591638) (lf 5435957261)) (node (lf 12416606375) (lf 119852807651368) (lf 12416606375) (lf 12416606375)) (node (lf 50033349713947) (lf 9150621011627589025888) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153061709118554302) (lf 1103512763877933126) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1269787) (lf 15033171979) (lf 792723698934480932) (lf 1269787)) (node (lf 106115288670369) (lf 8486484153190006341676) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490641) (lf 1130494775330652172) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162407) (lf 828752500516749320) (lf 3162407) (lf 3162407))) (node (node (lf 15235063971) (lf 7527172385566955733016) (lf 1071953475720118320) (lf 15235063971)) (node (lf 99135754527527676485861384) (lf 1144039658134208564) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500754985) (lf 1130534358689366042) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391829) (lf 1044912086343401484) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900803497552822404) (lf 10201653272) (lf 7453277320681902964756) (lf 900803497552822404)) (node (lf 130304007577765) (lf 1026930672914726940) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556937) (lf 125357748158536) (lf 123709085556937) (lf 123709085556937)) (node (lf 66528440295513) (lf 1103496269726875696) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1543675923) (lf 139646432870411) (lf 765696604954247194) (lf 1543675923)) (node (lf 11585104751532957909034) (lf 1008918473160097832) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321755) (lf 9372063008604333998182) (lf 6510321755) (lf 6510321755)) (node (lf 3293443) (lf 1130534363252768862) (lf 3293443) (lf 3293443))) (node (node (lf 981886983952621706) (lf 16643981319) (lf 1044925280483475492) (lf 981886983952621706)) (node (lf 14161600707) (lf 1144008871808679980) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 137999447916564) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 828759097586614280) (lf 3178801) (lf 3178801))) (node (node (lf 125905692565667) (lf 123155503644696) (lf 114361558040656) (lf 125905692565667)) (node (lf 58829979639883) (lf 109963645616186) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084387) (lf 138003608764510) (lf 61030211084387) (lf 61030211084387)) (node (lf 3440993) (lf 8560027917512914272268) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p39061 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e1634d8b79270a2df29c4ca0714224e1e3168a0aa70b18b45c152efa54e3b6a469d2ef26764c5417088d31ca54de634e869b0896115c730925d1ccd35a607e810326463722469c2e11bda4de475492ef05c24cec34f869b03420d0c4698d68a70301ac0008134a6f7012c9394db181ca112c9bd48d39b6201849c081930206016406e825305420224469938501ae110c9c153858d3a1a6c06581b90a963a845c18b630a3e2db2469c09311a6182474c5381a60a37329bec8470f014de61708e70a6c3024c22c80d6a5df0b8497781a11bd94d6641a8732a6871ccc41a8726a5df4bbc9ac81d9009e02349aa80611d521a7c34d834301ae0d149829361049e4dbc10d93791ce2110c03086652686173c22d83ab00fa36c402c937ca687076403085c526864e046d8538381861c9c37d873302794e0602c84430cce4df49bfc45d09814df614d936326f7030c39582b30f0b1c043c253799b62064c6e65377a6ea376c0cd8da2a6eb064c0cb8dbca6e700141cf5343a68601f29b8c6091b6d4dbe04380891b914d8e07280e11a814d860ec935b809e080a9acc08d26aa018475486af0d561a7c34d86690cce0a2c9b1935906860d1417092ef01ae4c149ad92fb02264d847298db11ce237341508193010e110c333866500b24c0407280e11d3a34bc023845908b60e1c948536d9b96064c6d7536b9b92064c6d553619ce24d8470a52fb811a4bea9b0c2511ca54d76422872ea6b70b849ae804726b54d6635786ab011a4d5414580c90342378c9b082e126b24da602380a4a6cf07cc599536183424d846f5532b80b24caa97ed2fd0e154d86754808d26aa4d940d081a50352064406a86af0d560a2c12882e126ce023434e80e526c237e49888df6a6cf0a8404493670efe1bd43918db11d42016422b80c2a6cf0a84158536585c2394a9b1c01b26b91d1e4158746a6c31a743048b611b864d7e26e8dfea6bb1abc355808d26aa0a2c17092ef01494d6e70a93599ce208a469752ef8d5e1aa434f869b019203a49774aef8d3e1a6c11b8af50c5a2bba9abc69b15a62b643168ad0a6ab1a7c0f0824ca6a70f9425e5351868a4a829a7c0c3269b1c9c9a5c6fb0ec64c0a9a4c34306a60ba29a3c29700b64c3c0615319a6321d7a9a2c19302694d0e2f88206a5430abc9508210a68321143af533f80be01e299ec8470e854cee35786ab0d3e0a3c14993398122076c1265337908a1efa99ac0c30e4e4cce37d87c307394cbe0d0869f0d360d5c1a14ea9a65e3aa2987d30f0e554bc635786a90d3e1a6c97853318cd20184174532f9c0a4cb634f869b03420d541a1532b82064ca606193278e4e1bec3998136a64b013c04680e701494c8e0d292e0a643013c052531f8e6a20ac3b2531d826a01ac98dc72f26332114385531787c612e298ac69f26270244124531188661052943c093250d4c3e108930d8e021d9a985d2a709814c260a99307808e01e240dc84d1035082e3b380c30e021caa102c2050036082a982c69f0d3a05fe047817e817302f405c9303839e0842980c2af25ff030c3bf92fd908a1c8a97dc04d01494be634e8453089e4bde77092a71dd54bd633384ba80ff017c03f52f380c2076410d52f181e24bbe1b68342a5db1aac332865d00961692975c69b17054ba633b86d324821a02973c01d005e080a972c6d30e13215c384884990921a9a971c0ef00f14b8634f869d25bf023c0c152438cee490a96ec66709794b6e06a8342a5b30bbc16582e6a5874b0c3c952d783c6079433852d58ce617cc34552d3895e1f8c34287078e0e2102968c50b0aa54b3e0b48188a59b19dc3c552bba5761e4a965c8390f1321343c4468d8ce61bb4178868ca5934a2c01852c78fbe21343fe478b8d261b52382c78b06921c143d652c590ae4b0e42c8786a5830b5c946c6a7251a1e2a95fc74f0fc320f43f047e98fd221643a546df8d361b7a39fc7070e7d4af642c87e8a577216441b52b98d3e0c4c18a82cf048d4ade3a792b5907a1e2a959c1e9048d4ac63128436891f20ec41e87fe890f121c065848ea55f07740ed929ea55b4a7c955c09103b6091a954c05f01e201e2931c37d24c54a9e049846106fa1062952c1290056081a951c2b125431d7c422877e862f1a7c18e8316a53f1a7c18b529d8d361ba494dc31f0d894a6606580d503794a5e3e2929590561cd2949c3b30b7a19c2948c0cf01a600c2947c6a710124a3641e884ea51707740ef8670a513024c6a3928788c61062942cb8125070c74618528188d6035a93fc517087949f633584baa4f703bc02f815300f149e60a78132a4ef145c22041c5818e03440e041bf838a03240df527596920c745fb527380be0f9c03e52718ce61a32937c56124db1174246526b8d361a7c617526980be03c403e526781ea49961af82c0a4c7024c2308410a4c31aa435685728acf159c2b286c48abf157c2ad86c4a4bf068c0dd81bd0dde1574362525988b6496292ec1a30ac211742a5525b80be116c1f183b2a4b30f8c24652578d4e0d1c425884d0f554956281869707fa1864929c4e10d4e1fa4928c8591091493e34185931072201e4268806a49b1a9c3bd882f10a1492e33386610c52492628b86c4a48f13fc271524588fa121406b52438d061b4c920c837247f216442b523d822205f291dc5e9099e1a1a91cc61b1645) (ReplayFast.packedGroup 6 0x1db6417876ca80b199c25c52fd81864bf40364dfd9bfa36940a28d1ca8071ab434d86a91d4a15ba969c493099a140496947078e0e1f8aa00c48f0aa54ffe33b8682a6134c2471747eb909a1faa9fec3e109114fee0a281431a2520ee41e883aa7f31cac06147df909a1f7a9fbc2c505ad4fd634f8c2aa7e719a417653ef86a6373231dd3990b5218ea9f1c2c505a94f8675884511d7d4f7e047869f04914f760e3824aa7af067c98253d5811e1a7434f9384a79f023c34e869f006e363c9c2c10903014bc634d8ea588be190242bc85910ae4b32021c04315a938566e486091ba9010e15493cf11a63aa402193311c66087411182251c2a34bc7529385019203bc97853858096199403e83e527094f3e021866926d20ba29e4c16b0a4e376a9b4c69b0c7a199c2e684c126af1a6c975c46b0c8135a622f80d696cf0a5414b8e2a942701647338d69033604f2021c043265a0b846f248b781ce4da2318c69b0c81010e19180430c564cb431892eb26ae05441798ad301924da450988b701ba355a569c69b0d3e4f2245bc62b06461a74348869f116e08745b38b6516824f3c59a48b7a62a22dc5698ac9024a36125b3c69d0d221a6c34f821d044a490c5a18b67166e4f3e0b4928894271a4434d8a13147628e41129242a6af4bac021932d05524f7402f869b00f24c8e0658640a5d718c4021932d262a4f3c975801926464dbc9ab53c985de0d0a975d31525d64c8c9b78043265a4f3c31893579bce2b4c1118d1ca68f1a6c31e4ad38d36073c5699346a5d7010c34d92eb01aa1902975c02b00864cb49e78631052e016c34d869f06860d1410193e1116e4c04569c4430c8118c6996869d0d3e06440bf93ac808718c40c8804300be4f24970801926ae1a745698ea9041a4c543328de70c124bac3168df7254e17545bc53c983224eb49e3c15327bd4d5e0a992e295a718c434e869f16c22b4c59e821d02d61a7c59e83230d222cc4944c2c527ad010e31880b503220a5c02d93150d3a1a6c34f935716c22b4c59e8b7f044605ac2938d271a32073c970823f005a03f408487732512344c41a8d3d0df234dc1b9804300254d5e31881911d520a5c106805b262a1a74332932d1bce18249d692e10056006410193e126ad4eb69e38da4a6af4d5c2d48e038baa4a9c9d6463185523aa414b805b262a1bec09f92eb2792088c7018153029e345c6938d130112073c07f81350e6a20ac3ba8631047e4f549f15325826a040c07f8d7a8c63016c3948765018618c410b4e03a79208741128e0304460aa437d813f00b64c5434e869f1b4a379c68e93dd1bc602240a88d7f01fe04d43979325040621146ab802700561c5c01e8181013206146e14e0381b24f3c0728e031bf24dec6f153c985521bec9758ea9052e083402d869d0cca4d5c56988b70baa18bc95392ff27c64f240a993c18c1237da3b7c8450edd383670693c11ac54e162ea9384a69f1a7472f92a71cb936c602d829b269d1bee984805b1d520a6c469869d0cca36c499693cf1a3a088c37d8df7254e17546fa84550b66231c58f93f11bce2bbc97f46fb80b60a6c045845101861c9c37d876327de379c9f8c0910d3e09340e39346a7df016c14d9302a7db073c2d98216a7d720d43b153e982064e0a9f3cdab1b0a349c9f2c14102694f8e07093c90c1234f29f0c21d04463482706c25b04a638326d8cdb103424f7e1aa80ef037536c602f805b05361a7c34d93dd00f2032407380f306864cec6ab8df9068a4c540428db104a6379a9eec019008e012c02493232676355c6f18d7f1b86061412d821d14254f4e41a870ea77f1a7469e92a71a754e4e02d8223277d4c264699393261236a49e9819103264c146e353938d3e020c04380891b8e38ac0d29392a61303640708de51a4a017c98453d391a636a49e98ea927b20a6c9c153db80b204da9ecc69d08a2115471f92a71c794e0e02c9382a613038406e8d252612357a9e9c0fd02064f4a9ebc2d525860c023c9c8590f254f5607080dd26c64c4468753d3a646371a9e8c69d01264a9c20a8d6d08663b529e7c0e11a394f3616a93cba5961a0a9e4d31501b2039407080dd1bce39846938d6303420d5402f8153008e01ec04680a908fe070a9e3c1931b854f163b8937d05614f0e2d68cf6a78309446ad53bf806e01aa9dec669265a0ba29ddce3f0b663b4a38cc8470e314bfe97f82b0a4a31a746e38dd50b664a9c6e947098cb61a9c92888308dab1c2436a53b98e124b329dbc0ed26414ed606187270df61d8c10a53b3908e1dc29d8c05b27314ebe0b58c26a75b38fc69e939901c24a8a9d5c723108a1c5a9b4c08d26d11bd601a870100de084c38580110dea1efc1cf531188b24c429d4c45108aa3b4a9b9c7c90e07030c381872c8e031d7c3b386f50e021c2c3e39372a74f1c9c06153a5a6c60a6c34f869d26de372472e8d2708aa3314613816b2747030c39187270dea1bec38587c326e74dcc03753a181860e7c393939f906a1f0a9cec05b00ba38f29cdc08905361a7c34e939b089633dc6628c27046e0ac43bf86f50e461d7c061939902d6371a9cdce431daa4e6422a87670e021f1c1d15399839e084a988c08d0d3a4c429cbc66905d14e561ba83a4a7274b849c8c02b04994e3e02d869f04224c0c0e3824d1ca14e3634e845108aa4e2e73e92a71cf5)) (q (ReplayFast.packedGroup 6 0x1e8c0eb80c905760d14196543d847a50f41964d9b9b7a366c6b98103030a05b2a40d46b285604d4a3fd2e328ef38546ef44098c121022a28c29f28a1517e28d944f87365012a25c727106a1f0c1b7802f00ae0ef4a25839ea7d3513422a84531dfe068c702425585c23a820ebc25503ae39d40d08dea83af095406a869b03ae4e343208e8e83af51aca1582551ca20a7c09a8dcb05f64dbc0c880d500ae1a74348869b0d3e030c39288470e861dc43e793e91cf64a9c73e8401281e3a3c3048c2f1822090c12084050d96136c26f81d583ae0754a20c6210e11503e34d944488030a7c17d800f002205cc2008242a7d3095497c8deaa7471b3c19852f98736199c5fcc1a30981095606a869b0c8209525f9c22f07920cbe02b93a284ab04d4a35942b26de234ca3d947704aa51aca1588d328f604d49b7819100ae1abc34d86a90d3e4be49bc80c3065e1c9c6e18de706d220d417d8bf917e61f0c3049440a6f311449f4432f834651ac469942b28f6095497c813526de064402b80c30e5220ac3d1832f0d9e517ca298e66865f04d4a35942b26de234ca3d819100ae030c394882b0f46095419752f9826a51aca15936f0322015c702943703463bfc97c80c30e5220ac3d1832c84ab51aca1588d328f604d49b7819101aa033402b869d28fe09546ef8e05286e068c6e08eff02064be406187250e4e211c41a87430f8605cc26e8eeb254e1064770836f073a35fe1de8ed084ab015c09a946b11a650aca3d947f26de064406a80cd0d3a09546bf860927d2030c39388350f8651049bc8dd5254e10646e9836f281e0e72a20d3e901aa033402b869d0d9e18b4a2081a31bee4a9c20c8df506de0e7c1de8df0a883035406680570d3a3b9c95384191db60dbca2753e98d3a510422b9484a6f30bec09a946b28564dbc0c8805701861ca441587a3066135fe9b781910d3a199c6f38dc926f2068c0618e670e5220ac3fa94711afd09569b781911af609546f3937924d74fa46d5425583221a7417d926b0d961b3c12a94810ee2211c39280c32882521622a81a325dd520e9538ee6a9031a7c12082ab15e1095634e869f18221a4422884db09be030c39288470ee2090c12081d703aa0954384547fa8564dbca3bd4671b9e3ae46d98103032251dc9c153a9a7523b842268eeaa8fb1c8c061547ba8ba0a6472a5479a6de37240e7820aa8ef1a7422784531d624a9c7575475a8ea0a941538e34a8eb39341518ebea5df4bbc773544fa89e3b2aa39c24f056151963859464a8e31b3c26e852ea8df1b3c17d8330a8db1824608546ba8d64bd2105c20b042551ae33481a905d9510634e845108aa5102a34c6091ca9519e0d181a91bdd51961d983b500dd20ce42688330cb5518e334946186460bb2a09c09928261d9aa2fcddb0346370aa2dc057043e00e4035545385f60cb2a26c0d50c6150fe9e98782a7af0f4c75b53959cda509c7144135a7ae069c06a869b2856516c9ca945302694e5634e86670112022c6bfd30b1cbd04d6a15819f1bce067c6bf943f289a06940c880d501a2033402b869d0d3e0604015802d01fa106409a873510561ca43e280c3053e0a8410d8eb11d7e16a42e693951d5d50fe06d943ea8bb0a7c14a8e74a87f057c971819f01aa1a6c0718df91aae4c44a1f8df6a8b7067c0d38dfea8b3035434d844d08a23b6c77f94458b9a19129ebd44527ad515e02b803b07aa01b2a2ac39d1c730ef471c545388ae190497c5451854e39b2a1fc609287d513e1de839ea89b067c6d2544b8b52086aa24c19101921b3c1979447868a0b02a22c1a50cd20834176531d80ae4e043fc876704220034001931ca703015c38987372701510e22b92f8a88337dc9538df4a87f1904702543d868a50ee12782baa8734d643a253398ff21dda709c69f1c264ce47285437a86e377aa13c1db284d50de17d8e6ca863065404394308f7320d43dc543583b60a3a3e4c7a70f9150ce046869f04de0922a18c32d02da1e943fc8748a85f4eac0614275809e09d40ed8202a7af4f5c6f2542d9ca20bec73a542b81224d52a14d4150695509e34f809104d6092aa12c35305d9508e17d816ca8374f4c38d5411820604d2a01c2fb04794f56044823ca70b0aac1a5532586520d1a971cd7b27ae35ec03292e327aa055a971cd7b25c635fe047869d0d3e36940a093851afd4b8e6bd92e3034e069434e89f10d3628346f78dff0a3e1b3c4fe94031c094b8e9828d7aa4f3216c3cac84d0f29376606482c09af7370c6ec93251af649e468c805f00924b8a93cd4111b964c946bd8b23045237346e2805124f137669928d7b1bb2053c6e64dd9a64a35eca08813f1b96368c9d6805902761cbc422870b284634646ec941b00763742a11c1511b995046a0893ef2843504433482e706be370aa08d4110581507e3bb94138ff21c7aa08c0f51b854c965918115282604fc6e682ef1b86054c6d18d191bb2016401b94111b9e0664992872f108a1c2ca0d8dcb283b03d4160541b81c201b41e98dd0a8230b849979410a6430234075827d264150669978dcaa82f06dc2b9541590761eb2381c7030fb5504e4cd89c91b46050c6ec54119b8e088c6e54a4d9336272408f8a4c93370484092899aa81f0ef46e8540d8a96119c25e46ff8eee004c3fc86fea8171a0ca04c6a71072213442554078f1a) (q (ReplayFast.packedGroup 6 0x52b60618723108a1f5439388350f86024c34e83c308ea106c1ce836f082d52aea42930ea6134c2471954a99d5e0d0c1a98e96a92302c434d869f289b38d4a268342a8b3024c34e9458a8df03ac220545988b203e49f4d3e9083151361a98e329d7f3aa475f4a138e66284c6d5491f8d3a247c95394048dff024c058869f01b2038406d80e30dfe093401080d708b23a04a198d70a61f00d404e491fa92251c426e8eeb2886065c04380b100ae4c3c72f82a12956247c758892101861c9c394883510561d8c3d194a928dd248607094591bed247e72f869b0d3e0bec3678921123e513406b54aba922528622d9404a8cb032c160530fa8e213747759443032e021ca50930f28c9528607080db1cfa50cc6b7549189ba3b8c07194711dd6510c0cb808700ae5244a328e5f0542030c3938729106a20ac3b187a328de528475894a991a6528e9978df6a8df0a84058869b0d3e38fca378eb1294a0d0aa37c2a1032e51baa32c0570d3e02449aa824d1c7e008401781c703b60a9470f80c3043e00e4391820b108a16a4a3293baa923137477180e328e23baca218197010e02c402b869b0d3e11b41cd930f1cbe0a840618727106a1d8ca5194910686529471f94a785c23a62a52c0572606088c74c83531cf9528e26e94a19dd60bec367869b0d3e30ca987c0cf28e213747759443032e021c02b869f26aa093471f81c703b60a9470f80c3043e4c3aa4fd3d30ee55276070844d17e55266222805706ea5262a4dc05729330f0c1cf5497a60652343804ea186a63a82a49ce87265e37faa46c5a90c79075e02b869f26aa093472481db0546075c7124d6781c2036c6b34135826a030aa40c7d508e951c634d864128d7199c23484c0a8b34cbc73e53798d3e0244126802126f1513607b8df6a6f31abc355869f0122092412680d703b64de2a20c05707860e8a9f4c02301ad4e8e2328630a6f303b414953718d3e0244126802f0d3a119420c535b81d2035a6f8c0570d3e397c771809126aa038c12683c31c7e076c1518e1f03af030c10f8039026b1c9c9e9806e81631a6c06a813503ae036c07180b11aaa375c9888641290102c605881a325e9378e6b993111ddd36966bc93111de51bfe7338d631cc213749888e5e816351ac97c81d701b6355c0718df9262237dc05883731be102c60eb80db1aae038c6fc93111bee51aca158de7289a381430480e11bd602c409a936f1bde0bec6d281030dfe378c0ec827d26b51bfe02b803903961bfc12141d7a8d604d406a869d03ae4dc46e992a7281e52029b8c1d7026a51aca15936f0322035402b9371274606840d1942328b2030c3928729108e20ac3a187710f9e1fd4a47940f26f205bc9f4948ca6f31a74a4792a70d221a6ca38948b26f2040c0b982fb05fa3ae475886090812101c667801106f20dec28886c9288208faa45cdc129163afaa38ce55269e399ca388e6ca91f36d472e8eaf2917040ca41c2fb02e54fa60b7817102060bec6d953a3a89a4fa40d4937103ae1a7434d869f29164e8c6fa92a727c20bec60b8c110c5e38129d1d48b289a0354a3581d727d206a4a119371026a50ac9b7819100ae1a740618725108e1d0c3b887cf1c0a37d495393790206525c0b953799b6636dc20084088e5b1cb4061537183ae04d4a35942b26de064406a80570d3a4dc40d081a32922508ca47945905f6030c3928729108e20ac3a187710f9e1e8ca269379254e520ca4993a3020605b29d1c2fb0d964e8c77346cb8a0a0bec348869b0d3e182426f840103ab30bc1208243080a1b2c0ea54939b7a13746db54839dfe137497b5379a856523c17d8ee127463b6a9b8c1d728d60354a4981a928464dc4a41940f26f1519ea158e5d281e5252a11d423053e0a84757940f1d7d508ea158e551cba503ca285371a8ce524c0d481d7026a51aca15936f0322035402b869d01861c9442387430ee2508c953940f291652640b6800d0206090c9b88dc0a933524ca4581a9292f0bec6f754239b6a397475781032845519ea33944d26f34de47025495a69e11447365467a92606a4a35942b292a519ca25d4512895519ea49949502d2075c09a946b28564dbc0c880c9019a015c34e80c30e4a211c3a187710f9e522c6fa92a71c0a519c6fb84010c121014120841b012e093c0558d56a92b075ca3580d5281e37d2a49cdff0d3a1374a4192a71bed520e0eb8df4a8b3035434e863128863b6ca2c9482a5ef1a7497b54918d3a3abc75c92a709ba3ac2a47d34f09ba399aa46c1031b55512e72a82a11d7d511e1ce83bd1cb14fa6a35813525f206aa5fcc41928963aaa0ebc39b0cce2fe40eb946b25f30b846f641d783ae37ba297c6cf0a5d075ea35944d026a50ac9b793e90322015ca2880c3288e4be40eb5447a7d25134a35813501aa0344066869d29021064a258dd083af51aca158de7288e04d4a35942b26de4fa40c88057289a51440618725108e1dc43a181d701920bec0b6800d047a093c15f548588361052a23d447026a51aca15936f27d2064402b944d28a2030c39288470ee21d0ca4582fb02e6003411e824f2909522ea359489a856379aa23d46b285604d49b7944d28a24fa40c88057018605a40eb872910561e8ca35942b28a2064406494470659521e06482bea90b04d4a35942b26de4fa40c88057289a514406187291056) (ReplayFast.packedGroup 6 0x110c72f8e3f02cf0a940b34377806a0dd4211809b0e3620d43e18e38826f075c058813701b2036c0718de5011a0ddc5788dff28c52bc622e84671da90dde0eb813701b6038c6f2808d01c24f2477282fb01b202c403286650d3e0e6c5788dff0c622c946d285d52622390c2d9837707d62ff26ffc06101ad2bc60eb846315e1379634e869b1ae249746ab4b2587361a74332869b0d3e18c42ea8dff24ba37dc7028de50c122c926ffcee31de618246ff53c98d3a1a6c6f5925d1d013b9634e869b1d9249746f394331aad3b266b894331cc1391e73694331af12bc609b80e301b6038405981d700ae11747238ee31d0235c41ba94331cc20bec30481d5108e1f041ce869f00ce2bc20eac7430ee21f3c0ea4dff8736199434f93c91c8504de09b8dff1d92075c23186310d3a4a9c1fa869b25ee112c7724ec99bfe075c09b8455088e3b2423186309d931a740eb869b1de63b0e92e8e049bff1a740eb869b016204dc231854b0a9a024c20c836f082a106c9538dff053e0654043805701861c8c3938845106a1c5c3ea87c31d923b0c01d80231cf63b2c9e8825301393b2e1e784728047024c34e841900461054355945901ae03ac93b4ec980ae0e741bbc3c7077a3b2209bc1d70d3a1a6c09b844306ee51547699463281e3bac2258ecaa8ab37fc09b82fb0d3e0ffc61554478d3a1a6c772ced524ba37d21bbc69d0d3611342238eca826f37fc14f8195010e015c06187250e4e211c41a87430ee21f3c399837703aa36dc0818137028a3b921bbc3771bfe0a7c043819500ae030c39388350e66075c7428631272b015c6e08103026e051477d4e8588ce11ac77043779bfe0a7c043819500ae030c39388350f861c9442387cf0ee21d0c17d81d70a361a4474281d5272a0ddc1ce5395878e3b921bbc7710e86021c007801106ee05b412185050c06494a26fc0cb057d075617d829f032a021c348869b0d3e137c26d84010c1207529bad3bb184d3a160eb869b1d0a4bac7754e859bfe0a7c043819500ae030c39388350f861c9442387710e86075c2008e3900ae1a6c723839d074a0f1c2d486451df5391e22e846b1de538e602b8e469bff06540eb80870d3a1a7c6ff809308c610640178e39049a1a7434d83f5269e111c730925d1bcd38e634e846301261064017869f049a1a74231809308320dbc1fa8057269e3a143e188350e4e030c9d194509bff075c34e869b1bfe38e422584511d973b8c92e8df69c7337fc1538195010e015c0618727106a1ccc71c942b1ccb36ac0818137028a3992750d42b06ea3a1602b94469c8f0f0c1ce4e399bfe0a9c0ca8ea102ce0654153808700ae030c39388350e6638e46d4c0571b52040c09b81451c8d38e604882a700ae030c39388350e661c8c422877f0d3e36bc1118e3928e6092a71cc727106a1d8c02b94b09b5f015c7428daf028a04ea1fcc08700ae030c39388350f860dd41fc94549adb024439188450e16015c34f824d03b6382401c82291c7201ba1fcc37500ae030c39388350f8652da0b3c091010e015c06181d701621a7ca139433049209341278021038e059c6ad83f91da5356e356869d0d361aa4233854b01ae03e407a857287f31c9442386f70e46211438b808700ae38746b6803907f1059e043805701861c9442386f70e46211438b8d5b00723b2c71f8d5f06ea059a765c0570b66087c1054d5b8e4a211c37b8723108a1c5c04380571c3e356c1ba803502cf059c04c4ea1854e021c0ca926a9bff075c9ab83230cd239b46f8c09126aa0bb26bfc3751afe015c1ce4de38e4e20d43b18e6d01224d54726832328ea015c9ca821f0392084248fc299054638ba365c0570d3e38f472e8e7b0122093411181c7042509569788df083af1a74a38891f0d964a9c76d81d71bc635cc75c93751dfe09541508455010e015c0e78ea10b6637fc1054d739bc6021c0ca82fb1ae5378e06d80e31bc535ce77f82a11ae61a749538edb08aa3b2ca49c69b0d3e30cc3168c2a9d97015c0618727106a1f0c1cf83711d951bfe20b841b08e9075ea38891f1dfe1a7436592a71db6115404980871cce4d5472482a50b661bfc7128eb9032a075a37fc6ff0d95075e04993551c9235cc34e92a71db6075c1978dff84463a1a6b9c69d254e3b6c1de8eca83af1a749538edb012602c40eb945907863bba365d471123e3bfc77386cb01c2036c6ff8e871ae64cbc75c94331cce182417d93f4a7931754592c5b318491b2ea38891f1dfe3b9c22886cb1d7238947338609164a095612a8e48964b51c448f8eff1c4a399c043815f0d361a7c7508e8704462c946d893c915e13a86058869b0d3e3a841a14e258162015c34d869f01224d5498a8e49049a0d0c12782a5038e076c1a28e25043e08443af88450efe0abca4946cba8e2247c77f8451010e015c0ca82a701861c9442387430ee21f3ca57942b1cce182417d86cb048600340b654afa8e2247c77f8451010e065402b82a701861c9442387711c9252bc733860905f6073c12154af923e3924a388eff08a2021c0ca8057054e030ca578e87044652d2a5bc5b3074952d604882a72967030c39388350ec61a7c97f824f049652c60e38210a95f024439288470dee1c8c4228717123e021c02b869f286609241268d73049e071c01a83f9a61e02641fc816782ce004aa55c2532955)))) (q (q (ReplayFast.packedGroup 6 0x4dc0af80b10d3a1a6c34f8de301ea035c485895b0d9e50da6f1d349285604dc34e869b0d3e38143678c1705f6379a364c63102e34d240b8932f25f114be2348e96883f0dd4204437b8cce0e6c23584c082e350f40b881952946119c7574171a87a4d24a158171289604dc04380570d3a1a4434d869f01861c9442387cf0a5e39547578ebf254e119c7588eb906f318246f28c11199e101c1bc837b05fa1b2420f84210e1114be9a4942b02e2512c043805701861ca441587f5287a04dc34e869f1bc614bca2f82fb1825517e73384671cb950f6a1e9455832a064c6d9543da69250ac0b8944b026e021c02b80c328be1c9442387cf287a3ae475f84631d620dd46f2543da69250ac0b8944b010e015c061872910561e8c39288470ee21d0ca2f80cb026e515417d8173001a50f2a2ad42b1cce118c750c727106a1f0ca158ea11cbd05c69a4942b026e021c02b869d0d221a6c34f846b08ca11a4a51949b1d5e397476d8ed305f60a7c6088c170186181430586cd0e4a211c3a187710f9e05c40b9840128aa100aa51c195032e3ae2a4dc08700ae528c061949b294e0a7c74854a7a69250aca4d8e52a947526c23283c303ae3a42a4dc46501964d24a15808700ae526c06192651bde0a7c6f3549b8d36059ea468727106a1f0c39288470e865264a4d81671d614d2605886690d361a7c9a493f2a923000c0354e259c4a399a6f6c0b10d361a7c1a18353265e37b2a38c29d260551a634e809128d2252aa31ceef1cce03e49dd54558a22041c0828708a89b1f049dec8470f9d4eee04880d6a74b024c20a4ad380ae0f0c56953978d3a112422292eea4c31a7434d8edb1dc21b3c6694eb780ae030c39188450e1601bc001820a9bfb107c3844de58812100c72a8423286635aa6f1c725108e1dc43a18195010e4bdc6f184010e4a211c3e78443026e021c97b8403083a3b426d8ce2b2866357a569c39b073a0e8c1b783751d3a4eec7754875a91a526212acd6b286639520ebc0570e4a1c9c42388350e861f0c1ce8167832a04dc043800f06ea05cc17d8254826f02c434d869f03ae04dc0b380d901c2036c071939b279237949978343011a37e41a9845d1c71059e0eb8ad302ce4e949ab88d282cf2b4c75b869d03ae1a6c05881670a9604dc032869f266236c4170926101f237f40ae8dff10ea05a44354db182ce4dd4569863101621a740eb869b0a96008c09b93e127792b4e75b93750d3a075c34d815f28aa5134a318db124ba4eb49cb862b01622b4c37d93c89b63021c34e8e431d023b546dc8223254e064c77184511b624fc47305463a89a1a6c05886690d3e4d22a26d4550c564dd409b869d1d5e513495393e0a8ab059c09b93d18c623afa9d2c1d7026e4e6c75bc167026e4e943188ebf08964f444698e7505363ada9e8c16703ae1a7434d80b10a9611bc35686a927a204dc0b39375274a18c475f844b277b508c75b53a588de1a740eb869b0162059c2a581370d5a1aa49d28ebf089651349de85729807199434d8e3d180639eaa26d4751d6d4f4699785729d6f04dc04380571b663adc0818193028a4ca29d2c1670c614e6e34e869b1d6649746f7537587364b729b2c15f27594cce0758dfe89b716a426d53318d3a1a6c92e932f1d653a7634e8e998126106271cd33101ad136e1d187bf108a1f5423b4167826e075c332869b08ce11ac75f81671d5e136c73d88d31c7a300e2ea82230b632c84591862d1651136e058869b0d3e04dc0eb84672952059e09b81d708d63afc233845d0cca059c75984db1d02234c72185d50b66088c59044db81621a6c34f813703ae11740b38eb306860d4c74e4167826e075c2358ebf08c6110c28d808700ae1a4434d869f0786059c1508c031c72234c75884db0c1230ac681816b01861c8c3938845106a1f543e18475293210842d886d49c73075c235845d180604dc75f816705420f0c23184670886021c0af80570cca1a7c2ea8e390c123094061816b185538e602b8e7d1c7e4eec111939a984b1c9c41a87c30786015c6124c03826e075c2318c031c72529c7584e399c72300c09b81d708d63afc0b382a10786110c06580d3010e015c1ba86091d32086c0e3824326661dca74cc5a929321f0415f8847049e1dc41204e3983ae118c09b8e3929463ac271cc443010e04dc0eb846b1d7e059c150805702d636960618727106a1f0c1e18c2586ea0e72601c13703ae059c23180b10d361a7c6018c251d620d0c1a98e98984b075c23584670cca175409b8ebf01621a6c34f8609184a16cca264c03826e075c2358ebf02ce0a84221808700ae05ac0618727106a1d8c9f6949082cf075c235813702ce300ca1588d31ca9300e0eb846b08ba059c1e181371d7e118c2338443019e057c332869f0baa0ddc124824f07f205aca49869f184d0fe65fe808700ae0fe473e8e3f04464bfa5fec29b054a38ba1bbc05700ca394471582230b664e920b3c13702ce50ac9b28e5482cf04dc0eb846b1d7e118c233845d0cca17540b38b2506ee2ff4a198e55265e379a5fec1371ad64cbc6ab43778d5a1aac04a8423087a0dda592c69f26e90dde34d869f180a302c3168c0282cf04dc221808701621a6c34f816b02d22c941bb8167286639541a183531ca5059e09b81d708d63afc23184431ac6059c6af4b25826e075c2358ebf08c6) (ReplayFast.packedGroup 6 0x3afc71a852f0dfe088c04885a925fe082c12793dc8d970414a3a808700ae030c39388350e661c8c422877f020e04dc34e869b0d3e334c6098329056a088c6d4460b80060dda297c69d1d7e3abc72a92a715e10dde043805701861c9c41a876304460842083c171020a021c02b8e751d1e065415380c30e4e20d43998dae820b059c08281070c620b84297410782e20ddc318808700ae11ac2348e3d1db6088c14b819727e2030c9a68e5c820b059c0b88137010e015c34e86910d361a7c3df86cb285618c4a3d846b08ca11a4a518ed31db63abc72e80c305f61c946088c17108e181430586cd0e861dc43e7840102e6100c08381051bf91b2e34d81670f7e19040b8808700ae1a6c2358469294638f475782a30446030c39388350ec6523471e805727321b2a3dfc17106ef39ec234863082cf05c409b866507360ddc0b388d31d52136e2ea86fe82cf0ddc0b383c3026e02c402b869d0d361efc0ca94a31d7e152c37f854d09b51efe1bb87bf2856512c09b81670786021c02b869d01861c8c3928845108e1f543e78ad31d7e395420f895308ea52147584ad386ee1efca15944b010e015c0618723108a1f5409b8167078602c4569891f85f6247a569c69d0d3639b466984770d9e15342a58e668f7f0ddc0b3839b026e021c02b866528ea175456987bf01852b4e39388350f862b4a1bdc39b0cca175434e869b1cea38bc7478e870d9e16cc66443778c62059e0b881370d3a059ca15837b11a60ddc0ca94a31d7e39542318af19d62256e3048cca86ef04dc0b8816728560dec469944b0786021c02b869d0d36030c39388350f860ddc48f82fb1d7e334c665862d0745247e09b88758d3a1a7c60943778d3a1a6c72a8e6d19a6332c367862d1cce52642318e5e82cf0e6c09b866502ce17541bb87bf832a3afc37fc69d0d36334c665862d19890dde0b8816707f2021c02b80c306ee1c9c41a87630dfe3aa49f693088dff05c40b383f906ee08d4043805701860e6c33285d5078604dc3df88750dfe392471a8e4d08c60bec6128b2490eb0e6c33285d50d3a1a7c717942d1d1e16cc60747bf846a05c41fc81370d921bfc71a8ea11c991bfe043805701861c9442387430e462114385813702be088c75b806f0b66000475f943702e51b2673a8ea11d1d0fe6a3a8bfd1d510dde0b880cf0d3e057c23783c302ce0ddc124824d049e00bc043805701861c8c3938845106a1f543e186c907f235fc77546c987861a7437f4377873619942ea83771cd9059e1e181710162015c34d869f08d6059c05e819729463924743834304460d141bc94971ccd0de6067869f049a09240e3824f2541059e0b88379046a059c5b3829d1c5d059e1bc80b10d361a7c0b3834308ca021c02b80c30e4e20d43b186c9294a38fa364c08700ae36921bcc69f0d36059c23280cf078605c4043805706f209340ed86c9123e0a5c71f8e09007208a4037870b108a1efc43a491f82e2015c7178e7d1c260dd401c821f00de1c2c42287bf07391b26067869f078602c434d8343068a0de4124824f08ca015c0618727106a1f0c3b186c9268e4c042d48223293238fa364c0cf1c5e384c10f938e86f31a6c7288e2b052e088ca468eb683af0bec575416788ca033c1e18171010e015c34f816706f209340ed81d71c6a39d470b8297044600e409a41d7878605c40438057123e075a0b3c46502e2021c02b869b28ba059c061437988ca05c404380571ca2395414c81d783ae030a0b8c13701621a7434d934900c250ac0b8844306f22bc4a33863128861b2475f8451004603e406b895b0c5e252a364d443026e02c434e869f0d920beca23890b1ab52bc61bc844307361134229802328b218c49d440238d3a1a6c7778ee30046152a1bcc4430d3a1a6c223844b088a4e5c97b854b281e008c769417182e20de40ca9365265e4cc4a51437982e24d24a158061026e02c434e937506f24cbc57886311d52379c6fc80f928b2035c9e0894a95e337e422d8df486f34dd40b893492856018409b80870162015c57886312846030c39388350e6637946f183791cc937967598ebf01f251646f280d686f31a7434f82fb1d42242c1bc4e658d3a1a6c7368e551cc21b3c07c8bf992b6035a578caf117f2399474b8ee11d421b22770ceb308b63aba750c69d0d361a7c17d86cf182d3a5e5fc8ef308b63b82732ce6108b639725fcc45f08d23b521bcc0d701f23bca0b8c171032a064c9b2932f1b6505c66f681712692018409b80870162015c34e8bf92846030c39388350e660de43188de31d7e3ae475792a71ab63796a348eb09bc750ac030813701621a7434d869f0d92152c9ca80231ae60bec608890b0c12356c7694d7380ae3992364c69d0d3e3b6c7338eff254e0beca368ee686f3021c02b817126922fe4a1180c30e4a211c3e7942b026e1a74348869b0d3e1b246f18e551d7e3abc95383791d612fe60b89349285604dc04380b100ae1a7434d83c317f218c4a2580c30e4a211c3e78d731caa3afc75c841f0a96008c7584d738e4e20d43e18725108e1f3c3a19349285604dc04380b100ae1a7434d8d730a96008c1ce8ea1001e520a6b9c137010e3bfc7338d73083e3b9a5fcc171269250ac0308137010e015c34e86c92896030c39288470f9e378c72a8ebf083e3ac40498bf89bc705c49a4942b00c2)) (q (ReplayFast.packedGroup 6 0xfe470a846306f50fe60118057284e50cc6e28d55043e1bd21bdc0231bbe371c2d9839b0cca175415380e30886015c34d81051bb61b3c4ba80c30e4e20d43e19440820f1a6c083864084ab008c05880e3260a375a0ebd3370e1504de01180b10d3a1a7c6e78e55011e04da0b8c02301621a7434f8dd3026e39720b3c02301621a7434f8dd51cbe04de9c88182820b06640ce8dbc8167015c04593732931008e058869d026e041406c80e101c6008c0598d671bd63a0404693111242059c75488d30d9a38bc73d845b26f239443048b0b00ce089c0b88c6c82cf117c9968e38816737b4011c10501c6038409b816703ae008c9e486c91d0d008e0eb80b1026e041407080db01c6059c011869d28b2095475f8eb10c122c2c0438137020a02cc0eb816704aa3afc07180b127e601846f28ee101c2036c01194591d62107c3e888350f860dd402b8067073909560eb82fb016204dc08280e101b6038c0b3802301b24fcc34f869d121637fc22d845d2809075e0588137020a038406d80e302ce008c34e869b03ae359c9e48e751d1e39440468e8726aa1b3c717837b1cf62c4408280e1026e1a7434d8067044e05c463941d7816204dc08280e101b6038c0b380231dca09540eb80612856399ca508e6483af041406d8db101c63b940b38e47016204dc06c869d0d36075c1fc926100c6518c3678bf887f31a74332869b073616cc2ea894719921b3ca3141d7816204dc08280e101b6038c0b380230cca116c26d40238d3a1a7c7408eb31de63b2417d8ea118223bbc3048ee308c6008a0b3d2f102cd05c61f08e8a82cf041407180db01c2036409b80b10d3a1a7c7408eb31ae23b2417d808d120e035c083c46b28d5041609b80b102e2041c22180c1020a059c75488d303ae0fe422a93d926f252541118644820b041c09b869d0d361a7c305816728860fe408282fb1822305c317852e820b041c0b39443020a1a749f08ebf1d724a9c22a94468c17041c334816728860fe430584551be25252365c69d25dd182e34e869b0a5f3b0c77f43f9820e510c082869d1de63bbc22a8451288e4a9c77141d7a71a3a3a0b3c107088618c2083c171026e041c0b3860b1d52234c1fc81d70a5e191602b80650d3a199434d869f15d62c44585862d046e18247018b0883af05c40b3860b11a60fe47548107020a04dc043815f0162015c34e869b03ae19149bc8e2b04462c44585862d26d64ed2322c105020e059c0eb81710c16234c1fc8ea9010e015c22e86450186065c712464581621a6c0b3869f06860d14082810703ae116c22e81710c16234c1fc8727106a284c1bc8d6d1c790de602b822306f1182e34d8105020e182c14a8ea5010e36e408181932705182e083810502ce4bc40ebc0b10d361a7c1a1834500ae39840489355262a0934721824f038e088c14b92a082cf041c0828171026e021c02b869d03ae059ca15947b01861c9442387710f9e182c32287630d963acc75f8eaf254e3ac4a3486090812101c008841b047e093c1298d6b01da02aa3b1c6450c1604140eb808700ae041c0b88167285651ec0618725108e1f3c39188450e2e04dc34e87631d663afc20f8eb101264c4422c94ab1ad51d8e48f86448d970bec43a464582ce50ac08281d7020e05c4a3d942b010e49aa305c10503ae021c02b810702e2059ca15947b01861c9442387710e861a6c30586cb1d66117c322940f0b52170c7578bf31d791b2e0828137010e1a7434f82fb121605cc0068101047a093c129825125e2365c6b88e210c62014406580a48c1750ac34d8e6108be1914a0785a90b8639745f98e6a82cf04140eb808700ae059ca3a80c30e46211438581070c1638d41118eab00764f5c037460b820a075c043805702ce51d40618727106a1ccc6d4810503ae021c02b816728ea030c39188450efe041c09b869d0d36088c9da860b16221a7434f862d18220ca415a460b820e088c043805701861c8c422870b0c1601bc76883d31df5059e082816703af06549cd94a282cf075c0b3817128ba041c09b808700ae1a7434f80c30e4a211c3a187710d9638d417d890b02e6003411e824f04a609446af93b71c111b2e39388350ec6117c02b869b044618ea0b3c107020a04dc34e869f1c86059c75941d7a5e2075a1bbc41b0911075e08381050d3e390c7308eb3054602441268195038e0dda083c10502e204dc058869d0d361a7c74081d70d963a3c4698e2f0d9a39ec083845b26f239443048c11199e2c2c17e8227043e3a2c73883e118da01a44f882f31792333416a87bf8cee4f2a366c8d31c5e3a3c357869d0cca1aac34f839b0b6617546618c0f1612087c70982350c1208dc73e8b5f26220a3a365c1d7064604140b88e810c56117c9e841d782e2021c02b8e75032a075c74782a701861c9c41a87331cea06546d741d782e204149788e80820b041422184470896111431892f682cf088c0eb41078d3a4e2a082c171026e1a74082810711a6059c586852f84464c220b3c16702e2041408388d31d52300c1fc808702be015c717852f26da030a297c0570d3e1c9c41a87630a5e3944048824d1c26071c10f82108a5f1a749538e7d026e256a083c10502ce04dc04380570d3a1a7c083942b289614bc0ca80c30e4e20d43998c1305f635ca083d455020a51d40838167026e021c02b869f0d96) (q (ReplayFast.packedGroup 6 0x6549b780610d5e1aa4355869f068a0d940a9825500f20a2c0248047082a514c3d287a30f3e1fe441588470e921f4c3ba81d51cfa36546b78e0d030a28b20eac1950d3a1a6c305840124ba0de40ea8409291507560ea8e8f1c52072c11e460b85f606546cd84dd1d42522a20ac41f27e6018405880ef0d5214bc357836502a601e497680470092006c04083b50d5650ac12a828b068a1b2c17d8137032a4dbc292821b0c1616a49ab94530f421e943d188350ff220ac3e187490eea366c3668e1f03961052366c1950802113c26e839f291d107e9f9942b26d2008c69e841f1a991b2e05893f3285614bc0308e530046349c0778e5f1ca21abc35686ab02a6095403c828b0092011c6c28d631c1a3964364c43f030a109c517452f81624fcca1580610d5e19a435580f50a5e18bc3188291008e01e4322c15305cd18c607a82be8a5f03d429782c08c5f095433482e68a5f008c1af8d2e816302c46f7424982d22afa058cdf727e60924058948889b7076410340b185f61a7c0588e0486f311142288ef284931a6c75293f30a4a136c0578195285604dc9b7869b0c62032c23583791bce14bc02382490e4a1c9c42388350e861dc43e184010c7a149429780610b5218bc1da807c8c5f18bc1cf8df48c770eb425e462f889a111476a460b8d3e017445e890d11a207c470e40c381861ca441587f50a51136e9f980af01e20b04078942b0d5e1aa4355836709b6182c14882be8c1703c403082ef260d14be02e8df48a4b11a4a0744db80960bbc954446d80be012c03e40bd81de02f220fc0230d3e349c17d80b08833119c2ea423d85f6021c3b881d5047a094c6bc44159cbe39f435786ad0d3a1a6c355869f051e35bc12980dd167608f45a18771108e1c9406185251dce4974771843d167210b476243f9808e49ea1bdc72901850de635786ab051e379c17d8deb26be1a7434f8b3b04a6355a12ac04b24f509266fc8445018603946f5418388b6035a0b8c0f902cf117406b4105a85e027205ec153037502e6a3b8d7a8163182461540af9a3a008e082816700464cbc0b893ac804702bc0118183020902be0b880232856059c9bb93570491008e0b880b901264d240b380af017a041401180b10d3a1a6c34f8dc71b9609546e48343049a0d140178379083109569a480231b96371c111869d01724a9c6e983f502ce02fc05780bd020a4b8c02b866527463aa42ea925115de2b449cc933b0e024c441e18dd6817305c49a48167015e02f408280230162015c34d869f1b8e372c11180b901224c54126824f0686071c9a840b98446008c6ea81670d3609246e480b90ece190431e87f908be11a42d487c71bae52646e94183a746234a0b3c0b1260a041412a837b02e2060c9a4869d254e041401180570cca371c6e98dcb04460a5c0b38ea90baa11542d99479118e4fc20c1c0b1260a04140c1837b85c2008c6e64183830609560b880e1020a008ca0c8dc2830702c40c193050d3e0414058869b0686008c6e3829727de372a0c1c1712692041419180231b9637546e38183088611449e841838446008c6ea808b00ae030c9f8872726963722083c057020e030a082c023020a05c46e741058d3a041495392dc82cf1a7495380230162015c34d846526e23a7401692e11ba2372c6e98dc71b9200ec1de80e1044601bc38588450ebe18ea083c057264d04160838167020e04140589475260a008c6ef82491b9637546e3808b08a2060c0cc8da28307088c070809100ae52ca0b3d42b02e2092209bd45d28f63942082c02325c602c402b869d0d3e041c0828dcf1b663afc0478183279e00b40848d8f028204dc04482a10c123ac495384191d5e110c22c846304aa3acc75c83c303364bf209bc137020b041c05886ad0d3a1aac082837b28564c140b3824908de024c20a946f1bfd0dee082802301621a7434f937506f6024c95384191ba600b40c1437ba6ea041c0589305004602c434d8dd31bbe371c12480630122509c6ad8dc51bb6087c3678b288493008ca3f4105820a4fcc083942b02ce05c6058930482cf008c97180b11bae377ca2c8e14820b110c06980cf020e02c402b869d0d3e038c1bd8171020a059ca1594510492060c01580fd0212086c1fc85a928565144011810501c611bc22192e300ae11b42e283ab083e022406187230e5621143fc870b105a136c30486cb0d9e18da26dc0e300ae37046d08f03006e05041ed806c883f1a6c7368e671cd61b3c1ed8c8a82cf0dec0b88105020e51d40b3417181a6033c01192e301623a146ad846302e21824769416781c6110c06780b100ae1a7434f8249030600ac07e8109049a059c1fcc3f5254e4d3c6da8d930112050499441678886008c971805702ce02240618727106a1ccc1fc86091b6e4f946ca43f980ae37049f28da082cf110c067805700ca059c04580c326864f9a124c0e30886033c01192e300ae1a7434f8dd31bbe4a9c70a8dd5284e50cc124808b1b8a355412780c30072108c9d5809c86f7034c067810700464b8c058869d0d3e0dec0c1802b02120934a2893f3043616a4a27846307f20f0c0718443019e015c05981671b6e3654044803702824bf21fcc1991b8236dc3048daa86f7038c221802325c6015c6ef82a706f650ac9b78e1508c60414a56437b8046377c15383c301c6110c9718dc70b66) (ReplayFast.packedGroup 6 0x4126abc03b077a0e7c0eb806c9aab144c28b817d0032029a6a6c047014d351e314843e9a8b13b43bf45718b5618ca2b5c5710d6a15aa6a0c19927b534f624b85130a6213ca69dc19f02f534de06f8041085a0272699c17b02fe0444279497584a225d2697c0f9057d0e0629c856886ff0e041bf86709a571f241ce4d2786a63472692c45b0765348607a83570575347607c82c09a3315840e14d1786b61b12689c6e70a721b8259cc0491671343e2b081c0999b1ba436f4cc385924a7a0b8c1a902e131ce0d49280984b0dc41ce4c0388d6300a607d22d08ae48a2601c6db0c852ff616282fe97f303cc9394921806a24825b3d34110e90a1e14382850d891cb63e6872d0e161f245b34bf387b201ca5b3c06f000a0e725afc2130ed21f241d04b438f9a520259dd30d04212ce60a8933e90ab064c0818854964b008410142098b3a0822585c1a103752c2617c816c95e34c6443a4aefa7a601ba575d34104212b4e025933e851b0dc41cf4289851a1b041444ad180560822516c875263e1f3a509c10d0ce127c6a4f806e92eb0a540e593c5047d256e35389478f660d22490c06b123f4c6c3e7490d8dca49c2483c6e70a721b72468c0ef118f0534024933e917b0f942364859a7d621d242ad3590279214e081813c847b021411e4105810a0412105c05b04151b5634986d490a3018c949484f81165272059c44d01651c0602e8700909b0224a01484781c63b2a422c69327711bee15486fa907b1a4c921483580a24a92418c085261d20be34c9288905b0144101481f8d264ba2037c05700dd01ae02b806a80e3015c038406d80ae01b2039c05700e5184e34a86128c231a54308460f8d2a183a306c6950c19139634b84e489c31a5c270416d810e05b2108c05b04210276042809c813f021404f423f811208fa0b7c08702dd05ce0438172874301741d0439f80ba0e7a04cc085013110160458404873b01741ce43a580ba0e921d1c05d0745085e02d82168427016c109421580b6085209ec059027904e602c81388277016409d44038116100a203c08b080d026e042809a8487022412146d18d261b4217fc69905fd139e34b84e689c71a5c27148198d2e491a182c69906090c0e34c830286031a6418046d38d261b4a36bc6930dad090604482408e7b20f439e4809907a2022401c84d10611d36426874c8df320d437c475b906a1d6a3e6c84528f91bce42286f28f6b21143e647b38f6a1eca3cec7b50f391e463da87908eab1ed43aa47418f6a1d02400c80310011fbe40187ee8fc7200c3f1475390061d4a40bc82f103d204e4178812901720bc405465b90b2196a3fdc85910311e9e3d388168ff31e9c3fd47db8f4e1f6a3dec7a70f79188e3fc862290571fe441648158ff220523aec7f90eb91fd641587f48fcf20ac3f346f7908e1bda3dbc8470f6d1d6642387588d4f2154353484b90a61a9a418c84b0d4d209642886a69047213c353465b9062196a311c8250c451bf6411862280271bf400946f98df2004a37bc6f700251bce379801290eb016ca3847cf820601649a247c381ce011c99f47a583424f1a3d1c09125651e8607992588f3f03dc937441181261042056c08d015902a604680a88b4319d42d044138126104a20bc093082d086e030821a849b024412642478122091a125c09104951b8e34d86e286271a7c18946dd8d361b72370c69b0dc11a2e339868a89eb1a7427a44f78d3a13da27cc69d09f113ce34e84f28767018c1d9407b80be01ea040c05f0101029e04680a6814b023405240ab811a02aa2cfc6750b3d169e33a85a68b4719d42d145a58cea169203ec05f00f91a3e339868e86331a7c18c43158d3e0c52188c69f06211dfe047923c82fb023c0be417b811e05ea0c0c08f030113ee34e84fa86f30fd41bc402380464efa3bdc04b24d11dde079937a8eeb008c6a647718046351a3b3c0231a891d8e0118d408ebf008c69e4743804634ea39ac0231a6d1cce0118d2a8e5f008c693472b80463492394c0231a411c9e0118d168e4b008c68947238046343a387c0231a311bd60118d328d9b1b9c36246cb8c4a1b12364c70f106a1e0c15a465d905e1dea318c0e1272518be314828a8c174df43b8452f8c5210da292c19501c2015c17d80890532504439787350e66211441588350e1614943ba87a104820aaca29452580ae02249c087f90eee5244121441f8a96125c27c441581ee12221b5c7f90f490d8e1b586b706c510260cc931c849309246bd43798cd20de417442498dfe09249fa440180964aa21bcc0790d3e1a6c1a98dd9068508f614b80dd2606094ca0940b18cce02c4982407980f208f40d392f4847b4c1403c41d5852204de07582c08173008c69740b1834e12ea03cd3f3285602c46ea80b90a4a374c02e844d026e370c6e58dcf1b9a008c68c80ef2856372414f936f00c2054c12a80791b8a00cc02382511aaa37446d180dd084e06640824137a84202c609b8e91026e4fcc05881d51cea008c69980ef2856395475880610d5e1ab4355815304aa01e470b828b0092011c1288d8f1ad61b2475541d5804634cc077942b00c21abc355862f0c620a44023807902a63a4209bc0b127e60184334841f026e0b9c07786ad0cba1aa40a98081037e06ec17b81a30d160f9c2b441378162107c07786cb05f64fcca15852f026e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ce438e884d00060262724c4dd02e536e614a8e4890a7064c429494d81d2029249ec499070a19c2489c4ef24c515be14e821687f7066409e439581ce01f211dcdb90d0d058633c864b0dce344c48385390646058497b823b07ee309c48b891317ea18e41a080d7185608e45ff84c907f6301c241856f036a29844ec850f07290fee32586470a1a186495243f7867a344a1cac11f069212bc3f087ac847713f428b8513067a18ac6038c13266230aa11cc5691cb249120b0c6790472058467b42399a26241c0b0834125424d14191864d0c96191c31c8ccb157e05a4180879b0f3a1d4c3f786a709ce08ec28b8239195508ee1fa861512ee25ec06b85390dce08e465584830ade35e493f42398852062a0b2c1b9090615ba0b0d2a1268a344c483862b064614e433c864d0c96191c3248341268e145c49e934b269218e4747894d12a6254464980d70c320364353884910961e743fd87e305fe0c04306823b047205840b283fb07ee4e9c37c8395024612ca747c517269624f432686471d1e4d3c36186bf05f24cc40b489410602035c3cd879d0ea61a9c30b8ca3269a15ac07680f9051e0a4c9a8c1ff04994d3628b934b036a062408f934ca69333149988ca6a68f241c29c86e7268e117c2b453479a2619343238323268a3a3c95089070c5614e49a39349011a23644a993311a8e25029a4c6e71a2614e49508341268a4d242b489070c5624f406b85390dce253e07b856c927b24f4998894ea69f2d8c9988b5aa69b27cc99889eea6972a7c9988a92a69315a42418e5901ad4d1e74c92a7093213029a2d3432543125c95053438a02143c54f53318c8e19241fe8619104a205c3064e138636384a4ccd331024a04844cc5331938a047c524532f80be06dc0ab532d90ce04944375329823e0484444532780c2086c01380d6a6331fa40c5530f8d3e0c6c36253098cf21a0294dc6ef25354c1e024807ea60b17e434553038cae0b62980c39125fb15e42c852f98c96193478152f7866e3baa97ac49709e637dc26052ef83424eea976c69b0c7a3aa2974c6770d014b8e1c88deca55315f495452e18afa0eb42e952b390464ad416a52a98be2167a384c5770e114a961c78ea09c7f38fc2a952a18a7212ea949c1b706d94a3623f8572a5131f8c256523d8a2648f2939c8390f124fda937c2d70f22210c342526b8a22141449c5261811a024414782890c4e3b4a92cc80b0f19494646785e512d5491e94693e2a48720e43c493e2a47b024c047853509ed371628384c51096208c3f18dc4a10f0ff4270507f898e21c624984ae90d721ac08f812510e121ae435812111193c0e2578eff85ae3bee3c887e49de7009c1014eef806a01aa775c6e90dc13b9e16082888b7716ec3384ee5863e023400b8091004e4a746b182909dc7209440585909dc30a3c76dc0c505813b562be86709da7005c01382068c1f36d43074ed18126023c24b854309f53b2e4bd861b11b13b2634c8e8e9d8b25ac30b897a9d87424c0c290229d7f14e42b64ebd891a10f275cc2c525813ade28f84e29d67024c0478eb1892e13e2757c03500da506c4184eab8e0e12ba752c0c5057d37366e688229d4337d42564e97830a3fe2748c1e1043509863c4880304c20b6a747c61b046e21243c982fe83d3079c0f486709d1719c40f4929e9d0f1fac3fe85529d0b022414a93f88de7016c0e486f29d03051409d452d8a9e14b273ec1a5061a05ea73dc67b0da539d607a8e718342035a736c0f51cd7068c06b42fd8d320bf44194e6781de2b4a42bc857106d399624984e29cc3108c20e8fc89cbf41fc843860920e939767e881451f6d396603184be9cab11a436e4e5381ee03a47e749758c1225d2728c4dd080539261298e489c9b01440974e498132507c9ea4e478326040c0b64e438926495271fc801109518d630486349c7b03fc0818fb89c7315740e04e3586e61bdc3864e2f8f560d22715c059265138a612981cf27a9389637386dc8c170a54157860b27a938862d286250c4e02b270fc2950396094411f4e1d8196086c00d807c9bef11846fb4e178c1e0c8c11a83109c2b4ad43d64e1386660b241884e0d97d2382657185e517b538162bb85929c071bb43624133821205ea096c133003204b26fec5f50d1537e6235864285eb1bb417a92709bef0df41d9481d901220726fac7e3109537c628f84ff0aa537be30b8da29bdb1f7c40385910caa12b26f5c3290605379641288170c211e5e3cb8de3a56a4fda6edc3230625375e3a9884a9ba3147c2724dcf8fda37363f084ae9b9719dc34246cb8a2a19d436547ff8ffa1ffc3ef8dc5907612bc32586849b8716042bf80309b27142c6c94dc1892e13d26dec31d0d8935fe2808d7e9b7350541a44db7824a06326dac817104936ce19183489b631e4c3a54daf8e9e1d5441d8dab8d4e191c342430590920b143c983049b5350243404da5858a0c126d1c08b011236126d0c6e10dbe11ac31f4d9b907620726cad4090d09364e04380850315363e3f6883b0d0936162bc86109aff124c2734d7b80b61f1c9cf930d274e00241094d79811a4d6a6b9c019040535c636086c3086d35be28a84f89adb49dc9d24d6b80a2081a687c0f71a1d359e1cf81d700dd059e0d180f702cd1c5e9ae87169ac719d41034d5f8076038411783d500dd356e06e84270082) (ReplayFast.packedGroup 6 0x10241e383bd0786487406981d30812050404d83bd006e0f1c07f811500c2017c02a843502ae21849f089630a7214c4443887909261a4c28084ad0fba4af427084e3089a0dd40c993db0e621ce437b87c9074a19ec0e8912492c7026c1e383bd2441155e9f0855681a70ed406980c7091a102404d83c3077a0f1c90e44098136017c71483bf07723e74714809b1cfa102403184bf0a36155c26184c912c539f61dc805f1ea138a602f8f550136017c21a8fab076e3e7a6a0c34b0ab220043d848658cde0bb238fc0d1018e06ea379d20923f618248da432d81fe350204dc09b281e018c1968435a6b610262b08e588713088c14b8408865b0cb41ec83d3242d0cb690c83cf24490aee0cc93b68137503c0e9806322621bcc896809b0576031c00a80a685774f1c14180631be6017c3a193ed086a0cb204dc063217603fc0309123022a4eb401b80551fea021406d82bb0e3e1c6c04c809b049e2c9488d945b03921c341c486f68e3f018c85d80ff022a4eb49ac8d41226e349c196d139079e450a15dc0631fea036c85d80ff00c2448c08a93ad006e0344063801f21e205ec17c8865226e06641518d41263a1cdc10f836b22360cb41a282bb049e09ac38f912690cb007c068817b05f2031c03183531cfa449ca1d871f80c2018c89181cf053a036c042805527aa1dcc99c86f90e3e20c41c4c38922711bce0e98063217603fc0309123022a503c9d680d1003e18c414b870b0ede4d746a091370de621947fa90f11cfa05ec89382f91c5121960e9940f00c604549d68061224618c43898785052e088c07080c7002a51cc05246f380c642ec07f8115275a018489186310e161c3438c80e1006e015489d914322720e3c1c5809b28223fd4893827522361bcc04588650866450289dc06308de0f3c89d4b25802a2c92a07c06300be074ca078fa4a82302240e786f6a81f017c03184ab1f35501603180610ba5500e12d809ca7eb14a49f8c7f90e714fbe3ef84b0a7db4df468bc3611a2d4fae0e482108e0f1c1c34353e78f220b6a9f2c66f09814f8628d8e58a7bb1a0c96582d6a7b3038411182970f9a38ac385800100d5489e1e283d11f35486e913921907ba486a913c3d307aa489a9ebc3bd07920f1c91153d182ba04a29d8c29d27614f3e42b93fe8eb31d643c04fa79f4e0ee47d053c980c64b720e9c1d3003e005409853c7818e0afa1bcc3790ebd21c62808870a27744e41e1913aa12b0ed42fe4f298c9a0b5a0e9c05f00c6074c79490a107a642520e9c1d3077a0f1c84d41d380be074c1dc8f2683a7017c79641d183a6074432d53c58af2185c2c953c18afa16827c4c66b09793dce7c48f72a77f17f42fd93b98afa16929dbc2a326394ed63c482daa6b70ed49ad50f1a1e206147fa53ad80c642ec0a09050a73719dc3685373a6e60e929cbc32925994e561ba8402a657064c995539390724e463c482d4a71f07cc9f1538da4e61a1a784cf1d1e1206147a0538b8e0a4fda9bcc5070aa5359e00880031acd42f61cc87b70e1942de3859337073923ae313929c90ef081c436c6270d89155e3468877216e155c43680d1018e070c9cc8223058244ba436c0d1018e070c00f801510da42fc0a088eaa16f21dc2ab80d1018e017c34681c31ea9355e0908f2c91d704bc82b48779cb20bcc9c6455791961a342ab846f01a2031c031806100be005401090bd038621dc47583f1216e07cc2fa82071aae445a85ec05f05e607140ae48eb90de131c47550b788de018c02f83f10bea259a6abc1f3018e0b0402f8d571eba430c8ae814505e621fa6abc0d1018e017c1118f5f05e6070c7a3493386e2355a2abd38f05e6155a462c0630979230610e821f1f0d22fe92c82d490fb50fc1584877926621da2abc55710fd21de43e84c310ed22e606980d100c64e2a2abc0d1272a031c0e1855711724e4c45f805f003e00547a98f312722050c0979378917f01840a290b7217a089c9c890c09173018c9cc88b9229245149c8914b26ca16bc11388c49173017c7aa4557a72a034406381c300be00540108207272e4e6c88e8f5500c2087c46088bf1172155c85f87fd100a05043c487b305ae4eae1a482c328c14e6e06880c703864e5c00a8021040e017c00f9393273604bc16093a91e3e050c79953a98446051c831539b818e017c00f8015043e087409782c11e6f3cdc0a18f22a72f005400f9399025e4e5a9ccc06122494e4606980c727214e5e030805f272e3cd40a3902ea72f018402f814502863c829cac2f1271d24ce26584c712654e4e26388c0a72317d4246538f9cb24e3606980d100c649c4372938b8a96125c25e50b9a096050485c53818f66217a7c4c21d1f114df606382c0a6f70cd418d8368a65b4ca4996537980c2017c82d9045044e3c72842d0851e46089c83553779df64fda9bac06126df0cf49b6c2c905d94dae111821f22b94da631385a6a6cb018c030935f8afa174a9adc0d3018e12329abc061066e0baa9aac37f24b54c6e98d813a8e031c04109534f8cd619bc0f5534d849a091c9a5c2c926930c74189534786e20ee41ce533183924a96152821281830e7c060821295df2bbc3ec4e8f808e039c03d4db98f721f423a4d29107651d1e23483b28e3b171497944ed853603749d3416d89da4b7a006c2fb04a61c740b68001001a36e238ec7490e8e)) (q (ReplayFast.packedGroup 6 0x514e6ca88230c9a514aa9acd950cf22af2654c6770cf232a2a99c1ef162554c630b861b146954bea978a950a122ab2a97c5110a16327a64ccc990a12142c5464c9999321444552552daa5a2ee42888a46aa5b14242858a429bb74b340af8ddaa9e30b2418c4d9b8c2e53c42ec8d9aaa57187c4015289a5122032a94c6c302fa4a7aa90c50f2a41549e94792fc9b8b04946e25525824212baa8bc7912a2d548e26183910959548628085071531547e280850d192d202640487acaa3b19e46ca551b8c5a19ec368551989263a82a8bc64d05a9323e280850d0a0e323aa8ac1212921544e0158246a9e7143ca795511823e273aa87ceff09695366a6c880caa1b07cc56c550b898a2f4aa84d25905b5541e16482e8aa0b1ecc9c255038f5a1cf40a555019c2a0b6aa7fd48f05b153f604a818ea9f70eb425c4e398bc638e2a7cc6dd0c561832a66c679299953de2628d94a7cf4f9c35354f5904a205ca7854f3a9d6336aa78c57b0c5a1832595c61b0c322caaa77c46501ad53b618d82c906660c4aa75c4c529d30494a484a8b8a1a141c2878a8aa9cf013c05354df901a203c3c887e329be0b62a72c4c52921538e22c8568a9234be4a4854e1892e1302a6fc6590965537630c86171931536e30c8617151953663f184b4a5974b2c34054d7824a4be4a5b54d5893e05e427a54d383e63812a68c4590825533e04a8292a99b176434154cb8f1e1e443f186a70ca212caa64c33d0dc1531ea1684b2a98b0df42308412928f251c42f4cc382fa330aa61c6171005530616494bf86760c42a5ec6950af2185ca5dd28f0b2552ce06494b29b7b1a7c6de54b98d3619c2a5bd4770d09207ea3c881ea96b3a6422c8440a96705f4065802d1d31380e18f8e02a9631b9437054afa77e169aa56c0f300f952ae016801d025d120624080d6a95319cc37586c4a94f126401854a585520d2a6c2c6171b09528619e86e2a93f1ba436e54898d2a15ec33c88332911527634c8eb8a5770ca49ff92bb17f951663f1880c8f7f1efc9fb4f6388ca51626f2c8491bca4af47b1549b82d2441aa2cc24d005e3a6242ed45910b9525e26284c918ed525626284c918f15246342942f90721e243ef942ea91f1964257548d81ee12329c9d3930d0d3bae19a8eeaa9171a4ca27548990721a0a794c803104620e495a8f290d055216232893d927a3a62a41c12505b537d66fa84b2a9030cec173547f8c5a320aa3ec62d19b951ee0928121134151e63168be0a8ef4ed441c5475893619c254ec125153951ce0928121132551c63358112a8df126c089546d8a3e4f3aa35c5e3279d2d0e0728b429b1f19dc6c75469823e4b4aa33c01d040d380e3398e02891f123c34354639b4a4b0c9f1545f90ae1a12309c57b0c5a184aa2ec47f0ad1516e10085a4a8b320ec9ff5455824a2b0aa29d2b505ad51460cf80d6a89f200c41c93fe9bcb1a546f2544b865220ba984c693100620e49744d9b9b364c22a23c8390d01225e02a8896a887130ca1f544183c20932a1fc12520ad50f60848130a8772afc30b8ab4a86f185c66c542b8d2a185ca15543397c218b45f5542f895e50b632c82d6860b1a64182542b8af23792a13c6930cee3652a11d4090d0d25de4bb861712cd2e4634c86951721500e26184c517692f9e349869517cd4f5e26284c713994dc65ed861717c9003614c800ca6b7134c11d423d80b608f2980c497097513b604284eca437039415a452d889214b22b8c4550ae102ce07180b2a17703d49ad507f807e500a75fd3d724353a16280907e9c93065c7244e398c2e4c026efc1a31c7137563738ebe9ba313fc6e8484d853e21326e9c445217537260d38e8483a3069c0e84dc781e20afa687c1a31a1d20c606d8830919b021c34e808b1baa4a9c6e980891b9250ac6e393711bbe199446653ed8dd24fb20b6c1a702d938a62df8e28a8431b94345541f8dd649c21cac047072935160d38d44a8331b9436f51618036091a7c2c5b30e013d8e32a84e69b6b021c0448da484cf25e413388f69b47368c7b1822322c1368e10e821f1f0923362d985d512e1099e6d186950c2a235c41280850112197413381ef1199368e34a86150c4e25a46da8da2a82720ec34154118bde1a2aa07c3350dbd4fb619b86dea7c3176c0f8861f1c094f1e0158019040d4eb6015869f06324b5c24b817ca6b70d7c0e052cf8cde0ba2952c371074147ee07680aa9acf119431f47019ace1c028dac46b03521b6c2a5456f839e15ba8a1c4970a8612e28a0c5431b8144ee37386e0a27301440984a898a022a2289bd13719de187465551378c32185c6514a898a1e14345444ec39d86442a74bce9721e944c6501839313dd44b607c80f50ad5449e2be85cea24b03c41604a7f9762049453f416d822205b2891c1c9054608426a6c0e71a9904ce0d38132a237141496750dd8b0a00c285dc373083a100a3a3c5c10e8d3fd60f082469ea301141e6858d07313cee36e83429d0b118c277854a9cfb00dc070806a9c53197c332866b12c74b5c10d4887879610b406f8447268e4e7c3ec84c708e521e60de929b0375218630e8590886b15dc2ec86831072201c41986a10b21026e2d992a480ab015404d8435078e0ef486e443580be3cf41dc8f3a8813140424984ac83a71b44920868483a313bc0be40d3a7aa4ce474240558136) (q (ReplayFast.packedGroup 6 0x4fda6b4c0f71ad156fe0b495beac9b446c95bd2b727ed4afe2828493023e12bc95f911aac970ce406b55b5ab6a583ab24cd010c3232bab23d08f1f26050486b485790ae4ba2b22c24d0521590e0468093087d5906047809309f1582e75f8f9f2c163ec2b1fcdf71a4a10dab1ec4bd2c0212eaa3ad5ed28e958ee25d96398cde0b9ab1bc2fb09ba242ab1ac8550e8902a607380a8927314042868938801b037400655198a0254625c4c329171158ce33682e698c7141c2868c62ac6316040ff85a0ac5f080c0ec82e884cb08dc13250b98a623702391d0b91e9d010e39980430e4558b61629624ac571a6434a8c2eac531a5c34c8c16ac4f188430d8c04ac4319343c54bfd846a2ff28d7c08f01224a7a8acc1a90625403e34e96209ffb3ff48d7901504ae45927fecffd04a2096c8074ffd9ffa094c8ac562586520c02b11c5070ab15886af6959ca62b107c27b4043a62a010c129872eac3f19b42cf561d834a4b7a6b9c02b1ae5586e8d08fa90446476a5fdc4c509922fea20bc4172c3315fc2d25617a0ae42fc0a08f54ac2b182411f4e9d9d3a01e21c1c38308211c1638282d4ac273e4c8e4822323292bee5d38afb03de2d22b08c21b05d1580623383b2970b58045c2560f86520d22b06c40f086d582e1dd8fa4abf357b4338536babf23d7c9b5914eac130b14764560783de4f8ab02c1a9097d580e0648342ac03341411b8c34969b13145a655ed8596580a5b7c0612bd92d4e5a984c316dd57e6b0095f8a46748dc90a86cf2465580e1668030a48319dc92053d9a382485417d911283a719dc0e9405b80b64f62625cc4b0c5a3122b00c229043a3db2af7c167097d337e7ca91cd04464662646c49b2bdd31f663e8c8c998f1b5c73d8cc70a3e337aaffc2c5272530eeaff8c3b0986313aaffc4c9098a30da646cc8d098633aa63ec4c9098a31f2afec32905fd57ee0909056abf346149b58f7eabef322c2388cb09427042c50955f5819603540e155f383420d0aaf5d5eb230a089c7bf55f189320e1a921d24327fd57be1668670abcf11c4af355ed81a20d0c17554038d064ffca0155eb844a08bc7b655e9977e11c45d955e7871e130c90e485d90ba4e6aaf2c49d0825578e5a884cb136d57861c895268c1b124c2808efe8af315e430655df88ca4fa2aeec5e30bca2bf2aedc3ad07dd576633b8cd2abaf179457c4c69872631a2aeac3351a250e0637383809dff3bfc42455d3a7021b4aae8d3bd0fad573e37592d4a1bb1bac9464c958a02143464a4c69872231a223dc48308f6035a45fc8bf0b25160e2c190dcab9b196427155cb8926376e41c88370fd648fc6ed84e2a8bf19dca2f4e3f8a3638faae4cff505d9571e24b8d6eab8b039423a40d3852a034a97fc0e505364bfaae1ceff0f0d57061c9839118cd56fe3f584e2a7d3024c9f4547da8fa33a2a86c1f52a192b460288ad0aa1b543459b5553898e0484a47c82325821f84a47553faaa6186c30b8b729d171a7c745953eab7b0bcc93855278d2a549aaddc1f113492d8634b869516c132fe34b8695197d56e634b8695199556de1a495b59c2a0b5aad9c46b0dc112062a383a9097d11e623c8480ab6303bc040540da81a12ea3d1c69f0f4556be2fa9420a4831a1492086d2926b015449a55adaa0a1a9aad5c463274956a624c86709dff4af42714e8582423bfc74255a785e61a3aad2c2e10621568e2628e3eab43200c42d86d0a5730cd495c559f8d261a54682559d892e19c2acdc463082556662be8ed4a9f3146ca7c559782423a12acac3ad07e1564e0e586f90ee64f52ac8c6b30b4d54562669514ab1f15f42d1558d85de0b9a76ac3ad0b9d2ef62718b318a361b82595cb2b177a2cc240cc493103132e634b869519713ade3258ea09b5719d476a4ccf8d2a333a63dcdab0f220b54329864d1b292dae2498eb696af2dac30c861b16ad2dae64d862116d527a663d89e893c3131426484cd13c131ee26384cb18f5500e33c8be297af0aac1a34bb5892632f2500ca01176a130c5eb4a01a80613245d749e99402130c4f44ebd811a024c06280cf1d79562eac0831097931a5c34a8bc8ab132b8c2f48bb2ab0f177c5f04bbd8c422ef2ac2c313062a0244ac05583811e024418a5581859e0b44018557f8b0207aa95cc31501224ae2622cc5b188a495461f557d86461b826d5c8431b5552d6a5a843eaaf710fc076848ca5730cd495c47a386221e8c3385579867a0b9aabbc6750d3e0b3c2c08670aaeb340c30d8b82aae7192c2735557aaae186430d8b5aa85b50b42714e178af618b470b8e7aaae3332c30d8b62aadf340430d8b80aadb17bc347556b83de0b52ab4c61b16d9559e31292a8aacb0494aa54ccf8d261a5c667556382be5586164833d0625557e164833d0621546634b9518aabb200caadc7ab0695556612d82daaaaf32ac3108b7caaab1b9436e555399de187c5be5453a8a6191c329926eaaa3493c41c8657272122fe32688beaa9f1d3c3aa92b50d4e194c16b554da4b23812aa5c50b031154de0f79536959b07d40f98acca6074ad498155498a3e546aaa3c5850ce155160fa81f315ad550eaa18cbd0a0a2ab2aa1c4ff0a162a82aa0c069029554e63359538aa7f091c94f553daa7a291c2828bc4aa7b13fc2858a44aa7729ac27f8a6caa7308642ea55378cee52daa00d4010d09) (ReplayFast.packedGroup 6 0xe4c97e4b89a83620c24c5c3cf1d9912a60d082e6886b262c5ee81150cc22e2421a815b26a63a8a21ac4352dde12a4b6f90baa4874e4432b8594a12b0ea425e44a989522e244cac6750ce619844ca84bc89535bbc4c58153095204fc5ee8d491b7e3a2401b80ff01c234225c4d6ef13162f742c581532db2352401b8bdd13165bbc21a84a9027e36fc07f8b891de2038c684c06d0e164d7409c4b898cc212ec25e8467291912a621a96ef13162f7433083b5097a12ec233858b02a612a46a483d9291a3bc255bc0ff0271162e33a86730bfa3a8a254c6750ce6425221ac661097614e45c48bdd0cea128c2548125086a0b4c55b85ff0b164ffa2ffcab903e628a22c5c8390a3619d4349867710ba522c41985ff0b162aca21ac673171204945618661097614e45c481250952128c25585310a3612f45ee86750cc61af4264843515722a6c9ff8ddb2486297221ac435150a0eb455d4b89adde262c0db8bdd0cc212ec29c85310cc212ec28d86630d7a19cc5c48ba7175228fc5ce84a309524ffc6ed88392b7e2e1a5c4c67317d212ac33084bb0a3612f425184a909922e2468483ad280620e433a937110052e2633186bd176e2eb49ff93cf1bb62e22596cae117a207c45964acd959a54cc5b44ab7824a19cc55b81f3144d5bde32b82d4adeb19d433985f6ade70f842fe56ef93160454b778156ade319849a996d8addf2f7433a86730cc2380425e83e50bf95b6633a86730bf935a633a804b040e076c10286bd0d720e543bd828e93175bbc4c54995875a17da4c5c98b0ce6283a4c5c9cb0992279c26289ff2db2049425484a309565bcc4358bdd0cc61af46b496f10a3614c44c589a1132a5b3c9ff8ddb13215bce33a8998ade31aec358866109725b9c2b454478c3e511a6b4c6bb120e0e046ea96df1ad110d62bb86790d0610d441c82d3100e165219ccd13120e0e046ea83391ad15bbe33984cd2ddb048408f8a50add70724109c29704255ba60928a7cadcf0f847664ab78cea19cc55b56e581c65952b71c1af2dc314ec2b655278c2e549ab3ad6df2db21984b3a80d6adbf19840d184ba847314dc11c49fb898a13344fd56dd898a13344ff56d98cc223125eecbdd0cea19cc51281251c192f765ee85e50bce5b64b6dc6750ce6198431d85d8adb319cc6444bdd8cea19ccb6c84c919e52ade5ee8125156d5b66b6b96d9075a5b52b6cc67514fd5b5e33084bcadab19d433985d8ada706d42b956d1876212fab67c1f324855b3697b915327d95b2e0d18eea8f470c3c6a287a2ad93143c96056c78d32495aa23c1f5117d37b66f69446ad8b091418b56c383e622faa3ac6270b414566a3a8030a2a711ac73650e78a921b827b9c1a722b13d9e8738f731ecd439e8738223043e459a873d153045246223acc193032e439a0fcc0e1052a072c01c825104520abc3ac81f8ad2f0384117969686f7015c070829506f55b060ec8d6aa737147c9cd56bf8a2605f26dcc6bf0d860a3a054c373080a36e41cc4047808e02a2876c2f302b53fbe8768feea547096c06e92a2ad7b18942d356bb812235a2b5cc2a304293e1622a8f84a17b00ec1b98427217a5ade06d806eab6718f4ad9863ead6b5ad48ba91cd043a4662b5ad6b5045608848c256b5a2ba08948a7494f929e15a2877c50f10053fce87781851fe55abe00e807ca1db061487645d98bb25abc59356b396362b940fa8ad6ad6307bc0f88bdc8bb35ac458c85d916415ac62ef85e519d95abe67985db19f55ab62f38cf2ad57088c80456a180725a82b54c22f00e5594e1119652ad4f07a412556a589b205f2b51c67d0bf95a86114806aad3f02c4387569d806a01b2b4dc1a702f55a6696183008c17072c128860aad2f0a5415a47bd8f7a1c82b4ac04b040e080cb49c6270b3d5a4607983e7091a0e542438459087d5a3e3758572ad1b15f42f785a0a66303bc0e147a78b5a4cc43b487a70bd5082e005801104155a2ea3286429c5338a497985a48c67186c31956898a2614d427a54e38a66538c2795551899a143c6ca48bfaaa2192445f5551aaa21a0ab43c1252d0b143ca48487d81c221f40375683888a11d21c2c66b09ea13e41c2959aad0319bc25d49b3899a13144d9567f893612f2985c31b062a0da40cf8d68a50f4a1c985567d8dd61a2ab3dc5b30b5a47d2b3ccb232cef1864580567582ce116c25c401386e60114009413580ae04d27a8c41d1ea159ce2239346ace303bc2b9566f889a0dd41ce441181da116421980a7003a1042b33d6670f552cc61918b30acdb0384037566b8c4e4aa2490c0db124159a628394e4a58b4b149fb5381a702583ab33c7952ccb0b14180528fa51e2182a00c507098a50028a1c063228505060a08f56acc719b417456618d320b1432d4eab9d561a02b2fc5d30cda0bb2b2ec2ed2cb719bc25e56598b9a086aa2ec51728b9486e14d921aa1bb145c86e45798c2e15e2a2dc62928b54bf630b92fcacaf18942d2507f81ba41fa6efc0e91bbd42e628990b8ac63189cb1856298d2658a2b15c6932c55512637595bca75b0a9ca2453a9859e4eb221dc21f275110e621d86bf087159561e7803b00d9594e3b2871100d6000c109532b810e4caaaadc04b25915566aac86a104be0984aad55599006208c3d592b52ab20d2a15cc2b901ad594629c856a80f7012403d564f824a)))) (q (q (ReplayFast.packedGroup 6 0x5c1c3d34b5f9f7e15c47ea959b1f8608945af8fcb263e3f04b828e671f7a0a241288ad496bf5c142b88fd5044a3f447e48371078a16bc14b8e671f7a07245af559b81de5c741604571ab363f2c2b89708ab370f94acd571f86fe0eca7a8c3731ea14c7e23480ef00be02449778fc701ae0a8c0cf8fb71f72214c39b930d263e0724108821d2e133f149338fc2ab3703bcb84531fab363ef210bc1cf042e4c7c42942b1852a094415856739aa6353c22384491f9649447e955c78b9619c293dd6371f7d3876ae38fc89b8f0f942e28e1d07652cee044829f274d2b3e01d8fc88eaf08740e4829708ca3f34b558b3b2cdd07967e1822901ca0a6c74882b104a23f020e3c02703b23ef493d81e1003601f41f28fd52e0e37fc7e480451f82071c0f2824f03f61d5c3b78fbb0342067c7e3884d1f7107960ec81e1003649ec03e83e51faa07942d197071b8e3f047de8fc305120944567527b81de3eea567c22b159d15c62b88fbf052e03bc7e88fc91f8a054c12a80811f7a0f9c0e4821d1f9e59cc59dcb3b0f8d15c62b88fd70b86086c00d927a8ae35c7c7e1970501de4cfc0778fc908aa00740408fd1076a0f9c9a38fcf273e03943ec847508ee106c7b3854f0ae15c861f38080ae3f5074b8ec35f1f895c66071806eae2f175c077839b08de0fa4b84c0812e0b054c7e2527ba4f63f12b64c0e508ed5aae1df8fd0904f0f047df8827273e5a142d492f2ad0b0f0cb41c455074558de1708fc4ab3709547e2521b844a08741118fd51f7a3c141e087771f9d0f067c28f0507823f127c2c0e5054a088c1e18f84902b394c7dd46339fa617b60cd8fb68bd73edc291ce5d26390caeb1b832b0a46486a2b8d59b1fa50cae1958523845e08ac7828fc51f7a0f0612a8fba865758dc2d583c105360394223805d1aa20ac4b41839f0f8e4e7c40a882b0fb217ac2f685710c6e18ccae284770a1254ac424885b0ff637bc9d3832b0a464b32b41c29b01ca58dc15885ab0782111c02e800b07461f1c9cf881510561f649d385ed0c6e18ccae284770656148c2848844ac6f16ac1e084470f064e7c1d155eb878e3f42414c6370a5a1fd441455c78b660dc422a83a4a8731e5cb324e4790a650e47235511aa223e7c1e1921caa230edc1de8faa98231a5460849e993c227a2a3dc997098a267a663c6d30cee331a7f7cfef20954c56117822922fd494625b92d6a2eb05140a3902c862f0c7418b514d898a2e7c262812514d942e653b8125174d28ae85c811f024228aa85cc98d024a26ba608c6970d323042730ce6121313d9e7b390a5084e3f3a7b3c42d083a3f32577c0e315de3d9a842c121177541ce33a84daa0b300741d950538e624ecc4264eaf81b63aba7b5c04d02611f5e3eb93bd08093d9e20e96829eb710d477a4f199d224bcc1484f0f85ee0b9a785c433298918d615086349a83142c6a04ee59dca45d48cc821f1f293b96772822704423d7a772d14f045a3db218bc317034a0c4271fc1af0ad9373e6e78e3f1e1e08947854e3f844e08bc8004dcfa02e5aac78c4cdfabd6337a661d47b2a22294a4b9c221044e3da24b0c4931b9e138246cc54b10d6035a456d085115a3cbc1119072919f043c0bd48adae3a089479048839ece22b48a688831ece22b48a68f5c80f703cc03d48ad9ece08ac11682211ed5220e1128f5a860f0c1cb0144fb81e2020220fc41f24a213ec44188cf12f60ff446c8093011a009400b88f9026222b404b9716919f25044b09567119d220e441896109f61a5c26c80c5011a024416088cf05125c24ab381ed127225044bd861910464ad447c93e3122d220e4b084fb1106175c46795670c4e0c7c17784d9019e0eb489386410dd24bdc19b8ee506ce157428c48cf883e233c2ef897292c324dc661841e89f7254c829841f011e42e44b084c5128225ec30c86950a1a024c04784971c7e13ea829c08f0126571a826c097024a063a823c0930122023c18a83190d8619bc27c5039824a5b22441c88311f14036425875303113f96249811f095d08de11b8093011a02440478097201a3f941fe816912213a5e74b90569107107c44184cd02425a144564cc38bd2233a485c6970d32242a20fc41f130921ae34e80cf019a024c0479314883f175c34782f3019a175c00b8025019e508434586ed0d525c1404886b72e32330c1a180c50382024c04786b5083e04ac43590470126023c8269059207258dc829571d844e08bc8355047819a03140e08091208d5c6e12b825320c55c662eb967d13095c5e0928fccae2b0cdc68957138a16256aadac2c52b6943a608e90489fd33fa4874818520855c4608e9042a29b089c117822d22995c3e3129642ae1b0b248d7570b8122023c1648316a1e343c48285709811a0244313831d051d5c1e7de858d1f915c1606780cd0126023cb3e868b0d6a4c52a78c091011e0cf4a7857038122023c18d8314ae03125c27d54778bca07cca3b93feadff18942cf56fd8d2a18642888802ad3700b424e8d6f2d3613cab7dc50715595be635296c38bca5b0a52cc5010a1e2962366c69b0d993036b7c8c0d0a162962b7cc50509fe296aa9dd53b0a16141462056ef806205e4ac24533881a14cc27956678a12144452d55d3861e19c2adfc5430db954ce19495d32c1d045e163811705ad4e462858802a1770ca4b33960e97bb) (q (ReplayFast.packedGroup 6 0x2bf20f2c5a90886003c78283db268e08bc1d1800b06563f5c2328fcd29321f1c9cf87c90f0a1f6438a96c92d5215347dd813f03860d14b4b82b71f82093c7fa40b3a68e003c782800b1aa6353c23b8fcb088e07942d485c30b7e3f5c14d882b119208a47de8fc5104e0b8431b8fc705be3edc367867103323f4c0598fcd08c613ac9f448c9801e3c1456787569057003c782870b266e5a120f2c4771f964d1c154800f1e0a002c9798fbd007208a43ab87130f0a079410d8975264d11de2e284770b8a002c23493268ebb3f5c30488c88eaf0f0cb8c41fb843e072401c971903f61d7438943c187921c02146d2f31f79071e079882a8137111c1db828c80073f2c7df80031f7a1d5c04d8fd680070a5c6a883c11fae11947e696ab1f76071c782966f0f8e1f249868715000525d67eb84651f9a11ac7e996ab06ea022c02e8d51088607847e082950bda4cd2230cfc3074611a42308fd71f9a086c0ec81e11f7a3f04115897488ef11dc08349139aa6353c928821a90530f4c7e845279f9200ec1ec822315de3f3438a87db0e164d741ec82231bee3f242938fd31f6e3a0405f819308ea3ee22f5cfb7033217aa1e2c5c10c7d075e0eb8fd080ab3f545748fc31f76117c00581c701ee3c1402a82231f7e170c99340559fa20e8c22f8055078a3f043858b6710523efa1e2c1c71e0a0f140ebc3d31f9101560e38f0500165aec03180551f96397403981d72cde3f346b385a9263d1f5e244851709191d2696f8fb8874b02dc01380170052024c20f8fcd1faa11347e585c107c21d22105c5b3243635ec10583a4816f02dcb3f4703821e0444ae344758076354457784751f9a106c4894635861a3f0205bcfb7016e03f431a844308ce118422d8fd31f9a3f3c0cd808b1aa24e0a31ac0190fae31b47e78635295a3c1231ac6351f860e8c01687d7076616a405b8fd11cba1c0c94a87112ca63efc2e28fd507ba5aa2636c00f1e0a31b438192951cba1c4470e47d78fae4a54388800f1e0a18d47e183a3190e3f3c72e8e1d87461e9a643c3e11cba3f54a2b8fc898db18d47e1400380de000c10847d79f76071c78287039f6e03f472e81388c6b007c012800b01ae0a9607a8fba85472b3c09a40b7816e0a8cacd8fd6827b04f494b966e854702dc01582a3049a3f0414f86348547009400f80b7005a00640158d531a9e560424d821b04b3172433840bba6923fd418c40b7803e00947df82a3052e3f1c7e180b71cea3eea05bcfbf054a3f5c2328fcd08d23f2c1ba846b1fa60a747e082971f860a8c7e380bb016e03f40158247049a09ac17c830d1f7a3ee40e48e490e8a1be401c82588a4f0ed42a784490fb65b2223bcd531a9e49447e98fd10a9e3f5c0f08fc1005e006c23b83b3076a3f2429392a7092e4b5a293c44b08de3f347b38e1d0c120dcc3eb44779fae3f0415080891aa2032c23083a91f9a182423b807d1e0911de2a7844b00ae0f6463b89071a7a321c63684770a4e1c0a92dc2232cd938766a8846f1f9a3d9c222847281373efc0e48fcb01361da43e48e1ca2470a84b0a4e3da61a15ba6ffcfd107963f22565c3d91fa11e9eb2a8fc880172b2c7e7800b08923f4c0d18fba80173eec5658fcf1aa2002c7df81910f4e067c0d08f051f6e3ee471e8fc7010e0a8c72e8e2a9aa3038c12c4aed876e3092565c25915963f1c0d08fba95973edc72e81910276002c7df8737261a2b2c1118fc315d33f149338fba9597002c7df8191276e448c43a80e11f7a3f047e1826b1a5d285e0f4824c878b397403943a381c209667dd81c71e09078e07096a08017003c00541078b8a086a005cfb71e0a39747dd81a11f8e068c7e9819f1f72002c1e28fd70f9e115c1538737020e0dac070925a80173eec0d08fc7033e3ee40058d5103c607640f08fbd1f820c6417d89a7035e06b45768a1715d2142c0c787550ea61a9c3d8825915965294144400b801e3c1472e800a80cf012c103857d2d29003e0e38fba80170644782800b25e6086c7488fbd1bfe3f041148fd701120a847e18fb7001e34747e78fbb2ce6038c0cf8e3d1c55002e7db93ad1faa170c7eb85c51f9611540058f04801f3c147e282291f860d7c7dd400b9f963f5c2d4819102761ce43e483a3074a019c005800f1c56566e1538634a75b3c14064822f268f3f147e192651f750f1610d85c31faa59647e585a903223f441e28fb702761ce43e4931fa54a3f226ffcfbd045a37fc7ea525ba75a3f0a6ffc0d51053170c31f41078206021c0c881068fef018c322c41f01ad18d6b1b8fc68ae311a431f452d888e1f649cf9346838f071c7e585711faa107c02f97172bde3f3a0e3c5711faa03bc0e38fc504aa3ef411592651f85071e2b88fd50f4e03bc0e38fd30346107c2338dfe838f3edc0e388290b521e9cb1b8fc71fae1b3c28d819901de3f4432286350fee14b47e7882b87c65abc92d46358f4e3a447e081c71fae115cb1b8fc70d9e20ac98f84610c6a3f320e3c7a708d2071cb2c48299fae115c3d396371f8e1b3c153851b1f6e06647e88645263e116c4148fcea63f1e9c2b88fd5083e03bc6ff46458f4e58dc07780d5038e086c1d696810c8a02025afc7690f924a923d3cfbf0ae23f540778b5f1fae4c7c7e19705080202047de83b504421e9a98fd7050ae23f5411280ef0102399c1da8fbd0f4f) (ReplayFast.packedGroup 6 0x218223ac64f249d118e2be85f10b45118635a84408887192c323850f1b99101e92c8594880b12641d784bc87f71adc36196e287930144025815a86570cacaec43c1a3c646dc17d9108874b18a414482930d860c747b1843c874706d42b543838c8e508a197c50f065d0dde1d684be865f047c6e6432b82c232ea172c54909810ade08f8121148d0ad608f8121149d0ac608f812114890a96049806129dd0a8e4cd89c88487024c2318e6a800f001c80b8fff04a24042105c6b30d820d920f2c47f24ed075e649861d198102fe0d392de816f591c05b9033028e3ce205bc14502863c9205acfaf1f661b3c7cc40b3aa220f3c7d240738a1e04949bb84b480b7189c2d240558a1e5bea007c6970c19002e33682e4801304240be4007800e46c412b9166800f096c129915a800b10e431492a70a2a1102001c0eb04de0afa000cfbb000203d47e1800305323f1c14b927a800700041528003000a3efc05f8fb7000203640078f051f86088c2914005800220540028fcb0892112c7e98fd70b9a244a002c001088e2052001c0051f7e58dc0014005801e3c1472e8005000203645748fc3000e0d14364800500a9001e5748fc3000a000c7db8001001e3c1400580070012064c0cd8fb91fa63eec72980550e161c549a087db00b63f2c7c28fd70db60d0c43a863480b700047db8fbb1ca6066c7e981931f7200140078f0500b611d47e4405b80023eec6ff8e5280ab00047dd8e5301b2003c7828acb00e500265748fc31f6e003c02d8f04800f3edc00080d9001e3c1405a931c800b00040078f050446001a001cfc700063efc7e48001000a001e1528fc2800b00140438fb901163f340448fc1000e3edc0cc8001102a0aa47db800101b2003c782846f079e03ec059933726ba4f6c09f80550e261c543c287db00123f5411796c9056a15341a281be801307847488107001101560078f0500aa357c1148fd51d223ef438e80088167003c78283cf0002032c6a98d4f0e161f546af8fd51d223f142df82df0ce25714278841b070500167db8199000203640078f0500ae1f349d3870b273e00145748fc31f9201546af82291faa3ef438e92f300133f2c2d4809a800b205400040039f6e3f1c0cc800101b2003c782805700064edc1118fc301f23f3c00287cd0e161e9a002c00101f23f3c7db80d9001e3c1400393db252a3f2438896548007003c72e8f04800300047e58003000a119c3194005800a3f3c0008fcb00c6003c782934701663efc11183a300164eec7e080090b524ec49a0870b1fa239745f94009800a3f3c0008fcb001e3c149a380b31f7e088c1d18fd11cba0f642938072800700147e78003268e02cc7df8297001e3c1411183a31f9200ec1e78055026a1c2c0048aea80ab00ec1e79718800b00047e580630016116c002864500a900160008fcb08b6018c0078f05268e02cc7df822300164eec7e0800510b21f42002c1e500023f2c22d80b70b520ecc1b780051f9a3f5c005806327763f04304800306ee101205bc0051f9a3f5c0008fcb08b6002c03181e503ae4eec7e0860901663efc0e78003268e0a5c0078f05044602dc9d8876127664ef412182f90912106c20384d902d61d220ebd34701663efc14b83a3000a3f34045800f1e0a000c11181d7054507960008fcb08b6002c1f087f71fa900160008fcb08b6018c0078f05268e02cc7df822300164eec3fb8fc11faa0f846fb85a927623f249a0803b0e1620a492d4003800a000c7e74005800a3f4c9a380b31f7e0a5c1d1800f1e0a088c2f58fc700023f2c031844b088a3f5c7e6809318e5000e00580011f96018c0f28fd708a2000a0f2c0051fa64d1c0598fbf052e0e8c0078f05044617ac7e380011f96018c1d28c72800b00047e58063001611242278fcf00074d847e64001800602fc000400381663efc0018fcf000a4d1c14b800f1e0a088c1d195eb0e0100162d985af00aa3f5a000c0031f9e0e6c9a380b31f7e0a5c0078f0504460e8c7db80050b5207947eb80550bae107c1e483c108a63f4c0008fc718e63e24a02400184465ae43b29341252a1c2c1fd800124b507969a380b31f7e0a5c1d181e4800b4d1c0598fbf052e0e8c0028fd703cb1154105400580063f3c9a380b31f7e0a5c0078f0500aa16bc4278d671f99000e1cd934701663efc14b800f1e0a088c1d1800b1f0a000c1e184471fae1c042d480051f82024406b8fb70562218c0f242b183323f1c0cd8c031fa50a36274817c83cb015c396400581663efc0e78447001e3c141e1934701663efc14b822304221da49a0870b24b60014695413d807208a403787130f0a0ac2059c061268e0e8c0078f0500ae002c0598fcf26c23f3404581e51f9604f42268375045e08a402a8fbd1f8a3f5c97982e1053616a47e38fb703324dca0f2c0b31f9e0184005845b01ae00a420f8fd50b8a0f84692413d81663f3c030800b027a3f4c22e93bb01ae3f0420f80550eb904f60078f052bd6113404580b31f9e01849a383a3001e3c1409e80551fae0a6c2f6832f026a16a401c828c827b4d1c0078f050016107c06b845f1fae16ac14d85ed109d02ce03093470552003c782800b01663f5420f822f07b6035c0f284611f960cac7eb846b08ca3f4c7e685ed1f6e04f4b3780010f921c543ab41e5801e3c147ea83db268e08bc0f28fcb0756))) (q (ReplayFast.packedGroup 6 0x402480087111abd213e4278f589e0f3c1c4278f7c9e0f3abc7f54c758c7a43dc875860317ca20bc615452598ea14947578f41109f3d2c3018be50c063f6462c884f185514962928f071e263c347ecc2fb0c0630aa292cfd91fc63fc47f58fed0c06149263acffb1d5e3d62099cd0f0266233c63a82f702ae4d5425e5327863e0c742e393010a624c9c6b8533384360bb2993c6c30d7a1abc35b86c12d7a0a1c220531faace35c297fcac11f36339263ac8cf159527962638ce68f9b2fa45618c5f1a0e447c6184703a6021504298851b063a171c24b86c32c820c7c35b88b90e0656f425e89e51d620df463a866d08261f346b8d37122aa185c55f8ce31f36340263acdf70d6e56f42e384970d5e4a8c6d5832322aa3ffc30b8c8528d634024f2c5450a8214c42e384970d7a1abc27788cf1f760dfcb00857d2546580c2468d71226d1c0e9808545092e0c7418f86bd0d5e1adc4f288cf02f612f47dd837f2c021c0c2de82e90d160bda4f2d3010a62125c18f86c30d6e3ac44f292ff0d1617bc6fb84bc93cb0c7c9808531037e279463a4c77837e31d663b861718e931de0968be51336415a63ac12d13fb266482b49e593ca130c26589f90c2e27f24f2c9e5098e31d430b8c7693cb278c30b89e4a5ff06fc17b89e9226529a652b8a6914862a5c54a82c50cee48dc937812514ad4bae5c59237178546ae8d58bde98135a1c5ec4bc1952a2f040928c08a5af07b42d252c999423e6c54b52c597362e2c5e18bc10652215a95ccdab15954ade5cd968714d14a8e35e86af2b8e0bb2912c1f32895171e24b86c30d7a1adc2a195bf244a13cc23285c70981317695b8d7a98ab315430b8c5ca51b29947cd8c34a4f704940908990a2b7456c5f2526594c204945c9524f8a624c028adc12514bd171e2e3863e9fff340c30b8cf49967280c30b8a0a98132f046048c3f2b6a32ca5b3c57d0bf501ce8ad86b7249e37f430c841b1ffe2f9418e861922b6493c6158b670d6e37f420d848724ca31e40398aaaa4cb1864af38c8496cf1adc6fe8c850986132c5b34fff892e1b0c35b8ffe96cf125cade8b6713fd493e24b831d249e49ec9328c31098a2d9c60c527b892e2fa42628b6717a94996927841b2c920c7c26293010a3614c42a18c4d155633a40929259a58a4e5a7ffc5311ffe1222927d24f249a1864b438abea49f106cb244efb9df60b62926c61917c948de194945ea44b125c2a191410dc252e40d288cea4372e3c5cf939717b148660928a6ea42f2ad45ed94e919e501ce1c78072a3c74e5c8d5d4f31571456e18f831d0c3a4c042a19155956a30846298bdb19ea447e19482c5024a56da88cc6630cd219bc50b4e558a8e39523b2c76509f1043e08781809bff03dc6ff4fe58a023f92293c2cd0a4d445e283952292c314044b05033881e5a6a132c61b04c9405e2f296ce86f702241bd501181ee499268cc1a31a313ffe28994e29faf112cae24db78a1e36da7eac50b031500360ca800c890b11349ca43a3890a0e8a576c44715d915c62e6857080874cec02145338a2614ca7e9c08d26653f4606d969c9f9f00d4b5b4fcd80c24eea0b2c51702c93f2e375945c8f931b9c3e44fc980be556a6f2c6971bc93f1e18f96449f8b112c97f4fc38a1e535a7e0c1e127513efe28995289f7b1454b064fbb8d3a56727dcc51725193ede18d92b896d714045b54fa38596551a7cdc50f29d5059637781649f0b0144964407b82a201ea1acc1a527750a360d3810905190d3e1a783590d8902ce0599511078e0efc1dc8f9c816702cc7c283d307963e8a7c2d21707b23e6a059c0b324313dd637585689ec7145c312847f086d37b62848393098a37b27a6c4d3091e4b427a4c689246d3d1e08f90569e7316242fb47a78dd21e9a782c21b25e616042d04eff9d220c42404d3e110124e12743c57d25d6173a0f5c21903d53a06122929e9cd7145c3664e5d859255e2729c50502d23bfa728c11f1d5538763148dbc90db19d44364dff88be39c26e5ce711a2502ce05992249b2b17cc3474489929e12242b44d7b824a143c0c44d5399a605a45624d5199f618b46804d4f88be1232695c2c9021e34ea643c21d254531b60a9808084d3025c288924d04d1300e0f781f117b52fce2c2824c96cf14c425d4aef9ae644e2575c7ab26492ba616282d8959f1b94ade4acb92c60ba24e4c57708ed1e9e3d386e092eb0ccc4b9c2c905cd244e19a87a71dd5232697383c92bda58ba431c1f30b2521662a19300909f0b143824593904a1a9c40587910b2520ae30f81f5100e1e242c9d6f70b2520a66e588430f66583a413c50729ed205628395528fef133c6e547d98db64baa3eac12105b51f4630b95e08f9b19d4a2d900e8f9314f431c86dc8f4f1ba41b3836522a61b7a3b4d2cd10b61e543f595cd06011d960bd8181034e13ca3b0c0e901551d7622085151d3210e23abc6ef261d1d2636186b70ad91cb62278e508e03031406681c08c9f208c32785908d930434a5346378b3e15fca5a46358212067c0be4633809a029a27fc4ff0a3e3a1c271440783e6101c16d460d8c1a18cc7a6821f223d18ce114821d1e91183688c8f470446445a2f6c04b00fd17ae34c8d948b7f370c2d145ab8b5646ac8c0821f1f6916ae4b98f75045a4552293ce130666148e74882ec89d70b24a4044778726) (q (ReplayFast.packedGroup 6 0x58e0b5854d00e60c7418f86c30d6e223c0b184b50ada227c0c881a121ce12fc197811d025a40fc81a90af0a56305c4b0c4dd254e429a48ec5c505d914ae0b4885327e214aa197c9f71782276a0b1c91d02c60c74039853b02fe14e4447816b21ea05a419789f6923b058c18e8539111e05ac4ed832f823a061e096905682c701cc18e85392c5214ec0bf851b111e05ac18f86c30d7a1abc360824f0ac221e41a180d901de03a407a8187123a276c60b811d139a058c09690a91e5a3b0c0009083006a0a64249832f12c210bc082c4450209273628281890e9e1d2c95a92bd2859061e29d85390ac258a40bf82c5025a330c8548001207e59340c392c1085e49dc64b488f82d601cc18e89cd0a72223a4e6c16b00e60c7418f86c30d6e15b444f81a121ce223e5e789cf257e2e5a0b5c073063a0c7c36186b702d62234444888f1736294a447c6b70d861af435786c1025a28f451f83290d8e291434b88890a02223c2b485730a7614dc6bc834312b6408c908842f0882290a44fc94f037615b2447ca3d147e223c2b080f7105212fcb4081bb14a2224e22d837f034259f417683e10b8a0eca447c98f0ada585c28d80f3246e2944b90967c82d701cc18e831f0d861adc4ce888f0d8e2fc428d853b02d60c8cb0181bb0ae6224ca2f8a63025a227a449c6c30d6e2fc429d831f063a01cc44786c702d6580c0dd85730a3626744499237025a273444fd67d2e42585a449c31f00e6227c4ce416b933a05ac09695fa8e0b03ccb90416b863a01cc5f8853b02fe146c35b86af0d7a1b0c18f888f133a1b04127856110f203bc07a812d1126227c162960f065242ecada87a90e0a48447cc91d1010e0ac491f822900ae05ac7e286d697e31adc361831f063a01cc447899d096a04b4449889b113f29ac090882691370484ada4893a4f640d4723903e911f226c5f8889314ca223c5cd489b913e226c5cd8aa297e32fc429c8bc097e3253c2b681bb0342439c5e0ccc3104d2e6e29c86dd161f1b8452dc3811bfe37524e6caa104f6209c531499f829601a45874845979e4afc4e74827a6ee21c23e6d4910e0704844ce45c7858a05a49fb83232d3115161fe8b9a896b1b0c35e86af0d6e1b044a7856d033e21e2182c50f024a553c6bd427badda267c09289cc80e7493c13d831f063a171c03984970d860c1427a851b096a30042e386c10a8a2f645298b970a161a64ad145458a8a2abc5e08c1c8a8b4a3434c8dc514ca29e434c8507098a209c401924728465474325885b03da175c55e8ea12782151225ac4b5063e0c7413d85c70f9912d6349831f00e61b04422870310464ad43f08a5b26122e542eb8ba514ea049425a8ae903da16342d38c5294b7131452d4b95863a0c7c5fa4a5b863e3134422c8450a0e1b0c24b830509ea146c52d8a69a7024e5a52dc31d183121163618497060a13d428d831d00e621141948c1900e61a4c33b8826860b0c74039815f2602146c5ca830514b629a463b9427098a3062534c073172a0c7c18e85c7060a1a4c0af93010a36296c401885b19422fc490d84c514d132866508a6c97e30c7c18e807326022e54182815f0a36296c5f88ca18d2619dca7b4bf18d26213c5f84a5b863e0c742878507148e296c536939724f258b2182c31d0b8e0c142878507155d0c1618e827b0b8e0c145cb928d18390c1618e815f063e171c0398699060a2ea46508a78860b01cc5ca831d0b8e1a6440187fd2602146c1828bd914a6131496845458b1a478a182c69900e60c742e38b95248e07b4424879302be59941918305046a4c042a288cf092e12f46af8aaf098a4a8ca9a4d5f90961d4c0c5955d012a0aa41444b95863a057c13d85c700e62e545638ceb17da30d428586991943212c3a98d7a972b0c74980851b02be09ec18f8073172931de194869310921b543c9864d2c492e5634980551006208c424884b10b64ad43c98753187a306c5319565172930f661e832918eb5884b124c3da1724fdc5d34c01958e2fb461a8bc18d32213a5c5cc010a16295a38bc717013929a6a13850b147a20a451f427b863a493c2e3831f063a1adc13d4a2da0b63c7411790488283416c0a090c091b319b4565484f8a1e049475c47038a1e141c536427bab7a09ec4ee89d91422267488f89ca84f706fc09682b504f61506263905684f733a45ea8c4d2b6a3062039c31d063e1adc2e393010a621c0c03995bd1bfa32cc8aa861719c6131c63b4133898e50fa039c703260214c428d831d0b8e01cc24b831f026609ec2a08bc10c7632a446c884f098a30f2427c5d70d0620dc91f884f272e4b2246cc4c51801213e5c59397178515065e0884f187a1504600484f8bae4b147cd8a6884f704cc98085310a360c742e380730d860c7c35e86c104f6587c7dd838502be59242d381ed109e131453492b71f864baa427cc3d18022ee4a258ca08f431b049544541a5d648dc964427ba26e04ce361831d0e064c042e386c1026609ec22080a10a6215142a085259172236213dc49707c212f2099c6bd063e0c742e393010a621514381931f0d8601cc24b96410d5e1b0412793271a1e04cc75884331ae2169c2cf81ed04f60804139866d0c7a0ed495c82f7027e22e425e8dc30f4203f4292832305c231d4783884f1d5e373c5168fe11fb63f7c30193c2945b04e45169295200a) (ReplayFast.packedGroup 6 0x18fc48342818a021a5c89b884b0ea61fbc5fa8a7502d235ec6bf854517c9090608e89cc82df05a40b74163863e01cc621850109262e5418f851b02c5078e53b84c914cd058e53a8ba502d2058a0c8c50502d2124c0b7d5c327ed058e27181251bc61fb2061c1690a0a1da2009d2a709790036360831f063a01cc0b183fb001a1adc36185690ae60e0429b81b52b7a00a4009817f1af2035c121841f112a2414493892f126249fc93581692612248c8878421221900a60308063097a0d0c432401382c60fec35b86c3001a15a42b983810a6e06d418f831d00e605fc061816f2b7a146c09f86c10052054c1a18d7901ae090c93f893903220ca400990928323262448094e9116900a60b183fb0d6e1b0c00685690ae60e0429b81b5063e0c74039817f02de056c0da834301ae58e417580910052107c25e8dc727b1030e0b186b70d8600342b981b50ad214dc1c083fb018605be18f831d029e2dbc1a1814f0d7a1abcb1982eb191a3f340988f6b2272005c73682888187058c35b8073063a1b0c006857307f605fc061813b863a4992061c13f207e40d485487cf252a04fc0618f2d02a6423a061c7112dca426a04fcb97024a2992009c3292c1e442c90890db1f321eac3d48087020206440718795247e1b5c3c5844b0c9a38ac15082fe801b0c74039816307f605fc006910700260c74039816307f605fc006901121e90166098815a80270c74039816307f605fc0069103220e004c14c829722160b8487d4013863a01cc0b183fb02fe00340098f4302a643d2009c31d00e6058c1fd817f001a42d4881813f063e0384009910b05c243ec11190f5263a343c0cd911080270c74039816307f605fc00690b500b204fc18f8323033243d409d81b51a1e4d6488884bf2d02116c17692a71f9a443487f844f167500360068163002604fc2a68073063e12fc9538d1d23ba476c04f90d2801b058c35b86c3002638fc72c856d129e1534039831d063e1af4357800d2d0212fc93e80c3254e56a41a1845b120e372c20f922b01fb0f843a340c39cb204fc25f845b25de030c0b790e1032e113c01e87f506f603f20b7c13f1cb212fc22d92ef01860a54039824f03261f3c3988739252a4ecc3fc803d02de078c1bd8faf02a6480a0f1c45107fe48d41208dff02d2229a0b7c7cf0e624cf40c9810302de078c22892351bfe005c01288e90262049485741e38f9e1cc49de929503260a54995837b01ba3ebc8138d4d083648841b98402818746fc866809f832e0a02006c1630d861adc009856d027e1534039824f001a104413c8285013e065406182a503c646fc14090cc854b45f4862828189ba113c9fa87ce83c704fc0e5884d0ee64f4c9ac81e30f9e03f679e815321ad030e8de917b21be072c82987ce813f484c907819709ba113c29487f326b21f3c86d400d82c6004c09f854d00e60034909819721b612fc3e792a70e72483c3fc803d89ba113c294400d82c61adc36180131c7e15b44a7803d2c76037414c81950552058c35b86c3002638fc2b6894f027e1534039814f02a612fc22d800d013e030c953961b21be3ea415d91a0813f43847d783892349003606e8299032a0aa47e6828903b25964953809f018642bc8df81850019030e04384dd089e030c99580571e79027e86f8c0f265500f614c813f204e407c0a7815300023f7478b87cf01c24a549958711089e115c318902520560a948034013807a004c80f81630ac2004c35b809f02b9004e01e8561010e058c09f80730026015c1978ff920ae104413c828505023dac8a39129223a44bc07e913d039600e471a81e2865f019408a81568027058c2b0803d0026045401e856102c61adc0ab8ff9013f35347dc8394802704fc039809f0f9e4a54009832f02a23c5c13c82851ef2072c7b2432f800209e41429079039641a2009c09f02060164043801302a2415a009cf1708220a147d48f6500263e7a01ec56102c601cc18e824f007a44ca04fd03502a23cf201ec5392c52158428d813f217e1f3c3989295267a1c64388803d02a23d544188fd1083644f421383bd228e498c8a2403da17e064c081809502be3a5c82b816f007a44f42808493013e10c421392528563036c7774191832a064c86d416b856204944e04163863a064429d81630d8e0c7c1a1816a854711449c1416b863a01cc0c8853b02fe14dc09681630d8e05ac18f86c30d7a1abc35b86c1049e0a8c2b9887901de03a4761832f096a0ca40928b9d257e26f225ac11f24f626ea197d03f206a42a47968001065e20c442a871a865f10b484d410588460412151c31d00e605fc096925d1d2e023407680d7025a4cb482b4191825a058c0b58073063e1b0c35b84b50ad215b444f80d50342064419780870546436c761805902061f3c2088279050a4a5490791bb22ee48340e5801285470c7c0b184b50d6e1b0c2b4856d113e03540d0807302d606441979681097e04b436382ed288a14ac91a90af030a409c2088279245246fc30482a28a5701cc36790b321ca061407f8ab720561cc42088279267a48b48e182fb1c910cbeb4084bf0d8e444488586cf222a51141764191825a064408f903e83231b0c35b856d113e5a0425f81a1032204b419781690562424c85782fb0d9e41e485982ed03c25962197c11f206a0cbc0b9c1032c6a05ca197c961215d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15fc2c0963f296a0b94051817f089e00c2210ca7f00b62a0c2be94891501104654283fb8bd228921bdc51f246d0a96343884110021adc11d823d9662154a10bc00d2dd2060c039952102760b1434c81251532124c0c88687284620e43ef8409272607b42c78aa500b62aa42be9489154d06462f48a1e8307131400684c92dd1058e17b9132807b36cc37040298a7612ea009c08d0511003618e8073001a0fec0bf813f0026153436186b7030600a429c86e1120e0e046ea894f1cb212ec25f83232d7611a46ff8d7926c2005c20f863f0ae216a42e083ad259e404403e828903da058c01e882f1e8a43f411188ba807b1d64080803d02723cfc7ef90cf219600dc1118185047900f639b8739252a4c343fc8711007a18c42b78f7a807b46a401e91a282c7462488290d523620a7410b40298306003435b95bd0026058c039831f032200a428d960f0f561ea43c48795247e4e5c61e8ac302d21042014c01302c60644194831f063a00341fd80290d6e56f40c180730d8615a44a784bf08b60dec152841102d242ec5f44411824a2f321bdc6b72b7a2b0c35b86c30ad212fc22d894f06520fec152c64504f30d24a0a93fe83232b145f58125030701cc00981830a3614e40c88ac519a614140b4827927ee2faa13cc787257a3992136c4c9150d090630c8bbe8323004c0b1800d03061adcade851b00e60ca4ada83490f561ea43a6923f259a09020c1c31d00e600341fd817f0d6e56f40098163063e1b0c3608569129e15b472c84bb097e49f422d819103060ca4ada83490f561eb43a6883b04824ffcac482a51c1909065e6911b14a1064624d813f120e372c6bc8017083e04c431f857100020eb42e0807d20823cbc81b82c1115a24820c1cac517d60b1416b878f0ea60902006c013001a01cc18f86c30d6e060c136837b04f2146c29c8191134213345634191882227dc0c889ce8823133466a82bb17d90dee1bd8539198509b60b18013030609b413d837b0a3629a21bdc31f0d861adc13c426d8026058c18f8073001a060c36186b704da146c13cc56d113e0684b408f0e84db0ca4ada826d099a263c06189c084db2f34528832902d2446c3a5923f0f2631d2120d11b19a5060e03986b70d5e1af4361831f08a214e428d8013030628446a98ac517d60904669418380e600340098163030609b415a95b504e7132c5d9426d939627cc4ce82c502d2593c961962483071adc6fe8183139627cc4d5899d140605a491241839136293cb0787ab0e9a047c88d8bca80270c74530831d0d6e1abc35e86c3063e060cade84510a7230cc18e8b930d260c7435b81832b7a1abc35e86c3001a59f425a8073063e114452c85d70d820dec139826d04f2004c208843d15e6276460384211bfa308430e886288231adcade86af0d7a1b0c25a812d2cfa10443828af313b25c4487482291e3911462b484110ad9004e03984510cde004a228c1830d8e0c7c18e853b0686003435b95bd2cfa0bb474885f313b210862658bfe86f701cc1bd8451095212fc29b93a50d6e0c7c0068183097e14dc29d95bd2cfa04b421081bb018e35e429544218d861adc2b98705084114ae18f86c30d82343c22044a980e64a9a228c1830d6e56f418e89d886f7060cb3e86b72b7a003418e831f0d861af4357837b08221c1409689d9084345d478e44119a1e5a0425f8893113d0dee36086930d6e060cade8073063a0c7c36185690ae614ec0dd80e901ea0a2493f81ed05b61e4452c86a7065f30ac30c8c0683070c7448b824f250a0cbc18e81830a721b0c35b837b0ae601cc35e86af0822055c21084510cda3e242be935488a31b0c18e80730d6e15cc21086c100b61ddc2cf8421a4ca1082208c37b030614e428d8537022a003436186b700e60c7435e86af0d82108420884510a560ecc2be8c8d095114ae25e8f89093612a689c805a88a300b400e8130882329642b9962908fe10442288b9315e61a9ca4587910bae177c16d8c2703da4f02228cc2b0c32301c7dc84c917fd10862108c2108a228f456d8b8d17ca14142f2861729151146a3b8af288432bd45cb8c2f1846185cb61432f863e0bdc197437b830614e41bd831d063e00a418f832f084206d417b444f8cda51c2210c1830a6e0dec06b4411982e30bc7218c0a880717dc44143ff813e0b6a0c1c37b0d861adc2b4894f1cb2060c25f437b865e0c7c36186b70a7638fc17b432f8d861adc197853b0ada5a04254432f8d6e1b0c18f832f001a227c29b8539063a01cc0bf86bd0d5e1b04127812d07fe12d481e837b1e4a015c2018573211a21e4071960301d203d4844800120f6065414c8035020a35b48454403863a0ffc25a812d0ac2412a1bdc12d063a12d41bd904a87ff26442668a6286f71b0c35e86af0d8203bc43c432f863a0c7c36183fb06f6016419796810a6e035a02cc015003e017c02c438982b20574024813086f71b0c35b81b50ae603cc0ae432f85ce0d0c52d890685030cac9ee41e3ac023e220b1c1630d861adc2b68569063e1af435781e3113e068425f96811e1e59f41bf83e1123a34920f1c6b72b7a0c7c18e8073001a310c127828103c60cbc93a8ba721725932197c4c917de2e6415dc169024a3172140c31f063a01cc0b18c430d6e517414042a587c2167a140c6b70d8615a436084bf24fa0f842cf8280850b) (ReplayFast.packedGroup 6 0x48e035803d024601cc006952129c904e60ac83890056126c085863b2c21048e006831f024604e461b831f001a046c01e806b0f42312433c82c5063e4f742ef8af68273048c006803d023601ac03993f70f22210c09c813b02d231ac3d08cb705fe2c1a09dc03d00d6046c9fb87911086048c0068a7d0f422a9c17f8a1e827300f4035811b27ee1e1c3c992bd058a003403986b7060258b4191816302762abc37095210271058e0068073197504ee01e806b02364fdc3c382c50f1e1d4c95e81230d321414960818d012a04ec2148d7e827700f4035811b27ee1e1c3c982c506020c8cb1692bd001a01cc35b816302764b220b1c6c30d8218dc6a385d707ea55cc9ee4123807a046c162806b001a01cc18f86b70246311c5528cb50a0a05a49fb8787257a1e4c180962d0646336c09dc6e10273146c73241238246185c0068ce2824700f408d806b001a01cca90949c82370c740068c1900e60c740068c0d007a01aca724119829605240c4818f0ab2038c01c8853085e1c5a082c61d180d00f6035800d00e60c7418f86b72a7a293c0828b8f170e00f45c6410f8dc2200428d92d0807b131407f87ff25a237c43f2851b172e1ecc01e4105801a2f540398bcb00d6293c88d874f0fc203fe2628870818703bc236406b801a01cc08d953d063e04ec34c86c30d8201ac20f88ed11c623a444684c502d20a94082406b801a046c33e831f0186280403581bf0cfa0c7c0b1406b81860c7403980ff001a19f408d8a01063e04ec091953d0d861adc360811900d6526a07fc181022200b4087406b82d204fc87a90b502a603fc09c8f43252a00dc388849300d607145cf8b9909fe17a40e68ba8838b05a441481c5175e2f642f481cc838b05a434c81c500da17a40e68104838b038c1568d4080d700dc56e8ae11cfa01ac0718d408247046c006867d140201cca9e813b063e28fc5208a47148a0dec52983fb05490466a9e8b9d178a2eb456f85e910520a945e74105a8461a1c41c874d0fbe1fac2048d7f16d610941fa8bc31faa025421f40c3822a003418f80c300be07140ab932c8187046c03980c3020a05ac5224105801a046c061810500e654f409d867d063e4f5c08c89bd131e0dec42282a5134a38242ef87a1138d046608d867d001a030c08293d700e654f409d831f023e28fc1bd834714a5041615b89c281870034039811b2a7a0c7c09d86b7020a046406184c5148e2b8425184ab02d2048c17f8bd30f4238245e8952717c9048e41c883f0f2a1fac40984e30a3612fc37086dd07360eb4191862b17a60c0433c85df0cae16d208cc4c51789030e2628b9f148e2b845ec83290186146c25f83ad17a6177c13c4105863e003408d813b00e604145cf8a47178a04644148c08820b046c09d8073063e0e2c0828b9d10522f3a082c31f0276046c0828a3f175205a46c78b6a820b01cc09d811b001a54f4127837b14a623f4573812302d21044343823b107221044218325064e1d343f588010f66062c6bf8559069603740824411823617942ef8bdf0f422f8a1c5c38b001a01cc08d953d063e2e7456f82a51c12177c3d08bc687170034039811b2a7a0c7c08c8a3f068f0a9408d8a151c12177c3d08a4a823312040068073023654f409d831d0d6e1b04091811902d207342eb8e092c621e84b0f9333027e0ed41a080d702fe036403b90b51a123d0a0e6c4930d32508c34388390f2a1fac2718d7f0a361b8419183030c0a2f92087c10f02fe03540d384c1034a4a8c1d9411b863e01cc08d812514d6124c1a3813b058a1b040e681ed0b4e175c02d857d14e6522453841cd863e01cc08d8125001a45341a385892a7604ec33e93e30f22210c3438685082219e40e68a70868f046c09d800d063e45340929219143217940f995fe8237049408d42ff8cf2177c341423d8be24f0210bc32904f1046e006811b1555049e3fe87ab047a0d2208dc4c50cfa003408d8126830745c48e4821d2329049e18f81bf02c5046e512811b0306049c35b832321ce1b8408a82170bae177c20f8547063e0b940ab8d0f2b2a2aea172c05f00ee035a10bc4c50a0e0a92093ca2500e62a7c2628507023604ec162867d024e4e4c2f285df1576073636092a9242d049e2498127098a141c0c1811b076a04ec162824f03e6073410b822b2d8e0d1c3d587b10f2a1f7c3f5880105fe1024270855108563d4430286230f75085e24984c50a0e1a643439423107221043ca87df0fd6200417f840909c215442158605088a02a20e6c51b03da131428386c1097e49f41d682a50bae177c2d08ab0830700340c181cd098a2aba0e6c4c50cee04ec1948073001a548408d82c5143e405c55281cd27fe177c3d08aa6839b1a6441c88370f2a200c91f82ff0da6180c5544183827600340c18829155d060e09d807303060dec562418390522a8a08dc13b058a00340398183042e049408d8829150e2a8c24981cd15720b942f48a2885cb124c9c981ed00b615f497f9489157907362f18707222d046e092811b00e62a7a08dc125112e049c08d818300e6003408a952102760b1434c867d092610443439393284620e40f687950fbe36d4204858f08420e2c1c781cd05ca485c228c57d00b5073634381ed1072093c33c9489106615d40e6805b11421be437e42e580e60c7436186c1114a2ac4547805b0cd6)) (q (ReplayFast.packedGroup 6 0x2c949b58b2504122604030805f018e0afc44185d711aa259ca2388f48413018402f80c7057e2c9410484030dde4f2433a888d0d8a0d74306488d80c2017c06382bf1106175c00f801509fa144c28b8131111a4cb447a889703de236caab8b611e51082606382bf0806007c00a8021040608240db812911364cb444b489b91ea07bc46a489780c2017c82f8f1f0446418a104c0c7057e008400a820304121b0405284030dde0da444b82ef08060344030805f003e0054094833302f63c74822821f1fd1225e08a932d111b4cbc201420980c2017c00a802126d6082466f4855a0d63c8c10f906290a71464362440390a6100c465805f111a3d9442a937d1f0d223644688cb04464df444d488d8806232c030939922a2507442a91868e3f3cd410e8f328807100c38f888c90a7008449a8015040e214c20188a1105d223649a8853112e100c4178021114e229444648a7a6fa232c030805f0c1922966b588a18bea0bda44dc8971196018444d814522ca087c8c3489b80c2430c10f90c6912f100c43f48958bea59f2449d3410e16496a447c53125e9223602f8879a2ea3cc40a18f1c8807100c465485580c2017c114821d1ee1100e0108015105e21e4103885505e6031c030805f0582100a43cc82f05e6260442a896f1256232c03082ff1072210c3c487b311ea21e40f693ab05a921e6465892b111a0aac46a887900b5223649588cb28520bfa429c853126921e633588c490ab24d442a85f126c9215641782f3119623d44bb89672d862602429c06300be0fba426c6e70dbd212e48f8fd0908b18746f648338c3a15dc947482f80c6018496784bc816f04fc02f801f002a04bc05b47ff84523dc2187c671061e5a9a3fbc31b066a560c48947f5a9960b5c32986591be91f562c081d90b411eeea2082888f43012403e4773959a2cb23b4cff7030a41523acc08f28a11d0635886bb0ad11cde38b8ea28e631bbc2b647178e2e577463f85e916311c5e64496ad164d1c1e21a8dfa8dfb0034149406783b24bcc37e838b00cd1bf60ec804b082201f4062907300be178a37cc627051d191689f842d1ff518de5c182ab18c118c618e83108c47106c20945e3897a3e24333866f0b29172e1558b808adf0dc42b74595ab5245622b7c05d08aa4e822accf892d29151634e8671093b127c24e80308a5712fc24b854a88234bcc0ec84110b861724b4a441188220e2c295441180964bcc0ec8411040d14ae97981d90b965a5227fc62903c9138655f8619152512d662995d718bd12a6b1c84bc891b012c103410d821a44e2242c573034615a2225c6e7161d10be89c85a48857013c103442999d2341c7cd8bea847f073c14e823e884b143c09293e6884351f467144118be2449a1fdc179093e044a1c5cdc70b8a00bc10d438981224a02185c1a50616233a1bdc0c901aa1232020c57703e601021a3c31b0621078e0f1927c864f13245a64301aa1a2b9c0f881f3166d0ade15a899d024a272a156c44b16850a96b8d800084f31b7c8a986e0839b4a5c3e741c59aa2341a0c0c485289a59ba0b1d4070465048eaa5850b1bad046e286839329b211da08cc61f0c3a2d6a054c1f3271e176caa640738a6a44ea020c5db0b29003601e80411586003401e80730082058c091831d0152306caa18cbd02d21adc092964f0f0e1e3c95e87930ea6046a054c03d00e6010466880a902d200f402092828153048c0928163001a00f403980412a860c7435b8d7b0e9e1d2c3aa8753256a1f8495e87930f620d2419181190d2e20645b586a70a3602a4370928c81532ba40548da48233593c60a40418d6e0c7c18e8073001a048c0b186c3030207140e6824f2a421b0415d81250926046434b82790f1e1e443c487530fc61a9c3d5818f1af621c4259834b012a03742618041086249c4345809d1d5e1c6c9ac87cf054a06fc0a781531e350a96152902d02a23cc2152c12d13a63c74382844084f3049416d95bd037e04b44d381f313aa37f4a2189d082331a5c08e88152b2e131c3f287df0e821d543c887fd02321f520e6c6b72b7a048c0c0800d063e06fc096899d098e57ea0e2c073153e0604039800d0d6e048c18f95bd031b04940df812d031906462619056831b415c26389f2830301cc006831d024632ec60c82bb1555058e0b18073063e310a0b1c31f02460c745fa82bb14e9048e35b831d024600340398a4f17262f545e595bd139604ee26392be824700f45f440a9892621c440c8d7f0966130c28e8605084a163c02280a882375994b16954b064633ac65e8bb5177901ae2689540807b003418f806b007a046c091813b02c629b40c68a1882c704ec091803d023601ac0b184cf03024e320c6d273247506062f4831f15f1058e09d8123023600f4035800d00e60c7c620816902c617a457b4163988254ec1da867d02c630ec16286b727ee06043c3864b257a1e4c2718b310601060696593f682c71efc628413b824600f408d82c50d3201ac00680730d6e4fdc3c392bd0f2604ec0b181810f7e4f74325832b0a0a05a496083011b4a138c27383230a3618143708ce483031adc039806b007a046c091813b02c600342f48b1482c74fdc3c487ab0f22210c3c788010ea6133c3fb954b06924b44191851b0dc2354a09dc03d00d6046c9fb87911086048c00680732a4253940c884c90d0d) (q (ReplayFast.packedGroup 6 0x53ac51245dd8bba2bf42ef8c828bbb17a42ee8b2094c7179453183ed14d929de025933f00ce4c8c2e843ed8afa175c1d6935f07da168a536ca6d0bca175c539c57d2d2529b65368a6b0cfa27a40f695890bca15f4538c5d70b3e5bfc30a8c7b14e6318a536c5e50bae29b42f2857d0bae29c432085d094e717a44e94a7194d6107c53485e50afa56240f686250d82185433e8ff514e231f4464869305be0b841888a8b248e2fea538c5e50c4a562433a81ed0c2a29c47dd8c8f18f529c6ac485e50c4a185416182c92c562a2c9594a6d87623a1c25f4a6b8bae563c2f24a6994ce1792531c5d70bca29a4531956709164c8cacc4a6988b6117c8934a678afa29962eb859e94c7175c243857d2dfd152e0d4854a94b7107c2eb88ed0b3d29662628b5694a3539c1474a478cda291a061c15b018605620f1c57f03c5292e46280310b2a126c0588112948f58443ea82e89483032c06a81c092330d0448c4a3d8c320ff4a7a4a1f80ce0fba07dc1251b9902b605680fa93f313144fc49f7859227da50cc5130d8927de77f82ec92cf1a644b349df965e3e6c5b449dbac72258a4eac15902ba0124a5649d38a0e143457f49d18192032c2a549cf8592104619995c91c250de61bc804287db10441f649c38676035a4d0c00d05212586145842b051d248628795148bcb19f42f285d88887047c22145e592c21794490867d0e2e26ec5948677134226ac26689cf1c19173e25f8f89092e58e48da85ce924319f44b085e5144a270c58a4389910a0e2406b47c98f9224824a3c9470da5273e0908685296e49bc41c858d0cb24fba4e3d2f708d64fb24e1cf9b1c19258633e89610bb127060da890492c319f438b8961075a249c4dd89a7140633d4660867728d22ad24ddc3ad0a7212fa4d3c53129c1268638b8927883e175c1d684bf0a7614dc06b888500ee5652134c62104d105be282816e92431b9c49388851241264616682e8931f4f8c70a9324931318e406b4923866e248a4c0c329248125deaa5874f0ea61cf43d8814b045e0d2a4b7c6930d2a33c24b3c695183d25864b3896119b1259e283850f1549258633e84c5242d04ae084812a92bb133472849558a2e15ca49ac6ef252502ee16481a701760bb2498c33506364bdc3d18e129257142ca0549278a7e38fa273d31909cd248e17787a692435b4c06b491f8d6e1b7a48ec0cb01aa06ea213c54701ad108e213891d0846107480c491da3ce10b480d4427a03a47e421391e8923314fc370444b889655520eac1d50515245e38b8ef4871306e42b940ab81d602aa00ac01507111d6600a87588bc700542f14545802a151224ec01509391fde00a87f6889700542254595802a1652489c0151f0909e600a8278919300544644359802a0d623d3c0150f4d16fe00a85be8487005412146c9802a1b222c1c0150b05241600a8e7092030054afc48f5802a5bba476c0151b8523a600a96cc91c70054b5d48db802a562a15cc0150571235600a964a919f005498548cb802a403a23dc01508f5231600a95ec88f3005423c48b9802a560245ac0152b0922be00a92ee915300549dd48a7802a39b2452c0151ce9228e00a8d7882cf00540b348a1802a31ca0b8c01502e1035e00a80d6910b00549224031802a00c240ac15f02450d7644286e506ba31fc63c8bb30506018c43f88149137145c094c0150a7204a244bc39313bd22164428c88911b14548a04885910a0d761fb835c9113241c29c86e70702117c2444885950a31e47cd8bb290ff185c64244f78a6a5a24af284f690ef143c2868a7a90df04749c5435d90b20d7219cd23d0671219e69984f690c318a494e48458a864bda417c6291c050ce628983388c1b14341c988450c92192c94488608aaf140424981211df65492201c3232cc90ce600a833886bb2ffc6378bb306b70aec5424283ab7a279a104c4c5284504a6225890681a319e4a0540638d26018c64540c798d23202031c85900c502de29a8e2480c71a5c63740618a8652c202fc62524ed016610c85d0802b005402c840305e2507a02cc5570029008632386511d550056465801500420bbc201401590fe23d4094805f00b2005427e895d098e0484a728919104e255202fc129228622e403140598806018444d4021816e04a400a84fd12ba01644378885098a53a4433401f843a348a00ace590252100c9e480d1018e018400f8015050606f4095932d06ba22e43749375066e00840bd82ed00be198c68b835b0c2a0afc104886d105e18347f4435d88064d5c45c42838806018417792cf1189018e03194e080430054010835d0405082620193c900c20a0c3628663284a082202fc06100be225c43b8f21043a3c8a43bc21f045241aa417c8af11465b0c4444129825222a21aec403063e4f2400a80211ac621da104c0610cc60ba2094c82f08060bbc43f8209105e100c177835d002a007c0949329111a225c1af9042911b005420182ef003e04a49e480c700c2017c44688a1014e18a494d8d11043e360a450c403003e0344030860d02f6226e164833305d9183600a840305de007c094806100be0084a76824d0c1a0a22446c403063e031c030805f002a1afc28b80a7052618361af9045043e3c721aec015105e100c1778209279200846b182070c4e4a6c27e887f130223d426694e88413031c030805f057e) (ReplayFast.packedGroup 6 0x1ffe3ff88c11eca088c8b247ffa30e1ffc8a84c0ba29e400c12b9182981311049d24c0784d64aaa01bc037006a0002600cebf1f4d1d0e3b18735076e1d0a5aac0f301010e1e3368386946351fc6454a2f8a1e14045504867a3ee466c2d7920a8a6b1dac11944f789ee14442818a3089ef28bc2828b54816f24642898c010a6a02dc4338465082613dc016817a980b143c2808a4498030cf40394bf585922dac4624bf18cf219dc1fd433182d20cc2327c683107220ec403864e97df02445f6c08d1dc12f661ca82928cab19542594bd3871e018a5e8c091011a0a422bccdef0af236141509592979f19f42fd4bc78c362cca5cac69517292f1634a94c2978318949df96bc977b2f5c5be4bb58c4a3ef25d7c95f1b2622aa5d6c2b720952e9e111912a90fb088c43e4b9f8a16508a5cdc69528452d1e30d8b46973354b440144278a92109a5cac61b27212e3e0af954a971b09149a74175804a05d20f1c57d03c502ee19d80ba8c1b131430644758c8e11d25c3c5f12b312dee2f892e080b3161402c4b6f81e231b25b5c51520652da607b8d1892331b9c48c47a3861a1e8a5b0c297190d2d6e34c8e528c1f1a5430748cfae06233a1e2c46907890ab614d82ac88eb1a8423a4b5787b6262a47ad04711e92d4e07b9674969f1a649234327864e2d4a46dd58311b5008600780212845275e4eb942294bf003ca054a0da1de2ad24aec6510d2a2b044ae8a0c867f0cfc7b986e093af003c34c86470ca21a5452f895d13ad2d36007942294c71a6434a8a631aee297c04b8c0491ab33342a388d496970cd46d04443888655425a1c4c519712cf635986b705152cee4bc8def12d12cbea198be4965b1bbca0b4b25892e14c4a7d4b0f8dde06dc7dc49bb88fa26ec1424b078a1e14345214b058a222ad257fc6b51b412bd6283850f15552ba62628bd495cf335c56fcf9b156521f614b887c95bb13145e84adba9ba335a0bac31d005a006445a817501ad2b362499086956f53141f74aaf899a2822551c695098a33921fdc4c519c10b4616883fa9437286c30c8a2293f313344fc4a998a1e143454b4a8d8a1e14345464a938a1e2aba528ca5105152a1e28781252a1d29f6074828e94ef29dc5a58619169d29de30d862118c929c628885051925133e26a84cf13fd29b607694e694d719d43128e6a94d31a6434a8c2a82cb344c29c816511a9299e642861b16a12996287850d152512b632884ac94c71a6434a8b3c943f287c9af4a29857206e418f83688bcb09045f245df806223b4ad4400f801e177cac38ae28bbf179400795888bbb241c240863e801f28a42ee800f09020a145148a9914da177c53e4a298bba17962f285d7130315f41d6935f0432563cb4a83ee924f33dc30c8ca69193126cb1e45dd8bba107c00785e50bae15f42cf86bf119204a4a4a48c98bca175c2be859f2dfe003c35f88890bca175c2be958f03da29c2416cb9317d626045d246d58592385a33fc627253517a669e94c5134d0fb6505861b136d071e34986951a0505c65df8be507fa2f2a007ca630bca003c2ef817117c233f434981c70c2a189c5bc81ef07d9071e2ee85df0bca175c9278cc50926071c65385e90a36495467b45e98bae122693e859e87db109455d41c788fe3d8c95383e882e3003c2f48a630bca05c45348627038e0fb45d941c78bd2298c2f281c707db175c1d683ed224e11f432041c793ce322c5a884cd024254da0b8c00f0bd2298c2f28927249e31bc2498a670d661afc3128c8518ce495428d96d10911003e5358ae3001e26ac26681210c7a16c409690b2807b39342d1400f954629ac57181c702e2179459185810afe199433585dd14c619d420f85d71f1249f4b08924f254e146c1778f6315f259dc01e8a771f92003c089403d883e20b4489803d150d05c60e38a6b0bba298c5518ae30bca19d420f85d71f76299430a86ab0d661afc36086250c4e05c4646867111922be455b86d5035e28a40be867f255a2ca42d8953315e51b5653181570ada019c36a4ab782a2053c1f784b70ad9299653285e48dab0bb428d86d482e31b0435f86b305de06dc49a83670ada05c42b941c78bca175c9b481c6950f2c8cb3b811502122adc18986d586462a1c33f8b2915121b520e3ca6b0bba298c55185e50cea175c56d86ab0d661afc56685a30cd63e245658a7702a6071c2b94acd94d62b8c5518adb0d821aac56685e50cea107c08a8add0cd649f44768acb0a3604241778e8b156e2be256ec5e50bae168a56dc5e50bae169a007c15f001e2c32566ca630bba493c2eb85e50cea006c03a96110b46169c177866b24fa1b0457c802914ee146c08a80091d162ade594925915e52a8e53585dd14c6179433a841f0bae19bc334866d05960b34b0f86150c4e168cb4a92e7122629dc55b89aa94ef0fcc25d856102ad29ae2f285d70afa29ac5518acd14ee576a566caa3124e298a551caa32b125a1c5124ab79652289434986772aa128a65149687155f143450d4a29a84e36bc5828ad9209a28a2551c4c915f92a6654c84c516292a662ef8a8f898a337253ed6871575298e5318a6d0bbe337455d8f9b17c129b653e8a6c950f2ca42d89240950723141744a5b805a0074973862714b52a0633c8cfc94fb29f42ef850719b929fe33c8b7a94fb141c58a4a7ba4722b52536cb1515c6)))) (q (q (ReplayFast.packedGroup 6 0x13f401f8367001e333c0fd40fb8592148c70940ab807e003c0558333066e58acaab8a65261236a4325867908c62f8c07d8abc815707f4055803f001e0d9caab838926261d6c2f884df0c7e4fb4b1581b887130c6cb868e1329da091c01586ef09be521cb5f838886cf1bbc17781b706ce1b0411e84f683fb00fc0fe8463066e1bbc6d041fd8dde003c0fe8627063e1e041458293288235343b387ff10da13f4474495d80b6160412648e9ac5606e42f28a1b024a182a3c1ca6503724c244ae41fd801e17a466795570371037617781b7027100fe33e803f01ba0cdc9f681fd13d20bbc193d2d905d658e4b2c84bc83fb5c5406ec67d03fa00fc0078a770f0600fca4a80dd181e0c9a3c0c6ef0c4e0c7c149833306ca34cc1b443278cfa00fc4e787811516525c4f48a01064e2fec17782c503c63b24191820b0b491e0601f8a77001e1e043c1c9eb2916132443b47818dde0bbc56c81b70d8627542b9460b9aee179206ec2ef02b900fe06e857d00b600fa0fdd4230bca35e4a8a899c807f00fc06e860b1a5e02ac9f6857d139e4c4c00785891d4a0afc47480f10f0204b43ad83c50b860adc678906920f23cb485490712142095c1e181fa8f031a6c33a82ef124605543608a13085d182e4e7962b2aae003c0dc415d836e182c617815c8ec30bbc4ba40dd8cfa07f406e475b825a47048bf90292162095c51544f786ce1b042d285a71c52002a1b6d5b327d907e61ab82ea81bb555c01f80dd0156003c33e85fb14c606e6532942281bb19f470982470b02332201fc0dd0afa016c06e803f03720cdc9f6820b1af64f020dcc9cf2aae003cb158c6b139e00fc377834509ee1b049898ad906da04b40dc403f81ba273c1a282ef03f21ba419b931327721b041b48761007d07e617789cf2aae07e454589d683f303744e784f70d7e563c989875b0dde0bbc09683450ae647ec38281f88eb7273c98982ef025a0d140dcc761037202040fc41eb859607aa27bd3b901b90ace199824c81bb19f406e81fd8c4e52ba0e5d62b2aae4c245408da881bb19f427b888f151603742fd81cb2aae003c35986c104160db419b93130ec258ac003930914fe36a20e5ca470b410376007867d05de04b42fd82b7216100fe096800f0b123ff4515800120d241e4841803f03960a5406e82b30f061e043ad93b303fa4e349ea488f939e384c12283330a4f0b2499944f78cfa2f3c3608ad9025a149c4478c11199219d435586270cd65a9c2fd86bf0c2a1bbcb8a8ad7001e001c27b45278d822b6431386ef06665c341b48761037217ec04080530a4e16fa27bc4f71411223e289888e979f2f3c2d34ad985de24d21b1c1b705de0d8a305c1b702b107e60078ffd1456420c796906920f2038411481f90c161efc56c4da585de056a6c7c2ef2db935ee2e182ea87b70f6c96f4621a7fe522c41c8b2b162e18843c484cd2c9e581c4c64acd9962547c6818acd19a535e60928d77a5f250bc3404d718992522c5db4d6d8a863baa6b5c1251e512e7e2628b9e9abf03c41494d55a2e23e4c11491c89aa7189c1494d418dd20cd41b492992d96228a699c6270cea1d5c18f81b103720d5402d8d550cda0c4a678c12d056e000249cc93919e132b640193090d2a32b25c4cfef13390ac65c482b09a331b0c1494d1789fa1b345454d098992018a678c4fd025133ae3239412895b12b440141d59d220752672c4cd1421338674895a493d7132426689ea888713342214a77899229da664c5fb0b45330e3778a18971713242044b3facce2e2a58bd627167d172e2e58b26935b2c5c26389ac93f727eca114cbd88f2110260bcc17164532e661d84c509090fc603b83f08a8b23b42a24cb78b7a3e224fdc0d113f50fc623c83f0996b024404680c51dcd275e00789d6994b0d0406b4a6d94da34741474b138f8610041474ad78ec247ec2b94a278efe12ea04bca271606025c56b4a21944226a47a68b128b97172c62f4ca1862e05f264ec6b30b490a369a4828d0dc1321e6438b18942f1a6c50b4c9786a63682648c4cd28f520ce1c98832990f1874580462195aa18845804485890a3362640c49729713106680861719e506ae06b8427068206aa4abc2a9299d250e44283ea818f310406348b1872632ba11bc97d1162246c46e8943046e255a63bcff3209d30b634c8695185906960bf81a5034e1b8263accd90c3a3272639c2a520c131ae545942298d30344a458aae98cb14042868c9098c71924a5d4a09a612208c6d487e10cf233245048fe5157931768e784ab20f930ee61d8b80912f225c4f144858c3e2db20ddc485037615ca1c3c66f070d314632492e49893032c3214c478d265682620c38f0722329261ec9ef0c3a280a5b5c37d0981286634e8a1895471a4c551486b96d61454435803093cb2794507411982322dcc3108ca29877187c6794c3789160fa2619ca17051130be024926898470dfc25e45378a6e15aa604c6ad0d3a1aac60480789837023475e8093018a033c3eb843887b7069c25f43d798360f6c1ee83d107ae3e72600d60b1d7e489c6004c1f9ece398484b4c1d9e3e08747904c1b87b6306c1e983cb1f59306e7d083d9243d305e30b8b18982b2c542388b00981f078c02d43db87b6303c1e683cf1f61303e7d583d5245d28c65188c84918346540a290c887b7488c90e83db1f3d) (q (ReplayFast.packedGroup 6 0xe8e1b184750356003c01083a30fa344dc3c143a39522185c46495268357003c52188e517862f943e88919016e1a5430b8bab088626fc68985390902289c4e083a3035511d61b1800f11b21a9423a8b0691b34ffc41c87df0f12522c30b8be50b1e2a42464ca5714861a64327c6210956508a2c7c12505b6163ca63428d8d6a0a321b1c64f06c62a4a461c64b0a9a1b9c05b832b07fa53e492a464f8c3a003c1c9864f0c92191c77148bba49a2eea130c261031d05763c08bda81bb06dc06e89d502ba2cb43618934912f35341f5488993da0e3c4f147a38722225a3c1c1250c433ca4323865327b9161601688c883d716140f54249816209222f8c5012b9516ee34a8a3c8b23031451444e78be2287a269c50509cd0c3e9ef830e895b24c4a76413d81c204f220bc00f082e0084310831f09a6321c25689d30b761e8c3e68783104a502ca118f291016192425585908f9b271c97b93ed066e0c7c374869b2e160b24a7680bb1246351415c8d412b660a4c35c825905d91e8e97b851b15c2285445d8f4d124626922ddd2f70a36230c4918a2089a7008426991372d86105c31084ad063e4bdc28d8bd511f2293c4918f4d1395134e20b8621063e0084b8a8c990b761e8c3e68647284625ac66c892309a6280a3e6c96728151e8e63a92f70a3625ac55a89231e9a30f22ddc9c725ee4fb419b831f0dd21a6cb858e13059253b405d8923057200546a28d4106d256cc07782930d7216ec12c88828f071a6457947818c3a2efa340c4c91af118860108621095a046434096c30eb7511c56a4681aa5a2b8c08c8b3303e20e0a310c417004212b43108b190042046464c8bdb18422d3c0f78b728c434bdc18d970d1c2653b449187a313f204b44cc8d98895b5c5420bc00f0c4212b420b86812d862ca2340c61d19611886256802119e914de010913689ef2b6c56f8f9b29b512b620b8021226e11d46518b050cee1a4c89b940a88eb5b0c549948a882f2fac010867d1c1a2f949ff8839177e5bf4527438388ea318ca054363adf22c1a014cbe503e62c7a010c02908a20082136cc1515f906e6a6293e4807f1434264838f007d0086014857d0b4a1afc3598463001e555c010826d11125252010c1b900422a2c1c1426d84da17a4a4a426daaae34240fd864d0cee2a6413690391ae100860dc802109fa22220dcc537037217a45454285893650320e5c33d1b4104e6164833d063a0bb46708e5c807f00fc41c86810c8e3ada01fc7df095900a60e58029007e1a6c006862710b2146443685a50cda160493e821b0db20bb201fc139005219f401f81cb15462a2c5f8800f001a1a0ca0584c5107e204c3788627050a146443686650b490a164938627092e12f41cd85a50aea10842da4029850a00fc0e5862706c61694335866d0b02086c014834305d90d8e0e585e9001a189c00785a524fa27dc28d8323279e0d8c49386790d0620e43f58acc8273072c0068627001e19d409c8d1709ee105a305c33d13ed04e627b860b151604e227bc6a509ed182e53280218bd2008229bca890041072e0e5800f10b20a145459557082e2d0c545940b0cf2542c2628d6b154d105e42c8020850b1b9c14285391caa12fa1c1d42300421a6434a854317ca53248ad945280430084a1186970d2a2a745e441cb801e0e0caab81ca8707003caab838287130ca461343838bd20d8e66781fb0cee19e454c8abd1ad62f8a0fdca89281506e698494230c8e194c34a8be703722a1c56041cb9516072c5f88aa32815072eaab8139870604e20dcc681107236a45e98cac827336a4984869517ce35e456040d1923a14da055c21905d900fe01f80ab01a22e1c1d687d9097d02ae09c80d1066e0ccc055800f03f6072c34386770cf232a441c8abd2dfa33e209cc0d1007e06e41ab83530271072e545860a8373034419981cb037108f6335866511b106e60688337015606e45f88a8b066658ac0078a59281506e606883330156003c0dc81cb8c4e0c7c4ae828a83730cdc5458333039503ee34193ff1501034601f846306ce02ac06881b915462a2c007823d01f60d8a11ec0ab1b1d06e617782eb25b2086a068c0ab151600fc06881b90afa17c411e94750c2a273c4eb41b983720db69f6820b938e18fa0dcc0d10156003c0dc8a8b0bca5a1c3e641b98f06191c0dc40d1807e0bbc06883670afa17c411e94750d82082c752892286cf4fb437495b281a302ac545803f001e03442f8823d1dee1854a1140d181562a2c00783670396189c068436785de03ee7098e9105d5034617796330b4902ae01f846301a20ccc19b80ab001e03ec0fdd62b03f6299463440fb81ba00fa068c0d108c600fa068c6ef06da00fc0558367001e19d40688627063e330c5328ccf01f60d8e63481fb8bca133415b832f0f7e2842068c03f015607ec1b3800f07122994b15955701a107eeb8a8363007e02ac377800f0cea07ec313831f05260da46618d4d082e33942d28a6500f24ffc2ba8567107e0fac409839b291619dc49384cd0b7216d44d58a0b0c02368a0fdc0ab06c6555c0078a6503f5034631080d1155d07eea458ce4815702ac313803f047a003c0fd8333066e58ac3ad8679124e06e23adca650c1758ac6d484f78bca182c0fec12509c107ee01f80ab0c4e08f43778da101560c7c37786270cea330c20b807910da) (ReplayFast.packedGroup 6 0x78e6d88db680c7018c54240c38cea177a031cbb305e2030c64481e3007e07b443b8063050621fe353951728150a0e0f18c670c3232120f1c0c3191224dc0f18c7f024a3e6c63c851705e204a464593ff10721e2414182da85e3030c0078c88850707b45e041e390fe030c644858906ba322c007806303c631e433b940b0a0a493c63741e380c6030c2c4835d1912322c007867710fe24aa061c0c318fe018c5d98afd03e621fc2128a848187030c19182f113ce078c1418c8b05ce0bd41648c3906522ffa061c28319160bc44f381e32b7a0bd4ab68c3915fa320c518867b0f16216c42f87890f662f5c5a88a1f1766086c0619507022a4fdc5ff4a318a360a0c64586b50dd631e428f92f518dd0bc65d9828319160bc45ff8a6718f21a3461c8acb06460d243d4923f15ae15f46418a311cf52b2e1788bff03c625ca533c1e3283d0bc60f1941f058a018c63c82f11872048426385072a1e3a149fb92c118de1e3c3c8875314ce2a145a8882f031e10c463342f185062b320f1c28319162ecc17882f31872279c0f18acb17fd078e0f1857d05e6279c5d98add15ae31e256ecadb03c50d6e0f7950083c70bc461c82f313ce2bf45d981e316a20aac0f78abd1509078e3138c830506322c339800d03c631e4375835b14322ffc637869f1502319c2dd8c8483c70a0c6458c830cf60bc461c82f313ce2ecc518953317fe078c56bc2c90506322c3398fbb18de048453fc4c713d1299e12780630a0e299c353428385062eca3fbd4650c7d0a0e56b8bff0fee30e41fb82828fef0bc43fb42838dca0a0c63c8a7f023a2a1253fc6e515ae2ffc57e8add05b61e3c3c487530f5629fc4dd8b8f15092b7619e835d03da07bc5a884511b41049e2838121098e049c560c7890fbe2b0256dc5ef2cf92b5e56789e7150a0d6c63c850b0dca131c09d8c6f1766593c3c48845024e30e21add41f06b60bc461c4acd9596322a1adcbb3159a322c950835b18dd2b365d9944913ce2b2e194886f15092b1e3ef878921de163e287858e95830b5c32c9524957b0474a80834a923f557c19e891e9443288462940ab8cde02aa55ccb6305562c32557c20103fe00c218cc8b906310a8604482a10add2a8e14b821d27d51ee61db871b0f724e7c1b8809b073216a479c44618d661182110c221012d2a762eb967c842707245b0821d0425274625e84bf092e274254cd12505252a5e2f7947495271a7c7d1821917192a460a28f5690a312dc4284a8d801e513a543c3d71a4a30022ddc5030b752a0633a8a468e6314c42898730942712dc945441d883a57446e944459426393220ec445083a211a4d8ca81150e26c2545c1a1034652c221dc14708760514817487990f2585a543c2ab136d2a0615589dc94ff4e145a84a7dac8a04dc1454a7781021c14077968e94c71f0c6af808094b30204079967094af57d4a464a478c4a4922521c45f2aa910662358418947b463c22991969453003c41e497b91f625f4b0488dc9283250430c897a94432c641558b7293af311c4eb41eb848a07aa217c42f1441268e4d18ac6943f0034165963103fe189c2f781d505d1030eb0882c9001a43b41ca80c3143d1da63b490f29447228c1494a218186169250fc6272c89282633a866b0cca15fc5044a1bac6200c410096bc942b189c00d820101463f1a504c8c515952806313858103fe16924f6ca7d14a1225e2348896905f1a7428a882e93d327a46f849eb825a42a24f4d2c710e109a65c08ac304d232ba11cc23901ad278e166946e93b733ec6838cd1195e16ec68049d79a0a2e1467f857b0c1d275617592d905ce086c2e1961e929b013c4a649d3968e3162132cbf704ca316a4e0c5d90bee459a4dfc15f13770c74ab049af857a1c5c2fe9166934b175c2ec85cf0e2d100e0af8402934730d45ad8cd49333049451c43af8c3e0eba4bac1f3297925ae1558b3283e307c49b38ad483e307c40fa8ae292bb19cc4ed82ea854b0004152825b20e924d649a89a303e626ba419c50d106505d64e18174875f1a4c1d7493583ea56ea193d3ed066e0c9a464c67d140218eca8543af83ea23221c3c3af070d24c6a3c8be484ff18a413f803e8ba72fcca2085d2924f0e5423688ef81e61102474c4990061173e1d685cf0c7523960d1940c89ff028c27f48d98cde1652009c09100252326411930329750eae2fe85f707560faa461c6b306d122ee2fe8ef48fa300bca33464f840a105a324c50f149d08fe99c823e8bd350ec7cd8ce28af3187c599453783e6288a27bd52117962f54262851f0aa512ce1c88b8a888700b40be40b78d261a5c588403f816e00fc0108ca2807f00fc00780b700422a3422184b315ce1a546b5864e8967003c5f28add1735110e05b802109ee22ea01fc00f016e00845468537007e522c2f48cbf03f621243fd8d6b0c9202dc0108ab311862ae201fc00f149223bc5f2803f0d2a15e45d884431a2626ec24084b28c9f02dc0108a8d001e522c5528ab9098a508c34b8859153515e6a45878317bd110e22189c489672704b284475801a0c821d1c3f50af10d8e1c984b283571eac3d68ceb100502de1b1800f016e2a2c1d181ab0d2a185c3279526835706ac54843a394862f945dc86950c2e2e7a0d5cf9b193502de23a81ab153202dc49c41ab88ea0d8c007802103560e8c3e883f7152d))) (q (ReplayFast.packedGroup 6 0x69c2278030832f19b40968203032e0244748803105da04ac2274197962629b41f9414dab221a2a095c30d0499037e26c8e98813b124c2694009a31a002483684ab23290026864800902160ba2004d18d232a027400483b507a60de2004d121001243e4125809d0f9e4a5438880df118e3db206fc24b06e500268c68009232e4484096814d1eda037c8c98449032d037e06f918f013a116c3ac4009834e0744004919109b204b4890918d025615342b0814d232610747b640dfa192066c04e80df20064bec314839b231a04ac1258e311c6612fc298853b001a00242af90f9039a464a06fc39b0256037c8c982fb097d066e04e86332006037c8c9839b025643240cd8a3d05f71584890419ba32a46341dc812b0a9a092c61287c5252a1f9c3e784d721f200fc084913881bf46548c683b902561534223840b01be14b4239419782561534125819a8303116c9fe412b8256065c04e8181086618ca0c0c1811eda02741b7819707c60f9c8cc812b08b2122c3478f892dfe26920c0d0030302042487c836f076a092c7e8870b26ba0cb20c0c197025611641b79139076a400c1258fd10e1a1c6404e914f0916106c757907f049e302c8c29487115104ae8c8819706de0ed4125809d219204ac1f083e7231e3db417d966f20061f14319929508361f3c0c090f906164482095d191231a0dbc1da919902560134024805120063db48a78ee50b1a42f2095d0c923220dd4125836f076a065c1f1918f2cde1f1494a87cf21f20c3c0954375a19246341b783b504963db401d84dd0e164d743e7837489bb3db412580711fa2337c77293212005065e0cb918c889b11ac06b430b89b218d20cbc1972241066eb7287150fb6102c4234197a3260c2c8cb8449232a153c125809d2192065c0cd90f90c6a067c26c81bd0a5205343f98f6d27a65b920cbc30b232e46548c990c90892153c12581970f9e073439c918f0ff214a426c84dd254e4642185d12111a24484864919304963db4b72870b26ba1ed4332830a839b0734576440b813a106c216863320050dbe1b7918d232a3db41bec3d300c50de63d08f6c86eb50f487c43739fa23dac801436f813a1e82196c7cf21910c3e0a6912086171f3c87c42fb86ea113485b8fd084970df4890824b11a241b2125d195028643220f3c06900c50616b6e89e482031cec0a5409da2420c2c8cb82e90196032445180f52006461404e906d065a1d1417d824f04a60c3c8c190f9032e079c125818502022c2217dc32d0e36032406588a320060bec8c98d3723190cb604e906d0192032c451900301de3db41b993d31fa2051c8ca409d8192032c451900301de3db401a82e90cde0dcc17d9193018a38c4719810b065a02740ee891306de081c1018589049e46342168d370f7a0e6204ec0c90196228c80180ef1eda00d407a918505f6464c1b980d926d6453c7e7825b0e1a1c641bc809c865b03d48c280c90196228c80180ef1eda0dcc17d919300a24dac8a7918d1f9e096ca0d8d36861f0ba4336866f1c62093c129830e86170bec8c9918d0a8a102c7b696e50e164d743da90c906161f3c8c590f9065a41b489086658c6a13642778dd3232115161be840b81de4482187c30f23050c2e89082e906e6032c06488a320063f44385935d21921f3c18590f886fb23047b64379885a46321b9c2fb232646541e5918c85f703dc89042a19b3e36743624249801e4f3a11fc1ff04021512104ca8b0385044e2d587f71105034e59489ab162a29fc58640b9a8aa2fa2011c6650c4e008c2cf40af80f20de417080b880471a7c01193510cd219943338a6680471994a2d86af0c4e008c710829080471abc35686272c860df4011828f1a8e110422c80f901ad008e34e869b0836093c99080af00464c443bb925d00f21cd4b4f872f0ebe1dc497888d306e61cb4754872b0fa6182411f4023815e028499086270d5a590c127843702260a8401183952ace4bb49f940238d3a4a9c9ce83f52d3e1cbc399876300464d8c3958775088e073c23289050dea0bec0ca80d282271a743568627086e4a9c1fa80af26420df4315811311a6019c39a969f0e5e1ccc37a874300464d8c17d81950491044e34e86ad0c4e10dc95383f5264219a420d811304121e9417442098c5619942ea939d0162233434f969f0e66008c3958acb0dfe16cc9d741138d3a1ab43138437254e4e7405093212c861994a2d80b1119a19a4333841b01ae090c2058aaf02265a7c39987430ec6528c1564113a67e053408940af81420df43348627159a0824057806705d90a869d180670ee90926a4982a084131ab421b932115ae234c754869d0d5a10dc95385d70cca1a4434d85d50492379c30180af072a17d47dc9521038a0824a3e4ad78d3a577a565c743055a1d8a1bec6270d5a1a7406a837d005a3a7474c81a1159a10da1bec6270d5a590c5578acb06fa2b363bb80ae86fb1ab421b837d25b92b2e0d081a30cce2dac03c49578f661d541a58957031d2a166288ee285b30b64a6f878f0b2e19563f186548c1f1a5430786572581299e33a85a50d5619c2518cc490101287e0778c6c926f508449b84be93cf170c979499983e6109249bc747093212ea152c2a518e524ae47696fe90ef266459a45df840a389c141c2832d650bc64418b2685070a0cb58954516690a0e58d96b116e9) (q (ReplayFast.packedGroup 6 0x43c42041a981c2387c01c89f082ab145ca5441138bda298a078c603012f0ca4514408f936a27140f789a880ab081415e805514422dcc58c8bdb03de38445b981ef2a7e109455a4055811e01540f88097166622fc0788839276a049451b40f1a7fe1a0c3438b8302c232e204bc055011e025c0f88205057a187c0788ba511f225ac1c1915d138226bc27e82f702264ffc5f587c915e9044ea82884281e301540479446812f1d6c571408f801e01565c082bd0b96081414180551c2230ec25a808f0a1e2b0a047d5ad164d015615e82050b960a0c70889af138230ec02a8cf3011e2e0427e85cb057a457417b898517d2317c59387c91056341c3b587ab131e08c45eb8c31041a0c8c9b6405580aa33cc15e82050b960a0c7088c3b011f164c5f44047aad2338a01ac6e9281d004604b8007008e05341da89910012023c01a8011001e296c0aa811315ca03c48058f1110ea03ac9a080310e1600cc028807102420002089c011012e00240a68b7b001e33ec2d785ad008e089c0894155812e2644003808f0022296c55792aa81e3025c0238b7b0022003c0a6800919f616bc2d680f102273e3c0898f9681e3004404b8009029a2dec0078cfb0b5e16b41da80f1237246cc089c3a90c7d03ae0ee82e8802300d404b8009008e0ed47ca80eb0022408407891b6806b025c003808f1322013c476969325ce2a0a008c0eb008e3e5404b8b7b000e00242c483b504ea40848f680351f9e301c85e870b0e1a47348fe93410f6e0a5c10a821100220e6420d94c51ace092a075c097008e337c003966305d20bacb4982cb0406348402881550399023e04b8009008e023c0488083011a024c20f90211f2a46dc8fe910901b60a7407590d92416064c08182a281e32bc47e740eb819e025c5bd863e812f26049798007ad7a00840a68b2708c6001cb5e8021008e053404b8c9501d5025e33a869d092e025c078863d12c616aa078c4970d3a150c07882bd0416527a078c9631105025e31581c52b7e1acc2d080970b02086c44140eb800e5af4010814d01e218ac0e280eb029a5af401080f1038a18ac00380471106564436f82e1066e172c7bf91cd045a4572078c0470226220c07885710c7e11ac25f4113ad7a00840a68007057a137c31f93ed13b503c607881131f6a08a48c04113845e08ac7b440f1a3c23e2c116916881d74fb415e4097857a3c1466683531dc9001e0a696bd0042001c0239631001a51d4313857d0436025c078828b01d62c9c089862b038a06a416041139dca16ac089863d06c2325a078c26f05e1025e3139631001a51d42be821b00420924b228b27012e04e40e240979dca16ac089863d06c22d2a023c14d012e5af40108047000f024404680070c4e2682003c41f011a0244752800711b9011e110814d008e0bdc04b85a30b0215fc335822100ea01dc0a884bb212a066c06b404784420bbc04b85a70d7e5af49b48047029a008423186c10d66168c11080f1267e2ce400c823f06aa0d7c8b0827b0cda0c441528d3b166a28e45a0838505762d9211fc27b057e0da419b863d038a4172078c5810afe008406580f301e2091c2098047025a09ec60f82a516b9088604b85a7044201d404b96bd0042053431380470b4616fc335857f212a59fc20983e3047d088604b82210b46118c2c0821a849300346a942218f86025cb5e8021029a2dec0048249267e4da4024827b000241941109090849333ec06580f301e218fcb5a82691606531421141a991aa527a04bc09700ce2dec12481a90c7e11a422f83e88493012c033802701223bcc006862717da5a5417796628353025c03b81a900ce2dec025814d0cea23b449596930b3e1aac35982fb06160f8c03b82490916117425f4249a5ce5344025820303ba0f8caab807700ce07b423e8d3d097a12fc17684910a360c8c4e182e519f631941248be3169e30a2172d55705ca19e433d89a285cb555c17281c5192a275a172cccf05c90c2e33a814d0096019c5bd809700ee06a449588ed2d26167c35586b305f60fa41d386b30d7e1aac0258031142615a457a81ed2516125c667830b13b60c36aab867914bd0c2e57a955719f6003c401883927fe2bd45f183fb18f50bee2ee86dd0406151c5098c36812f06a40338b7b009619d499f80c5019603cc47696930b3e18fc35586b3012e1b741018a1307d1025e0d4804b267e0314476859f0d7e1accb49892b00ce2dec065863f01e6399c3e181ed029a15cc04b800f2dba452a04bd59f038a0bec04b923085f707143228cae85cb003c159ca6528150096012802b0bc509a6004824bacf6219a0d4c0670352264211fc423195d073615b90908353126c016802500ce012c0a681cd0752231425d82ed03520b943e1840105ee00ac159834d0df235ca04bc63d001e0714134823f012e26b4815423f844a27948d341cd805615620a6c14d0d161acc7c4859e829b053434586b30911065ead382b6829b1a3c179814d075a1a2c376819700a2012c10083f316d221e415e92f303a226aa0cbc12d0d161bb40a681cd0d661aa435b83a7096e167c3368675142607b428d83ad2cfa2bd435a942103365034b20823f089e0b440af8dc9037e065c297843f08de0f8c04a887913b2272c9f1878f10021d4c0c58555132d074615b88ac839b1a2c354814d0cea284c101419b819a) (ReplayFast.packedGroup 6 0x6a2012c0190049102e08f8a7e82b30bcc0ac43638a1a0d8a1c2c6ef0709042e085913887e315f454b43e980be2fa21f1c0c507e10e66b218cbc871f1264611423d8cbe08f21c2c0c90b210dce27384628267493c571813316521b9c5128b0d02de0fdc579416f824a124c0b4816f166250e2099ca25161a04cc57c837315e605a41948ae3144a0de6092943886e72894586850506e62c9c007836b291620e430a87890fbe2b8c1bc851b24fa163c0928b1925ae0b6a1bccb0d144a14141648373164e0dac007948b0be2003453d4373a89226ac5718a2502662be419cc11d016d04ce0998ae284bb0bbc902413384ba19f451283730a1e26ac0db8731161a28941bc8133024a0e1419c8b28870b575468985c715e50e0e1c7806286f3305c1c18379044229ea1c1c5172cf10de65918a7b004659da19cc80310720dac12ec68d164d04ce349869716520ce458640b78266289405b8af32b6a0aec59492a1161902de512813307061eac1a483230a1e097416d878f249e344c3a980b70312063c16483788707289428783730f121f7c16b86530cb22b1c257967d1632132c2fa806284bb2894287813306e60d2c1a48323249e344c05b82c904ba553c182818f06f3057caac934915a9097634f861504ba2b5418e81552cf104ce5128345027e2c540df812d02650dd608e954a86e728945718921164d008e354802286df00e44498aa286d7003c9ff4361a78e05f21aacaf50d010d3637281ca866319d4475432d9a8a574a192c63716510c464d889aa82e305c4050840d13850c3e74788ef0101058e0b193e2861707cc155882b0a690c06683832918bd0beea3989bc85e30bdcb0842e5a8e628fa15fd65700410a8e6069422853b1ba49bd414d8bea053214bc5171c3909a618e86d484bf04943fa424b93ea132c6384247929223c449d890f0a062d3a120cf77235a08a48ab423f86022c745bb81ef17bd023e49a808e842b143c6bc418b886a388a0b8c31d1ade19bc740849c82770c741498b3d01460914018410f89e21dfa039c16925a23f546bf851d0a420d241a5832504be356a02fc00f17ca01cc10b8b9300be2f2c280849302e209040c58a4f02d2043c34188390f2a1fac6bf84e30c0a146cabe8302821f2f1c03982171726017c5e588f902c22f54087800d0276248c4e5417180e6017c5e585010d2e508ca05816115d101ce02f8bcb0a021a5c5f5807317ca2f1c546407382e22fac00793ff106e48fc02f8bcb27362f54006824700e505c65f58be5042a189c33b82171726017c5e5850112624aa45d984c9047e18042f5407397d6017c514832300f201cc0b8823e80e7085c10a867500e6291c377882c848f0fd411fcbeb0cee085c5c9805f1796293c0b48d7f0fda20ec11dc00f0d05085e5f2823b0636085c5748bd5001e017c5e588f90d0e20e442087df100203fc27b82b712462faa11dc21715d2003c02f8bcb0a021a5c34388391006043e574800f0d0e21044008ba517aa017c1208a4f09ee2fac0c5810e842f003c34f805f1796140424982150cea23e416482170c4e0c7411d8beb27fe376c28d84bf24fa0dfc6468aaf00b508ee007805f17961a5c10a867502c239ac3418a4f048243bc41c4217801e017c5e585010d2e2f1c10b42218cea19fa02fc22117ca1a5402f85e5001e2efc2868ae9284508865f2869500be17940078bbf0a1a085ea45940b02c22faa039c21509922ba47b1806280bf017c9278ae880bf003c5f28515042a189433a867d11f201cc527805f0eae4c3c5ea818b17d64ba441c8b951666145434e82c929da384c0bc8177048a030c312801d0146516c50d8cbd16cd017e10a80730c922f9434a800f0a2a19d433e88f928462f1c70e818b0de22fac02f817706764d2a02fc31d0592085c318824508f62ed447a80a300bd085e164800f17ca145434e86750646215c40f847b0a3615f46d58bb529aa516c24e8aaf152501ce0078be50a2a085433a8a4f0c9208845e3807317aa085c5f5818b10c2043c5d2421780e62f545f28b93001e1a1c41c8a4f0c9208845e388430f661d3428a821511f219dcb078ba5142a2fd410b83232802146c6e0958d02be0adc0c44217801e2f9434e8215103e125c6d5407397ca2e4c00786870c9208845e388430f66145410a86250d3a19d494d8ba500e6085c5f540739b6601ca110cbe50d2a2d3210acbdb1c1208fc031822117c253345ed821517aa382411f806304422f842bb867911f220e441f8807102611dc5df851702522fac3498247099a272c587924f174a2f2c280952b1666003411d839b126216d2123c83917b608545ea8e09047e018c1108be10aee201c23b8bbf11f2145c0948beb048e2f2c280869326e22a32123cd3d07ea366c5f2423f89921a1c41c88071c722f92110c3ad042a2f5411089a71795088633e821517aa38241d6822100aa00345d2823b897e12f428d85390cde2fac9ff93cf0be208c61948b928443269c5e5822101bb0bbc06e4221ae2a2fac33b89cb056e4b4a10ac507098a003c5f29371173508460af83232695082e2378bb483171b1c35986b50dd21b9c5ea8af515d221645d28a4f11e623dc5e5800f0d0e08ec41c884110861d3440087b32c464b441a5846f08920394290829908824fe404a836b0662062a0e6c96b15c5043e11d86870646))))) (q (q (q (ReplayFast.packedGroup 6 0x189c500824d017d001e00385d715ea01dc0868a6913f504361f6804726b6274a05fc00d14f901de616810c80b700442318077017e045435986b70b4a27dc02d927c822b00442318077017e1b840e5805a817f3e242d286b31b41016e28d801108c601dc02d88591822001cad7839b254e0f8425b8af5017e169453386150c4a0b0c35380210f220fa416a80b703de2e0205fc8591822001c2eb95af0aea19b46d082ed0d6a083495880212aae33ec2e588251006204c3d585b90c960d2c622405b801a016c313866d09ad01de240801108c656bc33a833d0682035c31f8077000e175c05f83eb02f612dc08a8a1702b60af20bdd27d193a3cea08ac859254e0cf460883230d3619d425b8a1712c604540adc00d0c4e280453e411595ea04340108625087210dc6ef8157022a056c0238a7b098a1ffa0add40b2846188433c88c8821b55bc2e5826524ae2bea05fc01109020d0406b800710b20cf460883232b5e0f8423c8d1d01da12f425f80210492124428d8af52ade172c92b8c44802302fc19b80112b5e0b2c0ec82e905ee19d40ed869b251604340ad401d875e2f52008c69b0cea56bc05f8337088a0cf4126815b030a32341a081bf02f600740088543190206e4b80401d866e56bc33a95670c4a0bc419b82f7068211e419e869b191a05ec23a824d2d02151c213830d003a013c3ae430d84062c4c05087231711004605f833d18221a6c33a95af066e1114126815b030a32341a0817b064600440618a4b0cde0e9caf895ab098100460df8af503da080402782f72aae00447f782650bae3244a11415bab5e2bd405f833706820cf419181ed0d3619d442c848106e6304406b807702b6055c16e80f501d203dc49e847507e610e42eb859d13da555c132895b061a21fc5d14445817e0d0419e83370d3619d402886c9088a12ec25e8859084e0e9c03b88c50ce216641f984790db2166c23a8852888b02fc19b95af0d3619d4222818583da06141f48af5037e04b4269956f04f60b6c3c88d7d0d4d134e007819510fe188434a8a4c832b54541f641858afa080417b8a08817f02fc2be866d032902fe26e801b0096014405f92f7108a369428d95af03da19d41b9821b10ca52e416184d307d20614507855719a1134e1618af5001e5b74343883910821e2440082d50aa62f5205fc2010d3619d464681ed2b5e0ed41b980bf001e134c17b82e72dba137a269c3b52b5e1a6c33a8c8d040201441b980bf001e012c02781ed10b2055c24092f305da0b24b408d0f0c7e2bd436f846118220c34aab84d3284502fe15e80510096013c2e584e310b202fc0cad2f305d902fe09f866f059212ec05f81951f0e4054869884b220506562738c5d09560652273c001206240ec4258f22832b44047c0901321a2065498d8fd089c70bdc8e491c5095641ea26fc68710721e2416184e289bb137c26e44e385aa017a26fc3a7093212f2147c9c725ee1ba434d8675063e0ae4313828f12460da4074925e89bb1a6c33a8c8d118a00c40ec82ec89af075417642658b960992269c87f2a15099641292570cba09945a44373875a0dca25ac04b07d512761d4967f11d212f224dcd8b1b1a1b12226c1a3089910ae0ec842a83bb07740ed8ca1255d122e0f981ef16b1122624b877e814f0294053800d0c5d0f661ec806288fb0f1c0314477810201fc065905885b314340f9861d07260b62239c7c315a60a4a22cc1f32a1109e6452827888934fdc60c443b8e0a03dc43c4143889e10ec22481430e3d113e42a8c1d0452088c82f444988763cda223c883016d10ce5459330883b3954b8f43afa7c6306219cc9cb1f362672057c9b70ce6145c3758e1d0c52507c0068155249628643148589016e0c3c0f987290fa24f1c9438079015e587413e84bb0e4e1c3c39987d903261bea17ac50f024a0ac60f982db080e19543c741918216272a0acd257169e1a9c15481ed0f3a2ff4145411b8bde29ca085c1f3016d042640381f32485034e0698ae2816f042457180b7022a04cc58a8159025904265128133162a142c05b811515f2064430a82f514f60c74084954b031e057c04a811b0f121eac1a5834905520c8c149810b2691046e5718af902360644591861b0c32289405b811502662c542858109031e0ac404a954b02be0bd453d831d0c2a0b6c16b81ed0cb21934ab0934b0526255c5948323283a347489287e510be1e2c257854f1ea5042617a819114f60c7430a8ae315f202dc08a874f0ea64ad43d882db06960d240f682a906460a4c9a581091ed50bd65798ae302662c545128af9016e04540c893f70f1e1d4caa5815f2c9a2c34ada8b2916462234b3b419182662c545718a250a1602dc08a8191293a2bca0c8caf902662c5451280b7022a2b8c285954f2a96057c0c78b230d2a5c4caac832326962b520acd66905ea2c9a08dca2506722b8a05bcae3016e034e5938133162a3e6c51240b7816e0bd40c880b70dda1074594813315ea2b8c58a89ab0242131c0a6868b25aa2c642eb8b210aee046c1d78b0115aa20bc06940b7826610745948ae315f2289409295b5016e2bcc4d582f309d643b40ac80ef038110765718133162a1b943468af9024e2b3c4d5419195c606440998b1500c6130c512812505e6423a0c8c13300c6064434681be832326ac57181210266064458a41a98452) (ReplayFast.packedGroup 6 0x3c343823b0cf24ffc33e83bf074e0efc00793ff00c2493c2808cd280c30efc11d8679001e4ffc67e8061048e003c343867d07e21854264806325520152030c3bf048e003c34393ff0cfa0f6c030837300a90fc611d864710464ad41df800f047619349ff867d170655ac06943db801e500a1dfc23b02c2091c00786870cfa525400380548757058411d43a798fa0fec1b984c50749091e1df82ef074e003c343823b0cf24ffc33e824718fa0fec1d685cf0c760dcc25f967f092e1264b1c92cf0a96086422e929100ea0eaa1dfc3a7001e5b7434343a781ba003c9ff971519ca1a1a1d2ccdb04922dc21cdd603181105f643f86470ca64f32043c31b1dd63edc19a8d6d0a9205f4a898086805b00b42b742ad805a0ab209ac02d02690d8e01686f685b30e4c0f9861d05b2195c32c859728b20d8a1b5c499074e12e21b0c6e50d3619cc20e4341951614fc2b5431594ee1b0c089430d8a720c0e49b890685ff2f2c18189f301522c3403482ff09960406090825302010c0e5678cd285ff254c6698a8911362bd2140cab9188502a6669828119a202a403142f185b61a943c6880b010502a61788bcb2b9e3314ad78cc1161a254c1fb8c130152226c0eb42f18d1a32ec62186e5179649c409382f313e50b56b65829c85030b545e58c13058a003c54f8f9b024a0a0216ac2ff05e20b54031956714020cf429342d5979633041fb8ccb1976185c16a42ff8606003c17f430385e2018cab38cc50cf2003c34188392ae256e49a1880285ff2f2c5b1944719810bc603182f107ee003c6608cbb0c1a324a178c3f7000d0b56b618f9b1439099e1b094ec84c70e9401f4257824a3e6c16d832b2795094e0908ac08417179c4ba41e383c6095c12d8e4e83c7382c1298e0e83572b4472640b1816203bc89a417f877e018a0b8c3b900c502c603e8049212247b42559204813b0edc031408b830a1232044d6570bed021e0bf817d003206aa041c5db29a501862648bb6804b00941ed402d810600b433e896911ee01840f980d280c300b40418969001e01844bc4083810e020c016836b047605844c34087816e020c016895f24760bfc031837312e1020e41c874d010501869e2881d1bdd00b6178892d00c200b446b406180c223dc0f780b680c323dc0308085855602da030c8ab1306021404482630ef21df495a875305b6364c08e81712b7a2202016c02d010e022c042806111ce027444540618162260c03086e5005a0bc40f1826704162514492812710f5099e4c18acf00c1082e043808b010a0c520f1c0b1005a021c045889d1afe1fc43aa8bae8163021c04580830e964af43c98d7f00c200b44738db507ee2422041c8ab010e02140584061805a021c045808500c2256404e88b280c30184041895e816336dc47b4083805a254404188210fde021c0458d7e81072cec4bc8983011602243098adb12e10186455802d010e022c0428061013a2562030c0870116364c3a592bd1ba22544016c02d010623fc041898305e24a8444588e117aa364c3a987b11b660182041c02d130e020c4c192a10162306419e80608163260c372808305e202c44818127073502c60f1850b04ce260c3728673063a02c20f1c083005a260c33988b311224a84372831d15ea099c058cdbd2ac213a4a644083805a260c04188b30dca222c186812110d256f44c140838162021c04281e32542020c5ea41e3805a021c04281e30f361d4c6db88fe83c700b41a040b1805a260c04380891b261d2c3c98db506060c8c03088fe8107078c6da402d92f200b417880830162021c04488df1bd62382058c083005a36d448a4083805a022c0448799102e37bc309897111ee24544b48983010e0224313968d03da518a016c02d12f20c74041893f130605c4058808b011222ac4af85110a2650ac436896882e31bac4af40838d260b5449f88ab0c32375c6c9402d892e082c4c1831d0106021c042802b003200b40bc88f502e2278c7f3832785e604b2105c3f10a36260c28a80b1063a18a4a548af5011602244af8979175e0c9c3aa942b100a25a4105855487e3260c28a80b1063a18a4a5494d509e6103c193c9830106022c04488ab12be25e45d7850b0ea250ac40b89690c262abc19343af8996018a1cdd5bd10e50d066da88fe864f0fc44b840b18162233218acd7f0fd236da186c7971b690bc6346898285ab142c28488988587170c10d42658cfa0152124c67d001e511c1f4424785de0c9a106c9cb27ee27620eec44917a906e60068eeb066a15242a395830572109c0d9829c8357236c2218314830b50d4149417b85b60fa20adc17d006222e4b624159a35e0774018412b93c604ac176411587ae018a086c5f90d1d02fe543806280ef07c45b9405ba2962a448604011978e2f92005c21f22f1001ead7800729e23b440088323066e242c02d8af51282002c49788fb123625ec006862702b1016eab386252e1e1b0c4c2805b17de3b2a02dcaf5083e06aca058679069224a2008c0070022559c57f970e802356bc0038ed129e22614005c94106e62bd4485841f004207b4a058679048d001e008846306da56bc02d82f7000e25cc008805b2b5e0bdc003800b0b4a1854312802105ce2bd461683e9058609ec960400b8022118c02d95af05ee001c2c0821b0015001e02d801108c656bc191833d000e)) (q (ReplayFast.packedGroup 6 0x24a058c1f500060a3c7518353010e1ac415c80b101250a3e33a86730bbd07d604386750d6219cc2ec946503ea09e470041f58ce619d42ec8003012719cc31e81c51e01000e0308675001e18f47808093180e389c001802902c220e4403881b139207d45f281f30b6107d62bb82350d761ae431686170c222fac65883f503ea10fc1378b82805333bc3168cf4800719d4676800f180e389c11a86bb0d72058441c8807103600a45ee8d85194e0fd4001843e81270184007863d1e02342c049867519da19cc0b0883907d22b1c55d4093801e39a403086750ce6024c316860319ea2fac0b08839100e020c06940938cea33bc0078d0b17ca058441c8ac7157d021e35d86750cc61af433980910126033c20f8eb3235e342c7348ee90c7e3b14780860912da25f45f289111296259433c82c5010d097e1418d80837b07cc55e4139abd22f52055c50f04bd021e24981bc80c3018457a800f02c220e43c487df010e02ac09c8be5024a163c310413980c2021c0b0883915ea2f12055c061010e2bd409c8695015614dc5f2413980c2021c2c48161052220e2043c00f00c204e4043805f042a001ca4a408780be021c147833d05920bb4748955f123e1adcad9428f80c2001c33e816110721e2457a828f1006185453093e303da52ba09cc161106e20e4043806115ea0b545598ab10d2a15ec33c88032a6221645248a9b0926598409c8a5c85ab017c030800f15ea3e6c0928cd7286e1882133cbd506aa2a92043c67d07d20184043800700c60184043800f06aa003c55f816110721e242be8af50d2a200c30a861b04ce0eac53092d727c5021e043835d05aa058441c800f00c2021c1ae84c915ea4b8c350829085ab018433e84c915ea485a043c087007e07b403091370587058441c8af50177200c055c6a10d2a0f6c5f24087810e058441c878901560a3c05d8264815701840b0883915ea0a4440180ab2a7d0a4657a867d1006185c2f483e8851f1a6432986951722456c16b40ab8176058441c806115ea0a3c762806115ea02ec0b08839051e02ac31483ad001a12fc31d967f080a3e242ea85492a7200c4a208479014612d414840ab80c22bd40be8ec5075a12fc31d965b0db6152421380ab05da0b0c1f140bb80c2058441c87eb15ea0cf41648631048a0c8416a806115ea058441c87eb06420cf4a78862929421b7c05d86b508f210f4050842686430b244dd815f29e20ed436383f50642528428d84ef09ca02a2190c31d0c521194190847913120284a598fbd0eb90c8634d833f02ee1ac4a4242d585aa4db4b2c84be85ab0cf416489bb29e218a434d80bb1a8a11e44c480a1087a1aec12c936c854704b417b81bf17590a7e0f6801c851f259c401417d8cfa0fa4a8a8cb280c3021c147867d00c20fdc1908a6b00a9018602f83f7254224e4007828f007e07b40be8791108601820bec43902f90a3e0b088390f124a841fb8c11051e00fc0f6829d1272200a14ec5e527c60cba147c5170c5204a413fc5172c8506f62808708834b08142234087ae2a021a044c67d00420224a3a4087834a021c3748337037a0eac6d041bd837a021c0d28331108a14620dec3370dd2439c0438007034a189c33a81bd18360a3a0deca17288221920d2c087108a06f40d28c11066e4fb4b8a80070c4a09fc17789d484ff2bd4007867d13c2508c0ca83e8808f13140234267946e098e2648214837b5c5442281a52aae3044647940902c1069604386750959040e247855281631b8423586de810f0db419b86e921ce1ba436f86390162021c18f816513120ae41b4810301de0eb41f54165a4c23b4c13f8bd0810f021c36186c10c9e590c327953f0dd21b7c31c88450d8e02c41da80a90d2e059457a880310720182043d53f0dd21b7c31c81a50c9e021c42286c701620ed4054869702ca017c4228161124620e4b6e82b70f124fdc15141a5834a1ba40628ea505de0da4b8a81bc834b1ba41b28ea50f4d021e0438eeb0a8e0cd4b81854905720c6c3748369108a109c0748ccd034a099c13141a58dd20cd4467829d05aa238a081d2f7066e1ba40b3836881630cdc1b397152d460d7442286e9068a0cdc97b93ed0a36110c0d280b10ae20bb4175911905de133c08140b18dd22114b518443034a0d740b0884110024bdc28d8337001e0d14b2f9441053e0bbc8fa80b107823e5460c8c0d07860f1c2a84443a5ee273c05d82670f990a7e1ae84cf0a3606942e98103801e4854871911327b247040818c1913b20a7c7a694308547003c151443996564f8c58b441d95ea4f9a204c57f0c4e2abc2d343ff8f121a649f18b9887f72e9c7a74313863a29043ac81c106760c4a039c16110861ecc420880110721fac3ef87890e9a2bd411d8cd307e62f545d48b9714a623f4262807308110fce9f183fe87b7003c0be43ab83d615f4164970b0d3e19d41ed859483d707fc0f543a7842a1382123c5170046088211dc1611072003c401948b0d2e334a0b0c3ab02c2003c343823b048e525211dc00f0d0e0eac57a805f098a33640078687098a19f4069897519c505861d3823b02c208ec33c800f151e1a1a1d5c3ab074f08ec33c800f27fe33f40078687074e0fc6264806287b70804a2d8020877f0eb4b6b43a780be0e9c123800f27fe19f40698fff2d850e9e123800f27fe33d2123d66b00c3) (q (ReplayFast.packedGroup 6 0x360c7258d37085a0f3c39087b91d5e1f6c71d81471fae170477c406f8072015c13a805b03b6358c0198675040a093c026803b0ce634fc6918d0d1a6a06ac69b842d1a921c843dc85fd0fb634e41da8fd70b82352a02bc6730076034c00fc057003e347c1118e06803f08a400f4057800634a4707821f1c59013601d80030cea19cc2fb85d91a923a24725822301a500ee00186750d7a19cc35c803b0bee17647488d491d12013402b8e27051608a456a4057800619d435e86b903b20d9a026c675049e08140018e891c4e0944734403badae013401d80390cea17142e68d491de23c0402b80b704523a8c7138b5708560b847668d751d7636fc21681990559013601d85a90072000c7448e7f1a5217142e180e31cf23a341e18e6f05c239cc6d682a7033200b473b403b8072000c35d86750d72013473f806f085639dc220803b1ac901be001804d1a5219cc707822d01a50136026822f00b5013601c8d3f0d7619d435c80b70456347c21584411a1a34d401dc42d001e0a3a01cc04d0072175c1f783ad0075016e33980d2809b0d4c01c40458006078c6b28d5904a2358201dd6d50073198401c845b26fd00e6066803b0cea19cc01c8ef51c460f840e485f6807304d406683b5007200ec001804d00b6011403780870122030438580711c1e496c7034071876a000c0708e2d043e01c2060c003266e4d0409e80c5018104f60018e0f1c0e382c11193b0810f0ed409e870b266e4d0404383b500060514060ce791c5a39dc1b8821f018105161da80c584525bac06292a51c6d01be01d80cd007204d4026805b008a0ed403782e1012204f438593371d2a4a94749413d800637a40708de0812303dc457406f876a000c35e86b9051601bc3858091076a000c35d86750ce61ae40708de90342228c14181f500a90386114966c80df000c35e86b905160ed499b808700de395c9528e5a810f0ed470d92a51c3101be99b83b5000601bc73c92a51ced01be1da86750ce608a4070829504a201bc3898785055e0d1402a405b809a04d406683b5007200ec00183e11d12389c022822901c201bc385870d26ba4d0438c96eb1c96016c73481a90ae2021c78086091dd1016e02d80f71c01016e45783591b7e016c3e78ddc810f000c1f08e89156e3c2c20d907f1ae9013606683b5007604f4022813507c2389c0018e8904520384037870d0e3216a401c86bb0d7a1ac435c8087086a0a840b3804d0289059e71380031d1219d435e86730d720a4c6ba80550506193c20d907e828b05141b78e4a828b086c5a9802b05c24f4209ec0cd07de16a4b7a41358ce619d46a485f7077e033633a86730bfa04d46a440c5800639e4b758e3a807303142d4803b046e09fc1da80391a3e386c71180451c320d74048c0031c1e038403681451b4d00e613f83b5046e03142d480030cc200e46948d491a6234e402e8d3506e2033410e80911a45033601c827f1a9234d406282371a72000c69483b50b5203346918b5f2dd5033669c8d3506e2017469883b50b521984048c5c31a9611541cf939f0972000c694845d012213b468d8d0d0346228a048c1991a2900e613f83b5046e03142d480030072067473c8edd1d5a08a4070829900de1c2c9a096eb1c76170c76f813d019a396c76c809102ce37ca0cec039018a08dc13f81c9076a16a400183ef033a39dc11480e100de1c2c99b93412dd638dc2e196831d9d067600183211cde37a40ce814f025901c61da800300e204fc0a3812d1b0d0c861b88039076a16a411480e100de1c2c99b83a083930ed42d480031dea350c7418ed7007208a40708ec700de0dc4385933726820e7c22a8ef90b863914060c1c9018109fe11b86750ce622ec031827f1a720ee469a427f80c60f4c1e38ec0846f031411b86750ce65bca11bcd491dea0eb419b8062844f10d4150413580c60cdc77a40c5818a00ec35886e12dea352477a83370c7a04d20cec4351b0d04d60018d491d12389c75d8efd1e0203841148039053203360ce84570269031601d80030d76198c35e86b10ce61ae4330845d044e03140669641002646bc6d0852504fe00fc11b422782ce5bd47004045866234d40228d1e8357000c11382251a5100ee01d86750ce6176401d8335075a175c1f7403b866a0ed419080030d7619d435e86b10d720d941f096e71a923a2401d836d05425b0472583990356093c43e4399829e38021b6c33506ca0f847ad4365866a0d941f7436792c208121b2c6730cea17dc1df833486bf350c33a93c7086a44e46884335adb2018c1a98d49066e0cd21a9c6750ce61c5a190ce93000619d43398e6f1a5a00ec1a98ea30bfa17dc1f083b50b523a5474f83210012496c1aec70b266e4a92190c0031cde038435d86bd0d621ae44f383211d4e126c22a814712650d4e0018e6f045e02da19bc3dd07a63b3219acec707aa3bd2198c03b00723862190c05120e50b5675a82e11d3d0a3e3398cae83eb0e6420b4003800607d4331942505d1000e0018661051e171425e429186be0d5c173428f83ea0a441af8e010ce6000c33a8661051d0a4600186750ce61984751828f8c761c5a0fac0031a3a44941df86730cea018c2fe87171de2262c6a440038cea19cc2fb800281631aec35896df2dc1024e33a89f9049226ca001c6750ce617640fa8ea306a6000c35880b121ce) (ReplayFast.packedGroup 6 0xc2ca4167800638720acc003069d05260018756828b000c928413d8006571a09ac00304b104ce00189008237000c36640e78006258a071c0031f75038600188ca81bb000c7d140d3800636f2066c0031f810316001929a8183000c98740b1800607a2054c00306fd026e00182868127000c94e409180064a2a043c0030acd01ee001867080e3000c33588d880df000c0158c8d050a066c93e40698a2a0052016c121083900560348cd1005a512400a402d805a27ca035c39100c501a65e5816100c2334c54f806910721a4c5638cc080d32a7c0078bcb002a5a1c12b84c903da018c01f805b857e3d8c335857f250d015e3359286808b0c740ac402d953e2f2c490802d188633440228063002a2f2c02b967d0bea330202bca9f00ae00540168133050206f202bccd1153e2f2c00a804500c6225466080150dd6015c0018589023a01140548015005a310c0eb85171c3a56d46094057823a0054375804501521a4c0168c432b6a304c01c967d016e29c42eb8862809b256c108900c808b0134022813f002a1534016816b00ae2e745e68c0506561354030868519a620e442088290e9a1cfc0c48149032605ca02bc13f009a05ac02283b500ae092c51782530e76267a02bc4d52d0e013602283b5002a15345228aa10656135434288390fbe0484a5b949124de07b4544865909620e445e08a9a808b2a7c05b813f025a2f2c08e80150dd60ed403484cb1e5a3a3c03f80812b62296474b801901925afa00ac01519762f2c54f80451f363342022cbcb182600b46218a9f223e0bfa00ac01516c600b46218a9f179602dc0f793850f561e24a414015809a018c54f8bcb19760114668802d002a17ccad3818c802b013403195211796011466880b7029a330400a897519950136a908cbb008a33440268cd300ae02dc02d8cc50bc2332c31e862d09863d24903405b816e2f2c08d8cc10416332a02bc3b5063a00b46218cbb153e0114668952117960b2405b805706464d24318936d02be332c74882e705e606fc4f9811d09a201a44bb80b712ea330431385ef02263d5a02bc02d18860d243d6873d2b7a27cc15b806a809b011436382ff19a1011654f8cbb1f36085a01dcf9b07d100e60018296805b00b43468cd119762f2c9a180dd2a2a27ca016c68d19a2017c3468cd11f362a7a00fc2530ff900562ed8cc4800700b400186bb0cea1af435886730d72198400a812d003e18ec01d401fade2007a00ac02d003e19849a9801f008a054400a802d0cea197c33980391daa1762022c04d005900ee2ec8226805b19d433996d90e2e00ec00f802d00f600e600186bb0d7a1ac435c8226805b018c00186750ce65b6438b8ecd07963bc2001c6750ce6000c48b96d900070ed400a8ef900063a0c14d8dbb003e19d432f867300720f941f38ed71d8e3bb407285f70b521754016819905a900e63398ef50cea176400a80031d063bd400f865f0ba2019c711822b016d005633084bb003e1ae435e80150cea08140258d63000606140738ed300ce198c45082ec802b011421a80150072007c00186750d7a19cc35c8e2305060a4c1fc8dfa808b011400f866126a6015c09686b900061af402d8293002a19d4339825e80b7015c3e1801e80af005401c801f00061aec33a86bd0d6219cc35c81511b02361c150822b163616346c84045803e000c35e86b900ae2f6402240579ad2007a022c01f072a007c01c804502a2005402b805b0316005433a86730505016e0018d811b0e096c000405780c619d43398b7510ee0e446c84045802a00e400f80030cea1af433986b90bda3a3c149827b00ae097a00ac039003e016c0a980ef00061aec33a86bd0ce61ae400a8045001e11cc3e182f70c9e11041f38ef4808b00e400f8a1f00b5005600a8039003e016c0a9806f0e8201145aa406f802a00e400f805b04aa054c00186bd0d72198404996df09720a4c23488a2808b007c33093170e810056315851b002a003c42e401580061af435c8039003e016c12a80ef03460054145815300de01c41fc804480e3018426689b880df01bc00f805b11a23662037c039003e016c12a80ef0346005428d815300de18ac21a81d280df000c35e86b90516018421a8e831c46398c12889b902422cda02dc7070072007c02d806300de05442648d9880df007c35d86b90bda0c3c01f405b801e00e402b801f0d761af435886b90cc24d4c1504057803e05440964039807201364ca96db1d4500e6026801f00ae3a8c02d8e9b00de3a5401c8e9e80df3a6c03183b71d25016e0798d4e80af018c74983d11d3d01360268e9b00ae018c02d83cd1d25016e2c58057803e015c75183e52dad015e026841f003e1aec35885730ad203bc226404d803e00ec1f38ea3083e02c4442403b8cea19cc2fe86730cea1cda01cc01f07ca3a4c019c3cb00c5007e33980d3009a00ec01c801f00660d7c33a8673045e088c7208e4b0bfa015c09f88351b06051c72240578b5238dcb72870b266e026c1d68e3a806700cc00186750076013401c86731cfe393c71681ab1d1217f473b85a900060eb473c809b1c7a1f1a019c039000619d402b820503b609d41278d6300a200cc73f8d291aca39dc6c3842d079e3abc0a38e828067016c02b81db1ac601440198675040a093c13a804d007600e4339806f045e088c7208d5d1c6e)))) (q (q (ReplayFast.packedGroup 6 0x3c9ff88390f121a4c14e802103da017c544887e8077000c01d8627001e4ffc41c87890cfa017c02b807124ca2984197817b04c607b4039806280e3003c9ff88390f2a1e24b2782c5157e01d453a405780be00ec33b8693001e502c9ff88390f2a43bc55f8a7514c21efcb1680972576129430382fc8077000c02f82c9001e4ffc1d5803b017a086c41c8789007e2afc55d862d28c220f201fc003075602f4164970b0d3e189c007867d04c60494031817b09fe3d8c0f281ed00e2030cb0c80a100ae14cc0ba403b801e4ffc41c87890cee1a4c01081ed0566001633e817b03fa0fa2001c00f007e000c01d948b000900ee01f850f1569000ea9f8003007e0012001c061007e25bc007867d0076021c55a800300c6027e13183e8800700fc55a800f27fe20e4506850f226e05f423f82c9063a005c2f8851b000615aa043c03f184200fc00793ff10721e2433e8ab52c9e0fa201dc087007e19f401d8ab4810f00fc66c407581e257f2039d24f2c323d8c02bc62500ae1692037c2c70cb500fe02f816110721f7c3c48807001e02dc0f993c5007e2afa02acb250029014e2798014807f163c28787828033018426c8018800b018467a40038cfa0184001924f036e00540028055007e158c2ae800d0ac2492c31484bd254e10da002c003249e018400a8005007f44dc00cc50104750016001924f097e12ec33381b7000a11d400c92a70a2e18a404384368033000c0db8264800b000c92781af144e5a0425f81b5036e058442187b310721f7c007867d00aa005400681652692270c19183a90692018c25984c914de08545d04003807e018400780050006541c3b084eb043229040e081ab00322742001c005007e018403781b3035a014c1ab835100060ba44c892cf2cc634acb40863b281a146c121841900c635bc3b288af02061afc528400386ae06b401f8061001e04fc171807304ba435c8e48cb70b8a170c07184bf23e6000c903925d220e0a6c22a91ff01ca4caa039c219099206ac03180cf2da20ec422e849d00ea0faa029c00f2b1a4b64175963b2cb6014c23381aa80df001401f8061001e57cc17382eb2c720b2c31d80630992014eb2d8019820e4812002c03f00c219f40a9814f05de001402a8405148257cc74e870115ea0584420880110721e2400c84972602146c0d188a7114606ac0c58553053d006600c866f11ca5a0200cc7012be610145208e9d00a6006469d801b002a003c176806f0382068c25f83ad0b9a041c03184c9246642c4889809f00e605a40a1406f81ee27441d681070229014e20288c500de0bb410c8030800b0bbc380803f080a053c03082c904ca0c4c00280c9008a0b4414240458b0603840ad400585920bbc01f814f02a6018418980e901ee27441d6806307ae014c00285bd0b8a07b407182ed002a0c8c0b088430f66003c1a482c318aa51b463a403f95ea01840b088430f6620dc91f800f0cfa03fc00680a3007e011434f82c913ee0c8c1a4818d0b0e038c00a823b18aa51b46258cc6808b00fc10d8061014657cc52081c901fe2bd40b08841100220e43c482ed10ca19a425d851b0346229c451818b03da06f400e403f814603fc030801b005600bc165803f03be076407182ed008a57ca01fc2cb014629040e480ff001a00fc31484d70342229451140a381fe0bbc3b081b30146006c16582e905223a4426d80a70f75028e17780ff03a60f24177800d007e18a4051821b03f20a4a0e9c2ef03a607a6166961083a706b43b081c900c200c424c8207007e21aca0641c981fe00340b240ff95ea01840b088390e9a072428d9301002a1a5c07f81d32356147c5ea8aa5024a098207fc16110721f7c12481e90a3e28ec59b812501fd07a61248af502c220e43ef8789001e2f541d281ff1465072657a806102c2210440088390fbe1e2400781e9049207240fa8bd5074a07fe2c7948a83eb2bd40de41e995ea0584420880110721e240de8bd5154a1dcca4141d393be28d20e4caf5146606f6262855282072bd400784c902062f541aa8267049228ca0d5c0610992018c31d83ad0a55050e2ff8a5281fb057c11a8de481e720f419189f6817b189c18e82c903fe0914abf8e1303a9026e31485170189005e92780148027026c48694210d1a004c95080150d2e005ca2480b7057a14e46898907017a0c3419182e10bea0dac3ff84bf023203f41c084fd025a256c227814305f502f629c8fcb0619005e486868d002e2a2c05e4017a84259441f38bf901e6005c094855b14861f5a0a8c151260d026e00981c9040902360ab88790621004e34d86eb002606ac0e9808d037a026a0f1d3c51c0a33da0e9c9070a72074c375856d0356243489d8d270d7e1b0c0c28db9299209320ebc223016d074e0d5845f00261bac2b0856508963b4ca08863e835706aca108539078a55520e4d5af061906ae0d580b381660fac03141ab80262434a1082550eee5942009c013035614e489641ab80261a341604013802606ac0ce8128835706ac28b8013037a0d040e480d70a7a555444b83028393004c0d581bd01d259420dec0ed0ab644ecaaa845f194906ae009812883530d8c3e0419d8d7e3462057c0af1369009695080148007000c012419b80060cb20ccc00310a1064e0018cc2831b000c1c7418b800630ca0c4c0031cd505ce001886082d7) (q (ReplayFast.packedGroup 6 0x62c18e89bb01fa557a049c06902e500d650194bd141500a618e82c90d1a53b47098333048a223c01482770142024c77580350dd20cfc14681bd03265a942e4812a8053223c3468e1329da0c74b8681ad00521d840ab812d018a5a9412581a7018609c406383770e2e17f40898140818f114444740c3a9da1a340d6831d2e1a00a4062824b0ec204b40ab833301861f0c43c40c5911e53b419982c90d3e0444176813d0979030e46182928143025c7098245063a5c34164869f0142081c2be816a814302840f683e90402038407d80e5047502863b080968053025c014817729d900a618e8097005206cc0508ad9018d028604b80c504e2384a014c2c9012e062c18e869f00c21a4c023807300e2030c001802900b620949c8881710b6385c04f81348053189c18e869f00d200a443680a102b20ae41a381c904de351a050c069063a0a4c09d80a102f206d406b81c903a5030e1f48073008e1a4c30b8999016d027e0d78daa812f03cc07080e5008e000c0c5824f05f201cc061809f104a208c40b92b50fc20fa408b8115012e4f9ca63807103ee01ac081838d0c5211fc28b83a3086d03ce1f4818b008e039407988031092216c3fd807300c2109413481ed08a204d2079c05b01e602f418e970d05921a7c0a4857d13ed0526a2d816a81e7027c08a8323069201843d587a90f1248fc0bd82d703da1934369845101e501561648631048a05249a582ed04360eb402a967f2d4905260068f73062e0cec1bb8522818f052434f803f044208dc377809b001a04b4b868e13066609c40ca8369036208e406387170bfa427201fc2c908220fa405c803f016e027c0f782db0f121eac9c24087824a021a12bd17107b23d7a125c19f2d49092601582cf255e076ca5f96a4848f0f647ae42439d2e3c241ec8768839702e41f480730116016c27e86b50d7e02aca4e83930706017c00192a9039506661c181e92a3103160cc81b3018908ee0c593e68247048c44442378d1a02e2116c5d72cfa1762113c1fb016d085e0af8014842b06bc0b4801480db0ed4036420b876a0e72031c3df00c508261de806283ff0f0c03141fd879e018a0fdc5e100c507e62f3806283eb0eec03141eb87a2018a0f4c4c300c5077e26c92de802b13d400a41d389f200520e4c40d002905de0bb8014838b13c400a41c1881e00520dec4e9002906de298801482f305e400a41b5893e00520d9c513002906be24b801483331a7400a40a9815206620d6c3f70f9902f60f580bc8357004c219419b8026082200cc69b00310656065838483271a7c0cd418d8d8e16c2091c5890f4500762be801c812f048c108971281130224043881513764d2c0728323012d062e287807283130e5437e417d825a06fc4fe417597aa30643b98b4e82d3150c00a41658c5206220b0c47100c5025e04b80892e26021a0add2b505b607b493e85a48007000c67941578006283a0a9c0030601050e001952e8173000c05c4135800633ea08ac00328a9040e00188b0818f000c06340ff800630ea07dc00304f503ce00181c481e3000c6a840e58006567a071c0032add03860018c4081a7000c94240cf80062612061c00312fd02ee0018bf68147000c627409f8006317a04bc003187d022e0018cae8113000c64f408780062a5203ac003155901ce0018ac280e3000c67340618006341a02fc0031861016e001964880af0484a4e404f867a213448c86e725420b2434d934926da1dfc09a8da0808f000c680403f80062e02014c6252c3100860148cec803b1a7c164807a801f0e543bd808a800b2de41558c56800700840018005001e0eac4e7400f8042223c002c00502c220e43c48003001e017c01f84c9098a018c00e8c1903ba0dcc169964f09462a9ca448aa8807f001402f800f042a2aac05b8003000a00840b0883900be003c10a878915ea545453093e32c0e07b451b845101120ce4177823c807700ac0f440218cfa018400280030de200ec313803f00422bd40b088390476200c28a80d32c550086313802103da058441c83ff017613f40698b3e807f01840018005007600fc33e83e9009e01c49329669183100fe33e83e9063a0eac01f8047009f10a456240478cfa1a7c3788161106e48fc0078047084203ca023c00f098a3e6c1d38abb0d96552400a403f99c63e6c55f403b8cfa001401d83e9008e5a1c51b861b157d00ee007803b000a2bd4a45403b800a058441c878900c202dcaba805715ea200a00cc0cb0d3e0e6a002c061000a000c01d9575003202dc01f804f10721e2440180578ca61a545bf956b17cd013e00780fb0d0e559c1f8403f807e20e40b0403f8d4655d48778ac4807700640b088390f12018433e8005158a0fa401f924f000600641238061000a18940068bef0076058441c87890cfa0fcc0f6805b011217ec2c284088077006400180610cfa0014007956700c6027c562401980c2058441c80051962340cb7e8ac4800b003c3498677000a493c00c955703f5006692780050006189428b803b0032079423f92b12c8622dc02780a5254e03244a14019800a00ec97385170006189492780150cfa2bbc280801907d20654a5a8927129a055a01dd24f000619f402d8bc0800b003c9ff88390f12000c313803b048e00840f68057029213f4002948a80af000c01d8247004207b4313831f0326) (ReplayFast.packedGroup 6 0x66a0b9c029144105b60148a5682d700a4a324169805226c20b2c0291bb1056eab6800282b300a468e415792ba000a0a9c02908e9053601481ba829300a448e4147805257ca0a1cf7500050506014889e827b56f4001413b80520c1a09bc029224904d6014968a826743b4001412bad1e000a094d4490005047e0149602823743740014117ab9e000a08ad55500050446a548002821b3f2c001410ba842000a081d305000503fea0c800281fb0bcc00140fb8d12000a079c6e5000503c6375800281d700a453c40e5805229d2071c029068503860148c5281b700a40e140d98052264a06bc02913b9034e0148c58819f00a462b40c78bde000a062c5f30005030e01482bc818300a457b40bb8bea000a05cd2710005026e0148b44813300a4626409380523182043c02914a900de01b8003064e00c2036c68b000500de00180b9017617cc04392f320de00dc795803104aa415201bc03703ae420201bc003005202ec01886891db6519401b827920a900de0018087006200dc79582f3080100de04380c104fa000405c90a9006e036c049806d0142026a049c029000602e405d85f5010e1f442f9968b215a4bcc83780c104d641dc0e7827d00025194127870b0e1a1dbc38c91231062188c85240878052000c05c80bb018232d4833824f0be600c485486891b2e030c8409465016e021c13c9125026e0b047958001006e036410f809b20de01b4073870d05c20d3438c94b1013205b43b44087a102024c0438029000602e405d85f32d1642b42fa80208127000c01480b9017617cc2fa86c701265a2c0f980212159030e05b80030552419c06080b9017617cc0188229043a3cac8378e9105120bcc3e140c18052000c05c80bb0bea0af48408a21040a07c483340bba15602dc82a80290176507484040bb844a08bc115906f1e56019c83340b9800600c4854909906fa3cac05c82f300fd02e605d9081017242ac854909906fa3cac0b8909f071641bc0259067043a02da05dd099006242a41be8f2b16de415205cd09903d642a2051c14d00050286014941c813b2a7400140938126000c014803105e6272c263854d037e452204dc14720a9024e0498bd480c70ebc03580628127000c01882f313961bac363869301264b5444a8be117b608b409682b510662efc7e58df9126242b2049c00300620bcc4e583af0126293a04bd67d0005024e08f89ea811701aca93408980522e92043c1f317d5012634780028063000c34780b7000600c48b780490bea24346ca863d240200840f98b2e80a300a40ea4031800601242fa8ed3278e1f44028803103b203aa028d1ff00a2021c8f44075921a000a024c00300520124ab692710d661adc03a8395001e2a6400180492ada01d493886b30d6e003c8b7941f23fe07a43b9400f801e081203ac07523fd01268ff804900eb3e441be91e88093022403a8049000649c435980cb076658640864089800601d46fb91ff121a507c938868f0d661ad445e8437072a3124211920103d251f464d4049a3fe01f48f48049010f12ac8464075a3e247fc0b891e880e700a40df4071875e3e62030c003029a0bccade86b32ada161411e842e80bf000c0f9886327ce175c0cb405b824a1c0a02bc06b0561014ea0f8002808f31dc87882091e1100fe0fa809d215500a63468002804b05845b6401daaf6121a00acf9323d608248f940038006005400e806107d200940dc803e803b1b1c00a801d007d00561f4805f00e61a6400a884e80070fa4014824f00e6062c00a8115293a553c02f80d3012e000c0b28071137e552a014c3e9022a062c00a949d010d008e9a28af4802b005402d401d8052025a00ac0e107d201cc00e80150576017a00ac01d01c6005408a80730c2a015c04b8071137e552c4e6874f0a36056a00ec0e3001a008c00a8069035e21b4023805f012e00743054047835e01cc02781530de20de40db8216802b038c1f48073002a024c3748025037205bc02f401580c2008c04d807107d201cc06780470052017c50a964f05761e1c3c78069035e48fc3a98075026a03c4a8d8e7b0a360c8c02980150382057c46283752b1a055a03ac1af0afa027c09981c1070d015e04b86e70071009603a971500ea1b9c0018025007200fa012c07502ae062c01286970006015c05d8d1308ea0c8c0b28a6b01fe256a02bc18b0006145c02b861508ea046a03ac0a10116000c03a869700d2059c01f4075811602240ab812115ea0384a4784c7007e01d40268029014502860458089025a055c0908af50d6e1ba40df8d7d2ac2057c0708121291e0c142638074811702240ab812115ea017c34c93f70f220384353408982ae0484001808b00ea028460c81dd0f0e1e4c05c816f00d205a4044821481731ba415140a1807e00a4151408b800618940ab8121098e022c05c831b1dd6028428d80692b2e1f7495e9563103102e609681bf20ad028637480c08117055c263805f02ae048457a8003104e015c07180930545022620186e08007000c027c169000f06bc25d4003811215341f4804f0286016c34c82c52566022c0cc80070216000a003c0890a9a001a044c0cf00e2072c094404f809e021e01f805e809f017c0148047009e02e418e955f046a0cf41f4805b0316183c31581690dc5013e1f480470d2a016c02780a107fa021c04440a180b6))) (q (ReplayFast.packedGroup 6 0x60c245803322d5011602980b90d66012435a969100620e5423080750c7a024402240478a36147c2a781af00620f8425c403580ea011a013c075004e00d4021816502d6030c05c800d0d66011c7e98f18808f0baca8380e2806b009c0ac8031026e00d2013c075004e012406280b901e2056c67a804700d647aa013c075004e01f49798053009205ec8e4915d047e02ec02340278092009c04f805315ea01d405d85d7016e2fac67a89751a05027e05b809f030601d40298046813f0e5403a87770062014c05c84610385009e04f8075004e44aa04fc075001202dc11180271e9d02466558cb10c5a329a046d209239601d4748807d25e61bcc0bd9173126206340f78b7c80fb3a449798b3d0171010e0628048801f02e435b86b3009203140ad80b7001e010cb0985c523e5003e8e48395001e45c4149807b83e205ca03cd61308da060a030c9d124da12fa02cc0f10ad9011e0f48ce8808b481c01991ee808705fc0ff8f92807b00f47c7837d23c900f60b8847d1f1900d60158f9303fa47aa015c03307b23e32013c2e905d60b240a3401d8016006c03e858100560074b18806d034e00f406186b30faa016200ec01b005e009c4628035001601f42c0802b018e0ecc6fb80d502d6010c022807905da01ec38e81e1019a06bc00e81df01fa04bc06d807d10f2029c121899c808b00d400d802f004e23140d583b300860354005802b0646066cabb80bd035e122434b8061014a2bd403e812f01b6023443c824307da495c06c40438252034200ec053006202e405b8257167a3554120801d04a207a45b640358016006c03e80b2803b00c41ec8f7e8017002c00d8035003a00bc01388c500860e2c174404380a601d44e840358092002c00d801d81fa01fa005c091006a17e400d8027005623b400585a50d7e00d40218091019600bc1d980b3015206d4243894f0d82027c015801b026200bc05b801d11b6064c45a401d8252014c15b82e1089d002e01a80430122032c01783b3016603b4500801b004e00ac04f88b90d3e002c06481db0b3a04c400e801308f63efc32181110826011409d8129008e02dc51b82b7157e03941558e5e808b00bc00d80270086076c01580c906325a9400b401d806a032c01783b3016602442ce8043090e02b4022801c815b1b0c1248068808b032c01780df0056006c0218035076602cc054813101da002cabb80b9038a011c07e80448153006c013802b11da032c06486b30d6a1adc07885a5003a4abc0879576813f032c0178035076603e40594091806a00bc05f4043805e010c01a80be80b3074405b4043819600bc01a83b3008602ca022c8791339010e015802f0036009c01a85f911da016403a80fd025e01142eb80cb076603e40768487036a054c0c285a503da10ec0214059806a032c017804507662742022c01b005e009c46280cb006a004c08f8e9d008a039c05880912afe17e2022c02b003604a409780f10bae032c01780350766002c3358045129e1d24896856b0d7e03b42fc81850b4a07b402180b703ce0ebc15b8f2c808b00bc0658035076601142ad80b2808b04a4005801b005604bc43c80b7139600d4065802f0766004c08f965d25e6032402281df0bae04ac07c80ed0f76011c02181ef1319011607881b3036e253a021c0c3139602dc4ec8179013e058c06e820923b100d602c80270056006c2c1802f118a086405680f901da03d4021807b01de00d408f80750152175436d84be806b120c57a8219003600bc01388c5018e175c01580c905d203f40978045087600d2077c1af018e175c013802b003603240178487002604a408f812f0876140407740f58432006c0178027118a0bb2056c219003600bc01388c500b2002c05982e9026603d4176811f019200bc01580270036011406180ac81eb009c00d802f118a08641748059016603d4099c69b015103d6005802b003604c443c8219005e009c46282ed00b203ec4aa8af50266031c2eb80c9023e03be0228035811e00d2074c48502e903760b8837d1f05027e7c091d308fa475a02cc10b0196190402c400b81d203d406581bb005e002c3a3806d0d6e1acc1d985cd004e00ac00d858301ee006407780dd0b42587c04f8249037600bc06580e900161d1c1d9806d0d6603d407781b90b9a0374b0f81c881bb1adc35981850349002e01780cb03760ecc07480f7003206f400581c10d7e04f406e8142827b06f401780cb037603a407a80f701de0ecc2e280c7037e04f403941c9823e0bb20e1d5f719d1002e01780cb037603a407a80f701de0ecc2e280c70b52003400540dd896e03720e0c1bd019600bc0dd83b301d203d407b80ef0b8a031c0c285a90017081405b87ff001600cc1ec8f611e2a3e041098f6e801700dc255800a837f1acc35b80f101f611840c28031040a4dac13641bd805e032c0dd8059076506ee07b80ef016506e603a8013022b03f403940a98b82045407f83b105ba02a20dac6250bf1002e7ce800b233906c61f2806c815f05e40479162805300a41724003815e000a0bec02902f9006601480188027004c001408d80520232002c029000906b644a800281a300a406841ab86c2000a0d3d5a70005066e01492da833300a45854197862a000a0cac0290356000a0c5d2d5000505ee014832482f300a4188415582aa000a0bbc0030052) (q (ReplayFast.packedGroup 6 0x2dc1918be5005616a436380d3141630ac02380bb004207cc09093b51c5d011e0158a0b03ce2f9406983230242011c5be835b1779011e09083af001616a4081802b063a189c089812d1e5900ee316832317ca00ac0698a0b10de2afa004c03b0c5a16a40158931016e282c0f3812103f616a40048477008d002650583af016e079c09081fb0011011e0968f2e8077028c01d403f807e007e263801f26f100ee05b803b0c5a16a43638021005624c404b8a0b03e6048421093b5098e1eac3fe9379007f1b3c1a4403b816e011401f803b0b5204fc23b803b075e079c0fd8fb0807f00ec0fd8089008a00ac09081e7075e00260238fb100122d5401f909c808f3e9400490a2808b00ac06b403b8112025c04c802b01ae131c09080a301c2176c0f9917f006f20d4858403581460eba019ca0b03ce01c2004c1510011007616f8008801703ec00440038012002c01b80c5143e02cc2e28003003a00d401992671f020f648ea4035a33a0f647b740338012000c01b80c5143e075c05b821d1ec2002401b80c5143e000c01980451e4d00ce0048037018e053c41a401d8012000c01b80c5143e002c05985c51f3e467c05080b70446475a001c037018e031401d8009001600dc0628a1f00061d9c3b180330e69000e00480fd0012000c01b80c5143e04b4002803513962b24515801c800702dc0158009008e00dc0628a1f018e04b40028035145600740014035808e145c01a862902a60442023c115001100d600480fd0069010e5f2808b17b500d60048037018a002c50f80c701f601cc0968005007208145158035001203f40618179011e02bc1239164807757041c18ca2801700dc06280f7001606043cf84be8017002407e8009006e03140b6851701ee05dc3cf8a1f018e03ec0a08005025a06640cf800b139632cc001934b13b258ac1629039133900de004806d01e20452005c00901fa03140058005145600d605b801d83ce0ebc796400b80120314063800b01fa052420a80a10166171400480fd075e02dc0f38035003a3e7a005c009001603f43148073001a0552005c76727f61c9a000c00901fa004c0218047000201cc43c4001801204dc07980010316011c07e8195075e17b43e1803b0102002c1268ffd0512010c5159056806b3cb4841822320e100060048043002603f4039804700022f5452784c71e8d0006004803501fa004c0398043008e21e408587050f86012408e8001009600da01ac009006a03f400980730086011c43c82dd01e606c40d5404ba0ae413c44390508093011c009803b01e6013c0248c19024e021a024c2c51d0a2aaa023c009007603cc07e89cb13b2013c0b7899c808b002407e82b6807700ec9b74043801203f4096403b8012042c17080ff0b8600d60798da08063416c516904900ce0894822402b81fa0022013c02b006200bc009850f016e00d430a937103e60b6c3c787530fc6005c0c7911b012a009c0824035816e143c877805f0f562facb078b928057143c015804d0063004c0e3402f802625bc0b980130a1e2f6c67a95b5184200ac4ad8211060900ae0788039226d0096287812d005e02840128d7d069655743d5874d0f121f7c0c780950056025430a8bdb298e005c2188027194500ae30a858f00561e02012c0c30a1e02dc4e58025187a44c405540259396004c078851702ce046c4ec820d004a1e245758a04805f00bc0968d8900620d2c3d5878921de0b6c9b840319b12143c0f6834b0f661eac353874d29fa185437e402f825a3624287820520c6023c1a587ab0e9a1f7c877818f0c2a046404a802b802e009e43881e5075d0016096824f056e0014013802b0186021405b802f040a003c831402f849e06b40f38f23072a01fc2f69161054900ae00282b7025a021412780c300e64122013c9cb049e0adc05b8005055604b40618d89133a07bc12783ed0849001600280d6804b027402b4005856e093c0968089000a00940f782db0f1e1cfc01381e7075e052a013c073014608148214025800a01cc09682b70a820302002c0b7025a0adc044824f03de0b6c3c6880b004a045c0d680c3040a418c00293e102e5009616d878f0fc60ebc4388016803b048c0358383210900560cd8642801f300c03b4009804a002405c86b70d5201d4017967f001e010c015400f802a00740ad8205001d0076017967f004a002405c86b70d5201240298075043617e4005801d24da009cb1d400f802a00bc0298075001e0184018400f82b6030c007817f238e01ec8b64015801202e435b86b3009200d40628015026e019c0c44035a5e6014200ac015005f012400485c50076009405c86b70d5201d4015c157004f3a4407382e301c606bcb52929e804b002405c86b70d521acc03a805315ea012401380d502ca00942e2871d020e0e2c0a286431d22039c03e823d0b4a00bca6081af016e17e406f80e91aaa011c0464025ac0a12a2004c03502ca02dc004804507f600d405b802500920f94b02965c804b00d40b280c901721acc029837b00f200c40158395004a11b437e4045806a0684175403da976218c2bb8be0802b00f400a402581721acc02486b500a65a44012820500960074101402580a602e435980490d6a5a44018804502c200941c18099016e0aac8e2404580a602e435980490d6a5a44018839508c204e4022815b016e) (ReplayFast.packedGroup 6 0x1802d001200040068001001e007400f8aba80030194001802d00120074004813f000e00043638011001e04840058017001e02dc00280130f561e2416d81f304520094558401380060d24191801500aa2de2003c00919ba004c57a8001001e0484003401380120072000c009000233f2008c019001b000c005801b002e003c004802d003a002c001813f002202dc2eb802d19ba33b4090830b05b22de40068013194d00760158a068037000c004802d0056131c50340198006002c05b802d001e002400c81f31eca00ac50388351aad0066001800b005a33b200ac38919f9002e05180038056000c00880c70012281c0018011018e003c05b8009002a2aea001c02b0016000c05b8a650031000e001800b801e02dc55a80150056280a001c03b0016006c0078003016e255423780110bae01ac17a81090f960074015899c803b079c031401b95ea02dc0158019801e0adc0194017801e038405b80170022175c062806b05ea039200bc009019d004e00586290236043423f81550a2e05240d188a300320532004c0090026005c07040098002006c00b8009027e0112004c00f002e049405185a9025a00740108009012500761d780d6803702dc05180170b5200ac00080d9005204b407581e7075e00247968a312165005e015801b002e004c55a401b802e267401a80b70022006c31380a3002e003c4ce81e7003a065c0968d56803b028c09682b70039005e0158001025a02dc00d8013001e005c501802319b2131c0be4023802600ac007801b016e04b40008017024a00bc0124017824a028c00b8a11002b0ebc00a40178146189c008801d032e1c942d48009002e008631e90b2802f002c1d7800d002e2a044f785bb14150076039905703d20ebc4ff401b816e006c0158004803728dc00d80a30186003c092802b025a0074af19082803b028c0b480350029006e015800f002628d4092809b02e6030c09689b5004a01cc874401583ce007a005c00b0021004e015800f00b6003c05b801d0bb607cc9da85770002004c00a8021010601049e286a1071a0e5c25082db0f0e340c33d806f003500860078459016d00760f982f0802b004c2ed81f3276a15dc00a8041278a0e341cb92f905b61e3c3f184af092a340c00dc85b1022002436885b50b6e114c02e820f0352082a00ac80d101e1f8c3c894fe8027176c2bb806b080d003e05b800f0022008c0638be0801f003c00980a317b5004e00e8bd5002600540048bea802b00c400e8bd5002616a401b800f00222f6c00d86270056272c0cb81e7004e3ecc00a80211f3100c600e8bd5002616a401b8beb001200ac4e581e7006204d427d8fb28063477c5188f86803b00c401c854d0b520224363867b001254cc5c9802b139600dc0968073004e007482b4039807216a401dc5f9002100e60518022806f004401180bb005609cc4e5402397b6003e01c80370af2030c2c4820501120734008800b0bae003c5f591651c22004c0118bd5007a062c0f44039806e030c2c4820501120734008800b001e00e40c5806b22bd00e60088089006e07340618589040a003c8b286930af2175c01e84a722bd00de0188039001200dc5f0403980621b1c34980110016175c2c48039004200ec001818b00d600fc0ae8bbf0a1a2a1201fc06b0022175c2c4803f17aa145c02c851b0dae216c40392fd17c900fe00885d70a0e010a01dc03100722e4c0448be10cf654ca01cc6930022002c2eb803717c220cc5df803902ce01a45278bd5081600ac4e540378022002c2eb818b00d62f943249526806300045f5402d818a0042013c31d002202ec31381e7075e044c31e8fb2802300ac04b8011004e00144db40278022009c0968073056e416c0518a73044e281a013c10b0022272c01381251422280c3498ac70f56004406b812d016e064404b80730696410c1548030804f00444ce402197d608c40444011856a004200ec0051455004600e810b016e2fac0448011172600840f383af2a06583a010c10b17d602241948693012e2bd44ad80a326e1004609f801d0022025c5ea84c7030d0046008801d0112042c5f5800317c219ec00489468023004409f801d011202dc191934b02be025c5ea84c7025a293c039897720b5004604b8af5003a042c5f5869301122ccc05b80112b59007e2878100803b008404b8af5003a001e263801f13d2146c003401d812e00843498027016e2bd400e802d075e07cc0518cd8804f025c05b8af5004e0ebc0f38100806707e402b4027812e028ca1b8ce28043008404b8af5027e042c05b8ce9098e094c08087ab03ce0d2c0519315045e00da010c10b01250076a4786510ca63c0a00dc96b01110026004801b0c5a175c5f280b701a61b1c0158a0b0b5202ec010880916fa07cc00e93b505b61eac3c6880b03c61a9455f803f0696009c210401d8c5a2f94015899a803700743168be5003600242eb80d3016e2df40f382ab03de08cc3b687af069500760159386803700ac2d486c7271216a4004803b00360074015862d006602da00ec5a9001200ec00d862d016e079c023801d1d2218c406983291855006e015800b00fe02043e187050bda13ec00d8019051206749a6824d061221b40814047808e16cc1d78f70808f00ec316802b0b5218ac1d780b51f4a5804a558a4d1e5900ee01d862d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39061 : (runProg 6 (evenMask 217) (s39061,get4 s39061 0) p39061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h42 h56 h64 h75 h78 h84 h87 h90 h91 h98 h107 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u106 := (R u42 Z2136 42)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have good : Claims4 f s39061 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,Z6960,(R u1 Z5 1)⟩,⟨Z909,Z4887,(R Z7762 u28 28),Z909⟩,⟨Z1888,Z5535,Z1888,Z1888⟩,⟨Z2722,(R Z6342 u16 16),Z2722,Z2722⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4039 u56 56) u120 120),Z7123,(R Z192 u84 84)⟩,⟨Z1116,(R Z4997 u78 78),Z1116,Z1116⟩,⟨Z2069,Z5696,Z2069,Z2069⟩,⟨(R (R Z3092 u58 58) u64 64),Z6516,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4312 u90 90),(R Z7345 u98 98),(R u1 Z392 1)⟩,⟨(R Z1470 u30 30),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u42 Z2354 42) 62),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨Z3326,Z6710,Z3326,Z3326⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4722 u56 56) u120 120),Z7566,(R Z650 u78 78)⟩,⟨(R u65 Z1701 65),(R (R Z5310 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6114,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,(R Z6831 u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,(R Z6999 u28 28),(R u65 Z26 65)⟩,⟨Z974,(R (R Z4915 u78 78) u84 84),(R (R Z7812 u98 98) u108 108),Z974⟩,⟨Z1927,(R (R Z5574 u56 56) u120 120),Z1927,Z1927⟩,⟨(R u62 Z2792 62),Z6384,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z289,(R Z4097 u78 78),(R Z7154 u108 108),Z289⟩,⟨(R u7 Z1145 7),(R Z5034 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u42 Z2138 42),Z5737,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u62 Z3181 62),(R Z6560 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u42 Z456 42),Z4420,(R (R Z7413 u16 16) u28 28),(R u42 Z456 42)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2405,Z5976,Z2405,Z2405⟩,⟨Z3380,Z6735,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z739 71),(R Z4750 u78 78),(R Z7619 u108 108),(R u71 Z739 71)⟩,⟨(R Z1789 u43 43),(R Z5346 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2608,Z6168,Z2608,Z2608⟩,⟨Z3609,(R Z6861 u98 98),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,Z7066,(R u1 Z42 1)⟩,⟨Z1047,(R (R Z4940 u78 78) u90 90),Z1047,Z1047⟩,⟨(R Z1976 u98 98),Z5625,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),Z6430,(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4162 u84 84),(R (R Z7200 u16 16) u75 75),(R u7 Z316 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5053 u78 78) u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R Z5825 u56 56) u120 120),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R u126 Z3208 126),(R Z6602 u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z548,(R (R Z4544 u56 56) u120 120),(R Z7468 u16 16),Z548⟩,⟨(R u91 Z1598 91),Z5233,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u107 Z2438 107),Z6012,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3439,(R Z6764 u16 16),Z3439,Z3439⟩⟩,⟨⟨(R Z808 u78 78),(R Z4791 u90 90),(R Z7683 u108 108),(R Z808 u78 78)⟩,⟨Z1824,(R Z5371 u90 90),Z1824,Z1824⟩,⟨Z2645,(R Z6232 u75 75),Z2645,Z2645⟩,⟨Z3644,Z6889,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,Z7083,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1095,(R (R (R Z4976 u56 56) u78 78) u120 120),Z1095,Z1095⟩,⟨(R u71 Z2016 71),(R (R Z5651 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z6476,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4263 u90 90),(R (R Z7287 u75 75) u108 108),(R u7 Z340 7)⟩,⟨(R u91 Z1372 91),(R (R Z5081 u84 84) u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2316,Z5846,Z2316,Z2316⟩,⟨(R Z3260 u123 123),Z6652,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z602,(R (R Z4664 u56 56) u120 120),Z7516,Z602⟩,⟨Z1650,(R Z5288 u117 117),Z1650,Z1650⟩,⟨Z2489,Z6054,Z2489,Z2489⟩,⟨Z3500,(R Z6798 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z849 65),Z4842,Z7732,(R u65 Z849 65)⟩,⟨Z1850,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1850,Z1850⟩,⟨Z2676,(R Z6294 u16 16),Z2676,Z2676⟩,⟨Z3710,(R Z6916 u75 75),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,Z6969,(R u1 Z13 1)⟩,⟨(R Z915 u90 90),Z4897,(R Z7767 u28 28),(R Z915 u90 90)⟩,⟨Z1897,Z5540,Z1897,Z1897⟩,⟨Z2735,Z6352,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4058 u78 78) u90 90),(R Z7128 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R Z5004 u78 78),Z1123,Z1123⟩,⟨(R Z2079 u120 120),(R (R Z5705 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3115,Z6526,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z418 65),Z4391,(R Z7360 u28 28),(R u65 Z418 65)⟩,⟨Z1481,(R Z5167 u84 84),Z1481,Z1481⟩,⟨(R u62 Z2362 62),(R Z5923 u98 98),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3341,(R Z6716 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4732,Z7586,(R (R Z675 u16 16) u30 30)⟩,⟨Z1713,(R Z5328 u90 90),Z1713,Z1713⟩,⟨Z2560,Z6127,Z2560,Z2560⟩,⟨Z3564,Z6837,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3822,(R Z7032 u108 108),(R u65 Z30 65)⟩,⟨Z982,(R (R Z4920 u78 78) u84 84),(R Z7837 u108 108),Z982⟩,⟨Z1934,Z5580,Z1934,Z1934⟩,⟨(R u126 Z2818 126),Z6400,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z296,(R (R (R Z4110 u56 56) u78 78) u120 120),(R Z7163 u108 108),Z296⟩,⟨Z1182,(R (R Z5038 u78 78) u117 117),Z1182,Z1182⟩,⟨(R u42 Z2149 42),Z5746,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u126 Z3195 126),(R Z6568 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4452,(R (R Z7430 u16 16) u108 108),(R (R Z487 u78 78) u90 90)⟩,⟨Z1557,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1557,Z1557⟩,⟨(R Z2423 u43 43),Z5986,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3386,Z6741,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),(R Z4762 u84 84),Z7630,(R u71 Z751 71)⟩,⟨(R u107 Z1796 107),(R Z5351 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2613,(R Z6184 u75 75),Z2613,Z2613⟩,⟨Z3614,(R Z6870 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R Z7071 u16 16),(R u65 Z63 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z4946 u78 78) u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u7 Z1986 7),Z5633,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z6440,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4176 u84 84) u117 117),(R (R Z7217 u28 28) u75 75),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5057 u84 84) u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u42 Z2256 42),Z5831,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3228,(R (R Z6616 u98 98) u108 108),Z3228,Z3228⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4632,(R (R Z7479 u16 16) u108 108),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5245,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2446 107),Z6022,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3447,(R Z6780 u16 16),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4795 u90 90) u117 117),(R (R Z7693 u28 28) u108 108),(R u1 Z814 1)⟩,⟨Z1828,(R (R Z5393 u90 90) u117 117),Z1828,Z1828⟩,⟨Z2652,Z6248,Z2652,Z2652⟩,⟨Z3651,(R Z6893 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z161,(R Z3975 u78 78),(R Z7091 u108 108),Z161⟩,⟨(R Z1102 u30 30),(R Z4980 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2022 71),Z5661,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),Z6486,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4284 u90 90),(R Z7293 u16 16),(R u71 Z362 71)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R Z5102 u84 84),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2325,(R (R Z5851 u56 56) u120 120),Z2325,Z2325⟩,⟨(R u126 Z3294 126),Z6666,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z609,(R (R Z4683 u56 56) u120 120),Z7521,Z609⟩,⟨Z1656,Z5292,Z1656,Z1656⟩,⟨(R Z2501 u108 108),(R Z6064 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3506,Z6805,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z856 65),Z4847,(R (R Z7743 u28 28) u98 98),(R u65 Z856 65)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2686,(R Z6306 u16 16),Z2686,Z2686⟩,⟨Z3733,(R Z6932 u16 16),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,Z6980,(R u1 Z17 1)⟩,⟨(R Z938 u27 27),(R (R Z4902 u56 56) u120 120),(R Z7787 u108 108),(R Z938 u27 27)⟩,⟨Z1919,(R Z5562 u117 117),Z1919,Z1919⟩,⟨Z2744,Z6359,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4067 u78 78),(R Z7135 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R (R Z5008 u78 78) u117 117),Z1127,Z1127⟩,⟨Z2083,Z5727,Z2083,Z2083⟩,⟨Z3124,(R Z6536 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z431 65),(R Z4408 u117 117),(R Z7392 u108 108),(R u65 Z431 65)⟩,⟨Z1495,(R Z5171 u84 84),Z1495,Z1495⟩,⟨(R u62 Z2368 62),Z5958,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3355,(R Z6721 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z705,(R Z4737 u78 78),(R Z7591 u28 28),Z705⟩,⟨(R u42 Z1726 42),(R (R Z5336 u90 90) u117 117),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2581 u58 58),(R Z6138 u98 98),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3570,(R Z6843 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R Z7042 u75 75),(R u65 Z34 65)⟩,⟨(R Z992 u28 28),(R Z4929 u78 78),Z7848,(R Z992 u28 28)⟩,⟨Z1943,(R (R Z5584 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2842,(R Z6410 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z305 7),(R Z4116 u78 78),(R Z7168 u108 108),(R u7 Z305 7)⟩,⟨(R Z1205 u56 56),(R Z5042 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z5751 u56 56) u120 120),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u126 Z3200 126),Z6580,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4468,(R (R Z7446 u16 16) u28 28),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1579 u27 27),(R (R Z5204 u90 90) u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u107 Z2428 107),Z5994,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3424,(R (R Z6749 u16 16) u75 75),Z3424,Z3424⟩⟩,⟨⟨Z794,Z4771,Z7641,Z794⟩,⟨(R u107 Z1808 107),(R Z5357 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2630,(R (R Z6196 u28 28) u75 75),Z2630,Z2630⟩,⟨Z3618,(R Z6879 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R Z7075 u16 16),(R u65 Z69 65)⟩,⟨Z1077,(R (R Z4950 u78 78) u90 90),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5637,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2943 57),Z6452,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4197,(R (R Z7240 u75 75) u98 98),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R Z5068 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2260,(R (R Z5835 u56 56) u120 120),Z2260,Z2260⟩,⟨(R Z3232 u64 64),(R Z6628 u98 98),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z586,(R (R Z4639 u56 56) u120 120),(R Z7497 u108 108),Z586⟩,⟨Z1635,(R (R Z5255 u56 56) u120 120),Z1635,Z1635⟩,⟨(R Z2475 u64 64),Z6031,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3455,(R (R Z6785 u16 16) u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z825 1),Z4814,(R Z7701 u108 108),(R u1 Z825 1)⟩,⟨Z1832,(R Z5397 u90 90),Z1832,Z1832⟩,⟨(R Z2661 u123 123),(R Z6264 u98 98),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3665,(R Z6897 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z165,(R Z3988 u90 90),(R Z7103 u108 108),Z165⟩,⟨Z1106,(R Z4986 u78 78),Z1106,Z1106⟩,⟨Z2041,Z5685,Z2041,Z2041⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6496 u28 28),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4296 u90 90),(R Z7300 u16 16),(R u71 Z366 71)⟩,⟨(R u91 Z1427 91),(R (R Z5111 u84 84) u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2339,(R Z5859 u117 117),Z2339,Z2339⟩,⟨(R Z3315 u120 120),Z6682,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z623,(R (R Z4699 u56 56) u120 120),(R (R Z7527 u28 28) u108 108),Z623⟩,⟨(R u1 Z1663 1),Z5297,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u108 108),Z6084,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3519,(R Z6814 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z877,(R Z4879 u117 117),(R Z7749 u28 28),Z877⟩,⟨(R Z1869 u108 108),Z5514,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2695,(R (R Z6320 u16 16) u98 98),Z2695,Z2695⟩,⟨Z3741,(R Z6937 u16 16),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R (R Z6993 u28 28) u98 98),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),(R (R Z4908 u78 78) u84 84),(R (R Z7799 u98 98) u108 108),(R u91 Z958 91)⟩,⟨(R Z1923 u117 117),(R (R Z5569 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2780 62),(R Z6370 u98 98),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z268,(R Z4079 u78 78),(R Z7147 u98 98),Z268⟩,⟨(R u7 Z1137 7),(R Z5029 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5732,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6548 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u42 Z447 42),Z4414,(R Z7400 u16 16),(R u42 Z447 42)⟩,⟨Z1499,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1499,Z1499⟩,⟨(R (R Z2396 u78 78) u106 106),Z5968,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3373,Z6729,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R Z4745 u78 78),(R Z7595 u28 28),(R u7 Z722 7)⟩,⟨Z1735,(R Z5340 u90 90),Z1735,Z1735⟩,⟨Z2590,(R Z6154 u108 108),Z2590,Z2590⟩,⟨Z3594,(R Z6852 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R Z7053 u16 16),(R u1 Z38 1)⟩,⟨Z1038,(R Z4935 u78 78),Z1038,Z1038⟩,⟨(R Z1972 u98 98),(R (R Z5595 u56 56) u120 120),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2868,(R Z6420 u98 98),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4126 u84 84) u90 90),(R (R (R Z7192 u16 16) u28 28) u75 75),(R u7 Z311 7)⟩,⟨Z1222,(R Z5046 u78 78),Z1222,Z1222⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z5819 u117 117),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R u126 Z3204 126),Z6592,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4524,(R (R Z7461 u16 16) u98 98),(R (R Z517 u27 27) u43 43)⟩,⟨Z1589,Z5224,Z1589,Z1589⟩,⟨(R u107 Z2433 107),Z6002,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3430,(R (R Z6754 u28 28) u75 75),Z3430,Z3430⟩⟩,⟨⟨Z804,Z4783,(R Z7651 u28 28),Z804⟩,⟨Z1820,(R Z5366 u90 90),Z1820,Z1820⟩,⟨Z2637,(R Z6216 u75 75),Z2637,Z2637⟩,⟨Z3635,Z6885,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R Z7079 u16 16),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1083,(R Z4971 u78 78),Z1083,Z1083⟩,⟨(R u71 Z2007 71),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R Z6464 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R (R Z4244 u56 56) u120 120),(R (R Z7255 u28 28) u75 75),Z334⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5072 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,(R (R Z5840 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3247,Z6642,Z3247,Z3247⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4647,(R Z7508 u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1641,Z5262,Z1641,Z1641⟩,⟨(R (R Z2480 u16 16) u64 64),Z6046,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3489,(R Z6792 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4823 u56 56) u120 120),(R Z7714 u108 108),(R u65 Z840 65)⟩,⟨Z1836,(R Z5402 u90 90),Z1836,Z1836⟩,⟨Z2668,(R Z6280 u108 108),Z2668,Z2668⟩,⟨Z3691,(R (R Z6902 u16 16) u75 75),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4018,(R Z7114 u108 108),(R Z188 u84 84)⟩,⟨Z1110,(R Z4990 u78 78),Z1110,Z1110⟩,⟨Z2057,(R (R Z5690 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u57 Z3020 57),Z6506,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7322 u28 28),(R u71 Z370 71)⟩,⟨Z1447,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1447,Z1447⟩,⟨Z2346,(R Z5865 u117 117),Z2346,Z2346⟩,⟨Z3321,(R Z6698 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z644,(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z7541 u98 98),Z644⟩,⟨(R u1 Z1677 1),(R (R Z5304 u56 56) u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2512 57),Z6100,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3530,(R Z6825 u108 108),Z3530,Z3530⟩⟩,⟨⟨Z885,Z4883,(R Z7754 u28 28),Z885⟩,⟨Z1876,Z5520,Z1876,Z1876⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6332 u16 16),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3756,(R (R Z6942 u16 16) u108 108),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R Z6961 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4891 u56 56) u120 120),(R (R Z7763 u28 28) u108 108),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,Z5537,Z1893,Z1893⟩,⟨Z2723,(R Z6344 u16 16),Z2723,Z2723⟩⟩,⟨⟨Z194,(R (R Z4040 u56 56) u120 120),(R Z7124 u108 108),Z194⟩,⟨Z1118,(R (R Z4998 u78 78) u117 117),Z1118,Z1118⟩,⟨Z2071,(R (R Z5699 u56 56) u120 120),Z2071,Z2071⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6518 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4371,(R Z7349 u108 108),(R u1 Z398 1)⟩,⟨(R Z1471 u30 30),(R Z5146 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2356 62),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3328,Z6712,Z3328,Z3328⟩⟩,⟨⟨Z651,(R (R Z4723 u56 56) u120 120),(R Z7568 u28 28),Z651⟩,⟨(R u65 Z1703 65),(R (R Z5311 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6118,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,Z6832,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3813,(R Z7005 u108 108),(R u65 Z27 65)⟩,⟨Z976,(R (R (R Z4917 u78 78) u84 84) u117 117),(R (R Z7813 u98 98) u108 108),Z976⟩,⟨Z1928,Z5576,Z1928,Z1928⟩,⟨(R Z2795 u56 56),(R Z6386 u108 108),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z292,(R Z4098 u78 78),Z7156,Z292⟩,⟨(R u7 Z1146 7),(R Z5035 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u42 Z2140 42),(R (R Z5740 u56 56) u120 120),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u62 Z3182 62),(R Z6562 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u42 Z458 42),Z4428,(R Z7416 u16 16),(R u42 Z458 42)⟩,⟨Z1553,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1553,Z1553⟩,⟨Z2411,Z5978,Z2411,Z2411⟩,⟨Z3382,Z6737,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),(R Z4751 u84 84),Z7621,(R u71 Z740 71)⟩,⟨(R Z1790 u43 43),(R Z5347 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2610 u98 98),(R Z6172 u75 75),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3610,Z6864,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7068 u16 16),(R u1 Z44 1)⟩,⟨Z1049,(R (R Z4941 u78 78) u90 90),Z1049,Z1049⟩,⟨Z1977,(R (R Z5629 u56 56) u120 120),Z1977,Z1977⟩,⟨(R (R Z2876 u87 87) u120 120),Z6432,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4168 u84 84),(R Z7204 u75 75),(R u7 Z317 7)⟩,⟨Z1235,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1235,Z1235⟩,⟨(R u42 Z2253 42),(R Z5828 u117 117),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u126 Z3209 126),(R Z6604 u98 98),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z550,Z4548,(R Z7469 u16 16),Z550⟩,⟨(R Z1603 u87 87),Z5234,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u107 Z2439 107),(R Z6014 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3443,(R Z6775 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z809,(R Z4792 u90 90),(R Z7684 u108 108),Z809⟩,⟨Z1825,(R Z5372 u90 90),Z1825,Z1825⟩,⟨Z2646,(R Z6236 u16 16),Z2646,Z2646⟩,⟨Z3645,Z6890,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u84 84),Z7084,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1097 u30 30),(R Z4977 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2018 71),Z5656,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),(R Z6478 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4264 u90 90),(R (R Z7288 u75 75) u108 108),(R u7 Z341 7)⟩,⟨(R u91 Z1378 91),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2318,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2318,Z2318⟩,⟨(R Z3263 u123 123),Z6656,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z603,Z4666,Z7517,Z603⟩,⟨Z1653,(R (R Z5289 u56 56) u120 120),Z1653,Z1653⟩,⟨Z2490,Z6056,Z2490,Z2490⟩,⟨Z3501,Z6800,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z851 65),Z4843,(R Z7739 u28 28),(R u65 Z851 65)⟩,⟨Z1851,(R Z5411 u90 90),Z1851,Z1851⟩,⟨Z2680,(R Z6296 u16 16),Z2680,Z2680⟩,⟨Z3713,(R Z6917 u16 16),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R Z6972 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4898 u56 56) u117 117) u120 120),(R Z7768 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1898,Z5541,Z1898,Z1898⟩,⟨Z2738,Z6354,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4059 u78 78) u90 90),(R Z7131 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R Z5005 u78 78),Z1124,Z1124⟩,⟨(R Z2080 u120 120),(R (R Z5706 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3118 u108 108) u123 123),Z6528,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z421 65),Z4392,(R Z7366 u108 108),(R u65 Z421 65)⟩,⟨Z1485,(R (R Z5168 u84 84) u117 117),Z1485,Z1485⟩,⟨(R u62 Z2364 62),Z5947,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3351,Z6718,Z3351,Z3351⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4733 u78 78) u84 84),(R Z7588 u28 28),(R (R Z676 u16 16) u30 30)⟩,⟨(R u42 Z1714 42),(R Z5329 u90 90),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2567,(R Z6130 u28 28),Z2567,Z2567⟩,⟨Z3566,Z6838,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R Z7033 u108 108),(R u65 Z31 65)⟩,⟨Z983,(R (R Z4921 u78 78) u90 90),(R Z7838 u108 108),Z983⟩,⟨Z1936,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1936,Z1936⟩,⟨Z2825,Z6404,Z2825,Z2825⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4111 u56 56) u78 78) u120 120),Z7165,(R Z297 u78 78)⟩,⟨Z1193,(R (R (R Z5039 u56 56) u78 78) u120 120),Z1193,Z1193⟩,⟨(R u42 Z2151 42),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3197 126),(R Z6572 u98 98),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4458 u56 56) u120 120),(R (R Z7434 u16 16) u28 28),(R (R Z488 u78 78) u106 106)⟩,⟨Z1563,(R Z5197 u90 90),Z1563,Z1563⟩,⟨(R Z2424 u43 43),Z5988,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3388,Z6743,Z3388,Z3388⟩⟩,⟨⟨(R Z754 u75 75),(R (R (R Z4765 u56 56) u84 84) u120 120),Z7632,(R Z754 u75 75)⟩,⟨Z1797,(R Z5352 u90 90),Z1797,Z1797⟩,⟨Z2619,(R Z6188 u75 75),Z2619,Z2619⟩,⟨Z3615,(R Z6874 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R (R Z7072 u16 16) u28 28),(R u65 Z64 65)⟩,⟨(R Z1074 u117 117),(R (R Z4947 u78 78) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1987 7),(R Z5634 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),Z6442,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7225 u75 75),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5059 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u42 Z2257 42),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3229,(R Z6620 u98 98),Z3229,Z3229⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4636 u117 117),(R (R Z7484 u16 16) u108 108),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5247,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2451,Z6026,Z2451,Z2451⟩,⟨Z3451,(R Z6781 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4796 u56 56) u90 90) u120 120),(R Z7694 u28 28),(R u1 Z817 1)⟩,⟨Z1829,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1829,Z1829⟩,⟨Z2655,Z6252,Z2655,Z2655⟩,⟨Z3653,Z6894,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z162,(R Z3976 u78 78),Z7096,Z162⟩,⟨Z1103,(R Z4983 u78 78),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z5680,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6488,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4286 u90 90),(R Z7295 u16 16),(R u71 Z363 71)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R Z5107 u84 84),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2332,Z5852,Z2332,Z2332⟩,⟨(R u126 Z3302 126),Z6672,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z615,(R (R Z4684 u56 56) u120 120),(R (R Z7523 u28 28) u98 98),Z615⟩,⟨Z1657,(R Z5294 u117 117),Z1657,Z1657⟩,⟨(R Z2502 u108 108),Z6068,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3509,Z6807,Z3509,Z3509⟩⟩,⟨⟨Z859,Z4848,(R (R (R Z7744 u28 28) u98 98) u108 108),Z859⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R (R Z5416 u56 56) u90 90) u120 120),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2689 u56 56),(R Z6308 u16 16),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3735,(R Z6934 u16 16),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R Z6984 u98 98),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4904 u78 78) u84 84),(R Z7791 u108 108),Z940⟩,⟨(R Z1920 u117 117),(R (R Z5563 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2745,Z6360,Z2745,Z2745⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4068 u78 78),(R Z7141 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1128,Z1128⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z5729 u56 56) u120 120),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6538 u28 28) u98 98),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4410 u56 56) u120 120),(R Z7393 u108 108),(R Z436 u75 75)⟩,⟨Z1496,(R Z5172 u84 84),Z1496,Z1496⟩,⟨(R u126 Z2377 126),Z5960,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3357,Z6722,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R Z4738 u78 78),(R Z7592 u28 28),(R u7 Z716 7)⟩,⟨(R u42 Z1729 42),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2582 u58 58),Z6144,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3589,(R (R Z6844 u28 28) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3835,(R (R Z7043 u28 28) u75 75),Z35⟩,⟨(R Z996 u28 28),(R Z4930 u78 78),(R Z7849 u108 108),(R Z996 u28 28)⟩,⟨Z1954,(R (R Z5585 u56 56) u120 120),Z1954,Z1954⟩,⟨(R Z2848 u56 56),(R Z6412 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4119 u78 78),(R Z7169 u108 108),(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),(R (R Z5043 u78 78) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u42 Z2161 42) u58 58),Z5752,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u126 Z3201 126),Z6584,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4486,(R (R (R Z7449 u16 16) u28 28) u108 108),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u91 Z1580 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2429,Z5996,Z2429,Z2429⟩,⟨Z3425,(R Z6750 u75 75),Z3425,Z3425⟩⟩,⟨⟨Z801,Z4777,(R Z7645 u28 28),Z801⟩,⟨Z1814,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1814,Z1814⟩,⟨Z2632,(R Z6200 u75 75),Z2632,Z2632⟩,⟨Z3619,(R Z6880 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3878,(R Z7076 u16 16),(R Z87 u98 98)⟩,⟨Z1079,(R (R Z4951 u78 78) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R (R Z5640 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2944 57),(R Z6456 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4240 u117 117),(R (R Z7244 u75 75) u108 108),(R u71 Z329 71)⟩,⟨Z1296,(R (R Z5069 u84 84) u117 117),Z1296,Z1296⟩,⟨Z2261,(R (R Z5836 u56 56) u120 120),Z2261,Z2261⟩,⟨(R Z3233 u64 64),Z6632,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z589,(R (R Z4640 u56 56) u120 120),Z7499,Z589⟩,⟨Z1637,Z5256,Z1637,Z1637⟩,⟨(R (R Z2477 u16 16) u64 64),Z6032,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3456,(R Z6788 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z827 1),Z4815,(R Z7705 u98 98),(R u1 Z827 1)⟩,⟨Z1833,(R Z5398 u90 90),Z1833,Z1833⟩,⟨(R Z2663 u123 123),Z6268,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3668,Z6898,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z166,Z3995,Z7105,Z166⟩,⟨Z1107,(R (R Z4987 u78 78) u117 117),Z1107,Z1107⟩,⟨Z2052,Z5686,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6498,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4301 u56 56) u90 90) u120 120),(R Z7302 u16 16),(R u71 Z367 71)⟩,⟨(R u91 Z1430 91),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2342,(R (R Z5860 u56 56) u120 120),Z2342,Z2342⟩,⟨Z3317,Z6688,Z3317,Z3317⟩⟩,⟨⟨Z625,(R (R Z4700 u56 56) u120 120),(R Z7528 u28 28),Z625⟩,⟨(R u1 Z1666 1),(R (R Z5300 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2506 u108 108),Z6092,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3521,Z6816,Z3521,Z3521⟩⟩,⟨⟨Z879,(R (R Z4880 u56 56) u120 120),(R (R Z7750 u28 28) u108 108),Z879⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5517 u117 117),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2700,(R Z6322 u16 16),Z2700,Z2700⟩,⟨Z3753,(R (R Z6938 u16 16) u98 98),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R Z6995 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4910 u78 78) u84 84),(R Z7801 u98 98),(R (R Z966 u84 84) u87 87)⟩,⟨Z1924,Z5570,Z1924,Z1924⟩,⟨(R u62 Z2781 62),Z6374,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z269,(R Z4090 u78 78),(R (R Z7148 u98 98) u108 108),Z269⟩,⟨(R u7 Z1139 7),(R Z5030 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5734 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6550 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u42 Z450 42),Z4416,(R Z7404 u16 16),(R u42 Z450 42)⟩,⟨(R u126 Z1530 126),(R Z5181 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,(R Z5970 u16 16),Z2401,Z2401⟩,⟨Z3375,(R Z6731 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4747 u78 78) u117 117),(R Z7596 u28 28),(R u7 Z723 7)⟩,⟨Z1765,(R Z5341 u90 90),Z1765,Z1765⟩,⟨Z2593,Z6160,Z2593,Z2593⟩,⟨Z3595,(R Z6856 u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,Z7057,(R u1 Z39 1)⟩,⟨Z1041,(R Z4936 u78 78),Z1041,Z1041⟩,⟨(R Z1973 u98 98),Z5596,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2872 u117 117) u120 120),Z6422,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4128 u84 84) u90 90),(R (R Z7195 u16 16) u75 75),(R u7 Z312 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5048 u56 56) u78 78) u120 120),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R Z5820 u56 56) u120 120),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3205 126),Z6594,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4536,(R (R Z7463 u16 16) u98 98),(R (R Z518 u27 27) u43 43)⟩,⟨(R u91 Z1591 91),Z5227,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u107 Z2434 107),Z6004,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3433,(R (R Z6756 u75 75) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R Z805 u78 78),(R Z4785 u90 90),(R Z7656 u108 108),(R Z805 u78 78)⟩,⟨Z1821,(R Z5367 u90 90),Z1821,Z1821⟩,⟨Z2640,(R (R Z6218 u75 75) u108 108),Z2640,Z2640⟩,⟨Z3639,(R Z6886 u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R Z7080 u16 16),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z4972 u78 78),Z1088,Z1088⟩,⟨(R u71 Z2010 71),(R Z5648 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6466,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z4246,(R (R Z7261 u75 75) u108 108),(R u7 Z335 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5074 u84 84) u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2304,Z5842,Z2304,Z2304⟩,⟨Z3257,Z6644,Z3257,Z3257⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4648,Z7510,(R (R Z596 u75 75) u108 108)⟩,⟨Z1643,(R (R Z5265 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2482,Z6048,Z2482,Z2482⟩,⟨Z3491,Z6793,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z843 65),Z4825,(R Z7719 u108 108),(R u65 Z843 65)⟩,⟨Z1837,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1837,Z1837⟩,⟨Z2670,Z6284,Z2670,Z2670⟩,⟨Z3696,(R Z6904 u75 75),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z189,Z4019,(R Z7118 u28 28),Z189⟩,⟨Z1113,(R Z4991 u78 78),Z1113,Z1113⟩,⟨Z2058,Z5691,Z2058,Z2058⟩,⟨(R u57 Z3029 57),Z6508,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z386,(R Z4308 u90 90),(R Z7328 u108 108),Z386⟩,⟨Z1461,(R Z5125 u84 84),Z1461,Z1461⟩,⟨Z2347,(R (R Z5866 u56 56) u120 120),Z2347,Z2347⟩,⟨Z3322,(R Z6700 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7553 u108 108),(R Z646 u78 78)⟩,⟨(R u1 Z1678 1),Z5306,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2518 57),Z6108,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,Z6827,Z3531,Z3531⟩⟩,⟨⟨Z887,Z4884,(R Z7756 u28 28),Z887⟩,⟨Z1877,Z5525,Z1877,Z1877⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6334 u16 16) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3757,(R Z6945 u16 16),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R Z6963 u98 98),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4893,(R (R Z7764 u28 28) u108 108),(R (R Z912 u84 84) u90 90)⟩,⟨Z1894,(R Z5538 u117 117),Z1894,Z1894⟩,⟨Z2729,(R Z6348 u16 16),Z2729,Z2729⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4042,Z7126,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R (R (R Z4999 u56 56) u78 78) u120 120),Z1119,Z1119⟩,⟨Z2074,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2074,Z2074⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6520 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4372,Z7351,(R u1 Z404 1)⟩,⟨(R Z1472 u30 30),(R Z5147 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2358 62),(R Z5871 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3333,Z6713,Z3333,Z3333⟩⟩,⟨⟨Z657,(R (R Z4724 u56 56) u120 120),(R Z7578 u28 28),Z657⟩,⟨(R u65 Z1704 65),Z5312,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6124,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z6833,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3816,(R Z7023 u108 108),(R u65 Z28 65)⟩,⟨Z977,(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),(R Z7823 u108 108),Z977⟩,⟨Z1930,(R Z5577 u117 117),Z1930,Z1930⟩,⟨(R u126 Z2815 126),Z6392,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4104 u78 78),Z7158,(R Z294 u78 78)⟩,⟨(R u7 Z1148 7),(R Z5036 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u42 Z2143 42),Z5741,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u62 Z3191 62),(R Z6564 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u42 Z459 42),Z4439,(R (R Z7419 u16 16) u108 108),(R u42 Z459 42)⟩,⟨Z1555,(R (R Z5189 u84 84) u117 117),Z1555,Z1555⟩,⟨Z2415,Z5980,Z2415,Z2415⟩,⟨Z3384,(R Z6738 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4752 u84 84) u90 90),(R Z7627 u108 108),(R u71 Z745 71)⟩,⟨(R Z1791 u43 43),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2611 u98 98),(R (R Z6176 u16 16) u75 75),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3611,(R Z6865 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7069 u16 16),(R u1 Z45 1)⟩,⟨Z1054,(R (R Z4944 u78 78) u90 90),Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z5630,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6434 u108 108),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4170 u84 84),(R (R Z7211 u75 75) u108 108),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5055 u56 56) u78 78) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2254 42),(R (R Z5829 u56 56) u120 120),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u126 Z3210 126),(R Z6608 u98 98),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z555,Z4623,(R (R Z7470 u16 16) u108 108),Z555⟩,⟨Z1606,Z5241,Z1606,Z1606⟩,⟨(R u107 Z2440 107),(R Z6016 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3445,Z6777,Z3445,Z3445⟩⟩,⟨⟨(R Z810 u78 78),(R Z4793 u90 90),(R (R Z7689 u28 28) u98 98),(R Z810 u78 78)⟩,⟨Z1826,(R Z5390 u90 90),Z1826,Z1826⟩,⟨Z2649,Z6240,Z2649,Z2649⟩,⟨Z3647,(R Z6891 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z3931,(R Z7085 u28 28),Z141⟩,⟨(R Z1098 u30 30),(R Z4978 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2019 71),(R Z5659 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),(R Z6480 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4272 u90 90),(R (R Z7289 u75 75) u108 108),(R u7 Z344 7)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5086 u84 84) u90 90),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2319,(R Z5849 u117 117),Z2319,Z2319⟩,⟨(R u126 Z3291 126),(R Z6660 u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z605,(R Z4680 u117 117),(R Z7518 u108 108),Z605⟩,⟨Z1654,Z5290,Z1654,Z1654⟩,⟨Z2495,Z6058,Z2495,Z2495⟩,⟨Z3503,(R Z6802 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z853 65),(R Z4845 u117 117),(R (R Z7741 u28 28) u98 98),(R u65 Z853 65)⟩,⟨Z1854,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1854,Z1854⟩,⟨Z2681,(R Z6300 u16 16),Z2681,Z2681⟩,⟨Z3715,Z6920,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,Z6976,(R u1 Z15 1)⟩,⟨Z917,(R Z4900 u117 117),(R (R Z7772 u98 98) u108 108),Z917⟩,⟨Z1899,Z5559,Z1899,Z1899⟩,⟨Z2740,Z6356,Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4060 u78 78) u90 90),(R Z7132 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R Z5006 u78 78),Z1125,Z1125⟩,⟨(R Z2081 u120 120),Z5707,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3120 u108 108) u123 123),Z6530,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z422 65),Z4397,(R Z7384 u108 108),(R u65 Z422 65)⟩,⟨Z1487,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1487,Z1487⟩,⟨(R u62 (R u42 Z2365 42) 62),Z5954,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,⟨Z3352,Z6719,Z3352,Z3352⟩⟩,⟨⟨(R Z677 u30 30),(R Z4734 u78 78),(R (R Z7589 u28 28) u98 98),(R Z677 u30 30)⟩,⟨(R u42 Z1720 42),(R Z5332 u90 90),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2576,(R Z6132 u28 28),Z2576,Z2576⟩,⟨Z3568,(R (R Z6840 u28 28) u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R (R Z7038 u16 16) u75 75),(R u65 Z32 65)⟩,⟨Z986,(R Z4923 u78 78),(R Z7839 u108 108),Z986⟩,⟨Z1937,(R Z5582 u117 117),Z1937,Z1937⟩,⟨Z2836,Z6406,Z2836,Z2836⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4112 u56 56) u78 78) u120 120),Z7166,(R Z298 u78 78)⟩,⟨Z1199,(R Z5040 u78 78),Z1199,Z1199⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z5749 u117 117),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u126 Z3198 126),Z6574,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R (R Z4459 u56 56) u120 120),(R Z7437 u16 16),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R Z1574 u27 27),(R Z5201 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2426 u43 43),(R Z5990 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3390,(R Z6744 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z790,(R Z4766 u84 84),(R Z7633 u28 28),Z790⟩,⟨(R u107 Z1799 107),(R Z5355 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2620,(R Z6190 u75 75),Z2620,Z2620⟩,⟨Z3616,Z6876,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R Z7073 u16 16),(R u65 Z66 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R (R Z4948 u78 78) u90 90) u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z6448,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R Z7234 u75 75) u108 108),(R u71 Z324 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5066 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u42 Z2258 42),(R Z5833 u117 117),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3230,(R Z6622 u98 98),Z3230,Z3230⟩⟩,⟨⟨Z583,(R (R Z4637 u56 56) u120 120),Z7490,Z583⟩,⟨Z1633,Z5251,Z1633,Z1633⟩,⟨Z2454,Z6028,Z2454,Z2454⟩,⟨Z3452,(R Z6782 u16 16),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z821 1),(R Z4797 u90 90),(R Z7695 u28 28),(R u1 Z821 1)⟩,⟨Z1830,(R Z5395 u90 90),Z1830,Z1830⟩,⟨Z2658,(R Z6256 u28 28),Z2658,Z2658⟩,⟨Z3661,Z6895,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z163,(R Z3978 u84 84),(R Z7097 u28 28),Z163⟩,⟨Z1104,(R Z4984 u78 78),Z1104,Z1104⟩,⟨Z2024,(R Z5683 u117 117),Z2024,Z2024⟩,⟨(R u121 Z2962 121),Z6492,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4288 u90 90),(R (R Z7297 u16 16) u28 28),(R u71 Z364 71)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z5108 u84 84),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2334,(R (R Z5854 u56 56) u120 120),Z2334,Z2334⟩,⟨(R u126 Z3303 126),(R Z6674 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z620,(R Z4696 u117 117),(R Z7524 u28 28),Z620⟩,⟨Z1658,(R (R Z5295 u56 56) u120 120),Z1658,Z1658⟩,⟨(R Z2503 u108 108),Z6076,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3512,(R Z6808 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z864,Z4853,(R (R Z7746 u28 28) u98 98),Z864⟩,⟨(R Z1867 u98 98),(R Z5417 u90 90),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2691 u56 56),(R (R Z6312 u16 16) u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3737,(R Z6935 u16 16),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R Z6988 u108 108),(R u65 Z19 65)⟩,⟨(R Z942 u27 27),(R (R (R Z4905 u78 78) u84 84) u90 90),(R Z7792 u108 108),(R Z942 u27 27)⟩,⟨(R Z1921 u117 117),Z5564,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2772,(R Z6364 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z247,(R Z4072 u78 78),(R Z7145 u98 98),Z247⟩,⟨(R u7 Z1132 7),(R Z5010 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5730,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6542 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4411 u56 56) u120 120),(R Z7394 u108 108),Z440⟩,⟨Z1497,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1497,Z1497⟩,⟨(R u126 Z2382 126),(R Z5962 u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3359,(R Z6723 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R Z4743 u78 78),(R (R Z7593 u28 28) u108 108),(R u7 Z719 7)⟩,⟨(R u42 Z1730 42),(R Z5338 u90 90),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R Z2584 u58 58),Z6148,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3591,(R Z6846 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R (R Z7049 u75 75) u108 108),(R u1 Z36 1)⟩,⟨Z1023,(R Z4931 u78 78),(R Z7850 u108 108),Z1023⟩,⟨Z1965,Z5586,Z1965,Z1965⟩,⟨(R Z2849 u56 56),Z6416,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4120 u78 78),(R (R Z7184 u75 75) u108 108),(R u7 Z308 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5044 u56 56) u78 78) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u42 Z2162 42) u58 58),Z5817,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u126 Z3202 126),(R Z6586 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4502 u56 56) u120 120),(R (R Z7451 u16 16) u28 28),(R Z514 u27 27)⟩,⟨Z1583,(R Z5206 u90 90),Z1583,Z1583⟩,⟨Z2430,(R Z5998 u98 98),Z2430,Z2430⟩,⟨Z3427,(R Z6751 u75 75),Z3427,Z3427⟩⟩,⟨⟨Z802,Z4778,(R Z7649 u28 28),Z802⟩,⟨Z1818,(R Z5361 u90 90),Z1818,Z1818⟩,⟨Z2634,(R Z6208 u75 75),Z2634,Z2634⟩,⟨Z3620,Z6883,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3879,(R Z7077 u16 16),Z88⟩,⟨Z1080,(R Z4966 u78 78),Z1080,Z1080⟩,⟨(R u7 Z1996 7),Z5642,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6460,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4242 u56 56) u120 120),(R Z7246 u75 75),(R u71 Z331 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2262,Z5837,Z2262,Z2262⟩,⟨(R Z3234 u64 64),Z6636,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z593 u75 75),Z4642,Z7500,(R Z593 u75 75)⟩,⟨Z1638,Z5260,Z1638,Z1638⟩,⟨(R (R Z2478 u16 16) u64 64),Z6040,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3458,(R (R Z6789 u16 16) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z828 1),Z4820,(R Z7707 u98 98),(R u1 Z828 1)⟩,⟨Z1834,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1834,Z1834⟩,⟨(R Z2665 u123 123),Z6272,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3689,Z6899,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z182,Z3996,Z7107,Z182⟩,⟨Z1108,(R (R (R Z4988 u56 56) u78 78) u120 120),Z1108,Z1108⟩,⟨(R Z2053 u56 56),Z5687,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6500,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4302 u56 56) u90 90) u120 120),(R (R Z7303 u16 16) u108 108),(R u71 Z368 71)⟩,⟨Z1439,(R Z5114 u84 84),Z1439,Z1439⟩,⟨Z2344,(R (R Z5861 u56 56) u120 120),Z2344,Z2344⟩,⟨Z3318,(R Z6694 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z637,Z4707,(R Z7529 u28 28),Z637⟩,⟨(R u1 Z1672 1),Z5301,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6094,Z2507,Z2507⟩,⟨Z3522,Z6817,Z3522,Z3522⟩⟩,⟨⟨Z882,Z4881,(R Z7752 u28 28),Z882⟩,⟨Z1871,(R (R Z5518 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2706,(R Z6324 u16 16),Z2706,Z2706⟩,⟨Z3754,(R Z6939 u16 16),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3805,(R Z6996 u28 28),(R u65 Z23 65)⟩,⟨Z971,(R (R Z4913 u78 78) u84 84),(R (R Z7808 u98 98) u108 108),Z971⟩,⟨Z1925,Z5571,Z1925,Z1925⟩,⟨(R u62 Z2789 62),Z6376,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z270,(R Z4091 u78 78),(R Z7150 u98 98),Z270⟩,⟨(R u7 Z1141 7),(R (R Z5032 u78 78) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R (R Z5735 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6552 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z452,Z4417,(R (R Z7407 u16 16) u108 108),Z452⟩,⟨(R u126 Z1535 126),(R Z5182 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2403,(R Z5972 u16 16),Z2403,Z2403⟩,⟨Z3376,(R Z6733 u16 16),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4748 u56 56) u78 78) u120 120),(R Z7607 u98 98),(R u7 Z725 7)⟩,⟨(R Z1787 u43 43),(R Z5344 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2599,Z6162,Z2599,Z2599⟩,⟨Z3596,(R Z6858 u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R Z7058 u28 28),(R u1 Z40 1)⟩,⟨Z1044,(R (R Z4938 u78 78) u90 90),Z1044,Z1044⟩,⟨Z1974,Z5601,Z1974,Z1974⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),Z6424,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4133 u84 84),(R (R Z7197 u16 16) u75 75),(R u7 Z314 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5050 u78 78),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),Z5821,(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3206 126),Z6596,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z4542 u56 56) u120 120),(R (R (R Z7464 u16 16) u98 98) u108 108),(R (R Z519 u27 27) u43 43)⟩,⟨(R u91 Z1592 91),(R Z5231 u117 117),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2435,Z6008,Z2435,Z2435⟩,⟨Z3434,(R (R Z6760 u75 75) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R Z806 u78 78),(R Z4786 u90 90),(R Z7674 u108 108),(R Z806 u78 78)⟩,⟨Z1822,(R (R Z5369 u90 90) u117 117),Z1822,Z1822⟩,⟨Z2642,(R Z6224 u75 75),Z2642,Z2642⟩,⟨Z3641,Z6887,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R Z7081 u16 16),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1089,(R Z4973 u78 78),Z1089,Z1089⟩,⟨(R u71 Z2012 71),(R Z5649 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2950 121),Z6468,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4248,(R (R (R Z7268 u75 75) u98 98) u108 108),(R u7 Z337 7)⟩,⟨(R u91 Z1368 91),(R (R Z5075 u84 84) u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2310,(R (R Z5844 u56 56) u120 120),Z2310,Z2310⟩,⟨(R Z3258 u123 123),Z6646,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z4662 u56 56) u120 120),(R Z7512 u28 28),(R (R Z597 u75 75) u108 108)⟩,⟨Z1644,Z5266,Z1644,Z1644⟩,⟨Z2484,Z6050,Z2484,Z2484⟩,⟨Z3495,Z6795,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4835 u56 56) u120 120),(R Z7727 u108 108),(R u65 Z845 65)⟩,⟨Z1838,(R Z5406 u90 90),Z1838,Z1838⟩,⟨Z2674,Z6286,Z2674,Z2674⟩,⟨Z3707,(R (R Z6913 u75 75) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4022,Z7119,(R Z190 u84 84)⟩,⟨Z1114,(R Z4995 u78 78),Z1114,Z1114⟩,⟨Z2061,Z5692,Z2061,Z2061⟩,⟨Z3071,Z6512,Z3071,Z3071⟩⟩,⟨⟨Z387,(R Z4309 u90 90),Z7330,Z387⟩,⟨Z1464,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1464,Z1464⟩,⟨Z2348,(R (R Z5867 u56 56) u120 120),Z2348,Z2348⟩,⟨Z3323,Z6702,Z3323,Z3323⟩⟩,⟨⟨(R Z647 u78 78),(R Z4716 u117 117),(R Z7561 u108 108),(R Z647 u78 78)⟩,⟨(R u65 Z1698 65),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),(R Z6111 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3533,Z6828,Z3533,Z3533⟩⟩,⟨⟨Z889,(R Z4885 u117 117),(R Z7757 u28 28),Z889⟩,⟨Z1879,Z5527,Z1879,Z1879⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6336 u16 16) u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3759,(R Z6955 u108 108),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R Z6967 u108 108),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4895 u56 56) u120 120),(R (R Z7765 u28 28) u108 108),(R (R Z914 u84 84) u90 90)⟩,⟨Z1895,(R (R Z5539 u56 56) u120 120),Z1895,Z1895⟩,⟨Z2732,Z6350,Z2732,Z2732⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4046,Z7127,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z5001 u78 78),Z1121,Z1121⟩,⟨(R Z2077 u120 120),(R Z5704 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6524,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4390,(R (R Z7358 u28 28) u108 108),(R u1 Z405 1)⟩,⟨Z1476,(R Z5165 u84 84),Z1476,Z1476⟩,⟨(R u62 (R u42 Z2360 42) 62),(R (R Z5872 u56 56) u120 120),(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨Z3337,Z6715,Z3337,Z3337⟩⟩,⟨⟨Z661,(R (R Z4727 u56 56) u120 120),(R Z7584 u108 108),Z661⟩,⟨(R Z1706 u98 98),(R Z5327 u90 90),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2556 u117 117),Z6126,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3563,(R Z6835 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,(R Z7031 u108 108),(R u65 Z29 65)⟩,⟨Z980,(R (R Z4919 u78 78) u84 84),(R Z7828 u108 108),Z980⟩,⟨Z1931,(R (R Z5578 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u126 Z2816 126),Z6394,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4108 u78 78) u117 117),(R Z7159 u108 108),(R Z295 u78 78)⟩,⟨(R u7 Z1149 7),(R Z5037 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u42 Z2147 42),(R (R Z5744 u56 56) u120 120),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6566 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u42 Z460 42),Z4440,(R Z7427 u16 16),(R u42 Z460 42)⟩,⟨Z1556,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1556,Z1556⟩,⟨Z2417,Z5984,Z2417,Z2417⟩,⟨Z3385,(R Z6740 u98 98),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),(R Z4754 u84 84),(R Z7629 u108 108),(R u71 Z746 71)⟩,⟨(R u107 Z1793 107),(R Z5350 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2612 u98 98),(R Z6178 u75 75),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3613,Z6867,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R Z7070 u16 16),(R u65 Z62 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z4945 u78 78) u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1984 7),Z5632,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),(R Z6436 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4171 u84 84),(R Z7216 u75 75),(R u71 Z319 71)⟩,⟨(R u57 Z1245 57),(R Z5056 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u42 Z2255 42),Z5830,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3211,(R (R Z6614 u98 98) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z561,Z4630,(R (R Z7475 u16 16) u108 108),Z561⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5244 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2444 107),Z6020,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3446,(R Z6779 u16 16),Z3446,Z3446⟩⟩,⟨⟨Z811,(R Z4794 u90 90),(R Z7690 u28 28),Z811⟩,⟨Z1827,(R Z5392 u90 90),Z1827,Z1827⟩,⟨Z2651,Z6244,Z2651,Z2651⟩,⟨Z3649,Z6892,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z160,(R Z3974 u78 78),Z7090,Z160⟩,⟨(R Z1101 u30 30),(R Z4979 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2021 71),(R (R Z5660 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2959 121),Z6484,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4283 u90 90),(R Z7290 u75 75),(R u71 Z361 71)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R Z5087 u84 84) u90 90),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2320,(R (R Z5850 u56 56) u120 120),Z2320,Z2320⟩,⟨(R u126 Z3293 126),Z6664,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z606,(R (R Z4682 u56 56) u120 120),Z7520,Z606⟩,⟨Z1655,Z5291,Z1655,Z1655⟩,⟨Z2500,Z6060,Z2500,Z2500⟩,⟨Z3505,Z6804,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4846 u56 56) u120 120),(R (R Z7742 u28 28) u98 98),(R u65 Z854 65)⟩,⟨Z1863,(R (R Z5414 u90 90) u117 117),Z1863,Z1863⟩,⟨Z2682,(R Z6304 u16 16),Z2682,Z2682⟩,⟨Z3729,(R Z6922 u28 28),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R Z6978 u108 108),(R u1 Z16 1)⟩,⟨Z921,(R (R Z4901 u56 56) u120 120),(R Z7783 u108 108),Z921⟩,⟨Z1902,Z5561,Z1902,Z1902⟩,⟨Z2741,Z6358,Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4066 u78 78),(R (R Z7133 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R Z5007 u78 78),Z1126,Z1126⟩,⟨(R Z2082 u120 120),Z5725,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3121 u108 108) u123 123),Z6532,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z430 65),Z4404,(R Z7388 u108 108),(R u65 Z430 65)⟩,⟨Z1490,(R Z5170 u84 84),Z1490,Z1490⟩,⟨(R u62 (R u42 Z2367 42) 62),Z5956,(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,⟨Z3353,Z6720,Z3353,Z3353⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4735 u78 78) u90 90),(R Z7590 u28 28),(R (R Z678 u16 16) u30 30)⟩,⟨(R u42 Z1723 42),(R Z5333 u90 90),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2579,Z6136,Z2579,Z2579⟩,⟨Z3569,(R Z6841 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R Z7040 u75 75),(R u65 Z33 65)⟩,⟨Z989,(R Z4926 u78 78),(R Z7844 u108 108),Z989⟩,⟨Z1940,(R Z5583 u117 117),Z1940,Z1940⟩,⟨Z2839,Z6408,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z304 7),(R Z4114 u78 78),(R Z7167 u108 108),(R u7 Z304 7)⟩,⟨Z1203,(R Z5041 u78 78),Z1203,Z1203⟩,⟨(R (R u42 Z2159 42) u58 58),(R (R Z5750 u56 56) u120 120),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u126 Z3199 126),Z6576,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4464,(R (R Z7440 u16 16) u108 108),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1578 u27 27),(R Z5202 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2427 u43 43),(R Z5992 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3422,Z6746,Z3422,Z3422⟩⟩,⟨⟨Z791,(R Z4768 u90 90),(R Z7639 u108 108),Z791⟩,⟨(R u107 Z1805 107),(R Z5356 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2623,(R Z6192 u75 75),Z2623,Z2623⟩,⟨Z3617,(R Z6878 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R (R Z7074 u16 16) u98 98),(R u65 Z67 65)⟩,⟨Z1076,(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5636,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),Z6450,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7236 u75 75),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R Z5067 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,(R Z5834 u117 117),Z2259,Z2259⟩,⟨Z3231,(R Z6626 u98 98),Z3231,Z3231⟩⟩,⟨⟨Z584,(R (R Z4638 u56 56) u120 120),(R Z7491 u28 28),Z584⟩,⟨Z1634,(R Z5254 u117 117),Z1634,Z1634⟩,⟨Z2459,Z6030,Z2459,Z2459⟩,⟨Z3454,(R (R Z6783 u16 16) u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z823 1),(R Z4798 u90 90),(R Z7697 u98 98),(R u1 Z823 1)⟩,⟨Z1831,(R Z5396 u90 90),Z1831,Z1831⟩,⟨(R Z2660 u123 123),Z6260,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3663,Z6896,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z164,(R Z3986 u90 90),Z7102,Z164⟩,⟨Z1105,(R Z4985 u78 78),Z1105,Z1105⟩,⟨Z2030,(R (R Z5684 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R Z6494 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4292 u90 90),(R (R Z7299 u16 16) u98 98),(R u71 Z365 71)⟩,⟨(R u91 Z1426 91),(R Z5110 u84 84),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2336,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2336,Z2336⟩,⟨(R u126 Z3306 126),Z6680,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z621,(R (R Z4698 u56 56) u120 120),(R Z7526 u28 28),Z621⟩,⟨Z1659,Z5296,Z1659,Z1659⟩,⟨Z2504,Z6080,Z2504,Z2504⟩,⟨Z3517,(R Z6810 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z875,(R (R Z4856 u56 56) u120 120),(R (R Z7747 u28 28) u98 98),Z875⟩,⟨(R (R Z1868 u98 98) u108 108),Z5509,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2694,(R Z6316 u16 16),Z2694,Z2694⟩,⟨Z3739,(R (R Z6936 u16 16) u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,Z6990,(R u65 Z20 65)⟩,⟨(R Z943 u27 27),(R (R Z4907 u78 78) u84 84),(R Z7798 u98 98),(R Z943 u27 27)⟩,⟨(R Z1922 u117 117),Z5565,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2777 62),Z6368,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z267,(R Z4074 u78 78),(R Z7146 u98 98),Z267⟩,⟨(R u7 Z1135 7),(R Z5011 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5731,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6544 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z446,(R (R Z4412 u56 56) u120 120),(R Z7398 u16 16),Z446⟩,⟨Z1498,(R Z5176 u84 84),Z1498,Z1498⟩,⟨(R u126 Z2388 126),(R Z5964 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,(R Z6727 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R Z4744 u78 78),(R Z7594 u28 28),(R u7 Z720 7)⟩,⟨(R u42 Z1732 42),(R Z5339 u90 90),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R Z2585 u58 58),Z6152,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3593,(R Z6847 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R Z7051 u75 75),(R u1 Z37 1)⟩,⟨Z1032,(R (R (R Z4934 u56 56) u78 78) u120 120),(R Z7851 u108 108),Z1032⟩,⟨(R Z1971 u98 98),Z5591,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2850 u56 56),(R Z6418 u98 98),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4123 u84 84),(R (R Z7189 u16 16) u75 75),(R u7 Z309 7)⟩,⟨(R Z1208 u56 56),(R Z5045 u78 78),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u107 Z2226 107),Z5818,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3203 126),(R Z6588 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4504 u56 56) u120 120),(R Z7454 u16 16),(R Z515 u43 43)⟩,⟨(R u91 Z1586 91),(R Z5207 u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u107 Z2432 107),(R Z6000 u98 98),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3428,(R Z6753 u75 75),Z3428,Z3428⟩⟩,⟨⟨Z803,(R (R Z4781 u56 56) u120 120),(R Z7650 u28 28),Z803⟩,⟨Z1819,(R Z5362 u90 90),Z1819,Z1819⟩,⟨Z2635,(R Z6212 u75 75),Z2635,Z2635⟩,⟨Z3633,(R Z6884 u75 75),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R (R Z7078 u16 16) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z4968 u78 78),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),(R Z6462 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4243 u56 56) u120 120),(R (R (R Z7253 u28 28) u75 75) u108 108),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5071 u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2267 u43 43),(R Z5839 u117 117),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3235 u64 64),(R Z6638 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z4644,(R Z7502 u28 28),(R (R Z594 u75 75) u108 108)⟩,⟨Z1640,Z5261,Z1640,Z1640⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6044 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3488,(R Z6791 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z830 1),(R Z4822 u117 117),(R (R Z7708 u98 98) u108 108),(R u1 Z830 1)⟩,⟨Z1835,(R Z5401 u90 90),Z1835,Z1835⟩,⟨Z2666,Z6276,Z2666,Z2666⟩,⟨Z3690,Z6900,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z185,Z4002,Z7113,Z185⟩,⟨Z1109,(R Z4989 u78 78),Z1109,Z1109⟩,⟨(R Z2055 u56 56),(R Z5689 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3019 57),(R Z6502 u98 98),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7306 u16 16),(R u71 Z369 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5120 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2345,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2345,Z2345⟩,⟨Z3319,(R Z6695 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z641,(R (R (R Z4710 u56 56) u117 117) u120 120),(R Z7535 u108 108),Z641⟩,⟨(R u1 Z1674 1),Z5302,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),Z6095,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z6819 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z884,Z4882,(R Z7753 u28 28),Z884⟩,⟨Z1874,Z5519,Z1874,Z1874⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6328 u16 16),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3755,(R Z6941 u16 16),Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R (R Z6997 u28 28) u108 108),(R u65 Z25 65)⟩,⟨Z973,(R (R Z4914 u78 78) u84 84),(R Z7810 u98 98),Z973⟩,⟨Z1926,(R Z5573 u117 117),Z1926,Z1926⟩,⟨(R u62 Z2790 62),Z6380,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z272,(R Z4092 u78 78),Z7153,Z272⟩,⟨(R u7 Z1143 7),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z5736,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6554 u28 28) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u42 Z453 42),Z4418,(R Z7412 u16 16),(R u42 Z453 42)⟩,⟨(R u126 Z1541 126),(R (R Z5183 u84 84) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,Z5974,Z2404,Z2404⟩,⟨Z3378,Z6734,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),(R Z4749 u78 78),(R (R Z7608 u98 98) u108 108),(R u71 Z733 71)⟩,⟨Z1788,(R Z5345 u90 90),Z1788,Z1788⟩,⟨(R Z2607 u98 98),Z6164,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3608,(R (R Z6859 u98 98) u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R Z7064 u108 108),(R u1 Z41 1)⟩,⟨Z1046,(R (R Z4939 u78 78) u90 90),Z1046,Z1046⟩,⟨(R Z1975 u98 98),Z5606,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6428,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4138 u84 84),(R (R (R Z7198 u16 16) u75 75) u108 108),(R u7 Z315 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R Z5824 u117 117),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3207 126),Z6600,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z546,(R (R Z4543 u56 56) u120 120),(R (R Z7467 u16 16) u98 98),Z546⟩,⟨Z1595,(R (R Z5232 u56 56) u120 120),Z1595,Z1595⟩,⟨Z2437,Z6010,Z2437,Z2437⟩,⟨Z3437,(R Z6762 u75 75),Z3437,Z3437⟩⟩,⟨⟨(R Z807 u78 78),(R Z4788 u90 90),(R Z7682 u108 108),(R Z807 u78 78)⟩,⟨Z1823,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1823,Z1823⟩,⟨Z2643,(R Z6226 u75 75),Z2643,Z2643⟩,⟨Z3642,Z6888,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,Z7082,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1092,(R (R Z4975 u78 78) u117 117),Z1092,Z1092⟩,⟨(R u71 Z2013 71),(R (R Z5650 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),Z6472,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4259 u90 90),(R (R Z7279 u75 75) u108 108),(R u7 Z338 7)⟩,⟨(R u91 Z1369 91),(R (R Z5080 u84 84) u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2313,Z5845,Z2313,Z2313⟩,⟨(R Z3259 u123 123),Z6650,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z599,(R (R Z4663 u56 56) u120 120),(R Z7514 u98 98),Z599⟩,⟨Z1649,Z5287,Z1649,Z1649⟩,⟨Z2488,Z6052,Z2488,Z2488⟩,⟨Z3498,(R Z6796 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z847 65),Z4838,(R Z7729 u108 108),(R u65 Z847 65)⟩,⟨Z1844,(R Z5407 u90 90),Z1844,Z1844⟩,⟨Z2675,Z6292,Z2675,Z2675⟩,⟨Z3708,(R Z6915 u75 75),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4038 u56 56) u120 120),Z7122,(R Z191 u84 84)⟩,⟨Z1115,(R Z4996 u78 78),Z1115,Z1115⟩,⟨Z2067,(R (R Z5695 u56 56) u120 120),Z2067,Z2067⟩,⟨Z3079,Z6514,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z389 1),(R Z4311 u90 90),(R Z7339 u108 108),(R u1 Z389 1)⟩,⟨(R Z1469 u30 30),(R Z5141 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2351 62),Z5868,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3325,Z6708,Z3325,Z3325⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4721 u56 56) u120 120),(R Z7562 u108 108),(R Z649 u78 78)⟩,⟨(R u65 Z1700 65),(R Z5309 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R Z6112 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,(R Z6829 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z897,(R (R Z4886 u56 56) u120 120),(R (R Z7759 u28 28) u108 108),Z897⟩,⟨Z1885,(R (R Z5529 u56 56) u120 120),Z1885,Z1885⟩,⟨Z2720,(R Z6340 u16 16),Z2720,Z2720⟩,⟨Z3760,Z6957,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39061 ok39061)
