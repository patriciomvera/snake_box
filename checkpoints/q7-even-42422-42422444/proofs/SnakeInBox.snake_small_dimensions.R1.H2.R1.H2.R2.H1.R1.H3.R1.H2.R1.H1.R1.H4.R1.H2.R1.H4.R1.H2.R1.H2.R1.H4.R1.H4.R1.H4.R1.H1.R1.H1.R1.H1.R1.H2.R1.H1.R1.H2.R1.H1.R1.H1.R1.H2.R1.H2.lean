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
private def s28551 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008908577555300380) (lf 90117) (lf 90117)) (node (lf 1958079) (lf 9150566957436944203852) (lf 1958079) (lf 1958079)) (node (lf 53332690034719) (lf 16442392644) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309863) (lf 936859778536783894) (lf 3309863) (lf 3309863))) (node (node (lf 81000834017453136196747268) (lf 102258474123304) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1564859) (lf 1103473177297993736) (lf 1564859) (lf 1564859)) (node (lf 131407143297191) (lf 7453223270889304653832) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 792723698934480932) (lf 3359067) (lf 3359067))) (node (node (lf 101165808427144) (lf 139649520484396) (lf 101165808427144) (lf 101165808427144)) (node (lf 128107132035271) (lf 138000520839190) (lf 128107132035271) (lf 128107132035271)) (node (lf 679987) (lf 909804095509020684) (lf 679987) (lf 679987)) (node (lf 981868287690473483) (lf 909828291610361904) (lf 981868287690473483) (lf 981868287690473483))) (node (node (lf 1368227) (lf 8265123232001670463546) (lf 1368227) (lf 1368227)) (node (lf 745555) (lf 137999850078246) (lf 745555) (lf 745555)) (node (lf 1153061709118554302) (lf 7453223277486374420500) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 83569997676568))) (node (node (node (lf 1597603) (lf 918844280247222300) (lf 1597603) (lf 1597603)) (node (lf 1466531) (lf 8486511200076538052698) (lf 1466531) (lf 1466531)) (node (lf 1585320401457348688) (lf 1130534361910591562) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 7453277323980437848090) (lf 3244337) (lf 3244337))) (node (node (lf 3288473609) (lf 13422362664) (lf 3288473609) (lf 3288473609)) (node (lf 9445602264933595480224) (lf 134699301928968) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13282196222757367775272) (lf 8781415865796572561416) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3424613) (lf 1044925280483475492) (lf 3424613) (lf 3424613))) (node (node (lf 1279072873654468620) (lf 1116998268757737524) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99740291233317385788735498) (lf 1130512368456482842) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 6494001588452941152268) (lf 8121147495) (lf 8121147495)) (node (lf 119852807651339) (lf 1044931877553242160) (lf 119852807651339) (lf 119852807651339))) (node (node (lf 1400875) (lf 12483117114) (lf 1400875) (lf 1400875)) (node (lf 1531274456746983444) (lf 1130525563669954602) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 3318163) (lf 792714904183635988) (lf 3318163) (lf 3318163)) (lf 112160387203096))) (node (node (node (lf 10000375941) (lf 1026940568519524380) (lf 10000375941) (lf 10000375941)) (node (lf 12953526425) (lf 125359358771296) (lf 12953526425) (lf 12953526425)) (node (lf 15504023779) (lf 7010393326728413020168) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 101166211137574) (lf 3277119) (lf 3277119))) (node (node (lf 29139004497941) (lf 868392) (lf 29139004497941) (lf 29139004497941)) (node (lf 6778626117) (lf 1103478675124649996) (lf 6778626117) (lf 6778626117)) (node (lf 109412288176133265261609002) (lf 936823494653018120) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342701) (lf 1071957877524906022) (lf 3342701) (lf 3342701))) (node (node (lf 2617548835) (lf 14630469684) (lf 2617548835) (lf 2617548835)) (node (lf 59928551661581) (lf 16442982488) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007675) (lf 7453340366678639755276) (lf 1007675) (lf 1007675)) (node (lf 15435874315) (lf 7674755366246876266558) (lf 15435874315) (lf 15435874315))) (node (node (lf 59926672416781) (lf 8412724209487914467392) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794139) (lf 134701986283568) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 8781587009179482718228) (lf 3162383) (lf 3162383)) (lf 102258474024988))) (node (node (node (lf 79791760605869320014209030) (lf 15435874332) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 9224227824150619963546) (lf 139653412798566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1099005867797004452) (lf 909801896485765128) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3260743) (lf 909835987118014534) (lf 3260743) (lf 3260743))) (node (node (lf 1252017190694215686) (lf 8412634126500250615852) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 44535120453701) (lf 134702523645972) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324303) (lf 6051198665889813790732) (lf 69826438324303) (lf 69826438324303)) (node (lf 3187075) (lf 909828291207708714) (lf 3187075) (lf 3187075))) (node (node (lf 55528894341157) (lf 16643981364) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 1103509463061299236) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 738678309751390228) (lf 2007277) (lf 2007277)) (node (lf 1116976278524887064) (lf 1071967769371279434) (lf 1116976278524887064) (lf 1116976278524887064))) (node (node (lf 130303739076749) (lf 119860189937736) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510321755) (lf 134706147819630) (lf 6510321755) (lf 6510321755)) (node (lf 3162395) (lf 101166210138134) (lf 3162395) (lf 3162395)) (lf 1144008871808172060)))) (node (node (node (node (lf 155659) (lf 1116994970222805020) (lf 155659) (lf 155659)) (node (lf 26941055115281) (lf 123158993305676) (lf 26941055115281) (lf 26941055115281)) (node (lf 12913153249393756454942) (lf 134706147213380) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457321) (lf 765699907918315546) (lf 3457321) (lf 3457321))) (node (node (lf 112161729912964) (lf 426024) (lf 112161729912964) (lf 112161729912964)) (node (lf 1581121) (lf 1130500272620437512) (lf 1581121) (lf 1581121)) (node (lf 1071983720075411622) (lf 6494001586253917896712) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539291) (lf 8560081973902582349860) (lf 3539291) (lf 3539291))) (node (node (lf 50031738740763) (lf 918836583665713204) (lf 50031738740763) (lf 50031738740763)) (node (lf 127557309112518) (lf 16442392598) (lf 127557309112518) (lf 127557309112518)) (node (lf 2007251) (lf 720660612170072076) (lf 2007251) (lf 2007251)) (node (lf 112155286536203) (lf 7453340386469849055280) (lf 112155286536203) (lf 112155286536203))) (node (node (lf 22542605918217) (lf 9150566947541339553850) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728659) (lf 1103478677137915946) (lf 1728659) (lf 1728659)) (node (lf 17249067233) (lf 828753600833699860) (lf 17249067233) (lf 17249067233)) (lf 7379535382582227583000))) (node (node (node (lf 1409359877) (lf 109958276907036) (lf 1409359877) (lf 1409359877)) (node (lf 29140480991253) (lf 1026940568922259546) (lf 29140480991253) (lf 29140480991253)) (node (lf 141302345490593) (lf 1130534362313244752) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391797) (lf 7453340374375221149722) (lf 3391797) (lf 3391797))) (node (node (lf 1543675923) (lf 1144026463994478632) (lf 1543675923) (lf 1543675923)) (node (lf 5033730115) (lf 1103512759717183496) (lf 5033730115) (lf 5033730115)) (node (lf 136904835899593) (lf 792708307113869320) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359079) (lf 765703202024013862) (lf 3359079) (lf 3359079))) (node (node (lf 4228112411) (lf 1026930672914726964) (lf 4228112411) (lf 4228112411)) (node (lf 14631403723) (lf 1130525562596212762) (lf 14631403723) (lf 14631403723)) (node (lf 1693419988264484952) (lf 7674593209172499939340) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 139646432870411) (lf 111063023042628) (lf 139646432870411) (lf 139646432870411))) (node (node (lf 10994736873683535806474) (lf 139650460008506) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1720518) (lf 134702523875376) (lf 1720518) (lf 1720518)) (node (lf 3178761) (lf 101165002588180) (lf 3178761) (lf 3178761)) (lf 8412724187497681911832))) (node (node (node (lf 73735) (lf 1144034160575987740) (lf 73735) (lf 73735)) (node (lf 136352328261784) (lf 15033253984) (lf 136352328261784) (lf 136352328261784)) (node (lf 15504007331) (lf 8559919828922833928200) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 93469226500138) (lf 3408193) (lf 3408193))) (node (node (lf 3557007381) (lf 1008900880973856812) (lf 3557007381) (lf 3557007381)) (node (lf 43435608825923) (lf 1130514566540247052) (lf 43435608825923) (lf 43435608825923)) (node (lf 7315742821) (lf 891787498916200456) (lf 7315742821) (lf 7315742821)) (node (lf 3342703) (lf 936839987327434790) (lf 3342703) (lf 3342703))) (node (node (lf 3422904355) (lf 1035951066443415604) (lf 3422904355) (lf 3422904355)) (node (lf 1062970472298815690) (lf 138004682506350) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1007725) (lf 999876089399148556) (lf 1007725) (lf 1007725)) (node (lf 17046683659) (lf 1044939574134636606) (lf 17046683659) (lf 17046683659))) (node (node (lf 11068532857727317475340) (lf 9371954901322555981888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 104576584825608357357961290) (lf 1130531061630828592) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293455) (lf 8781695095570539806740) (lf 3293455) (lf 3293455)) (lf 125351036780572))) (node (node (node (lf 13422895236) (lf 16643981340) (lf 13422895236) (lf 13422895236)) (node (lf 12953559213) (lf 1144050653250650218) (lf 12953559213) (lf 12953559213)) (node (lf 61029942616135) (lf 7674539163777948139528) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162443) (lf 1044946174962630730) (lf 3162443) (lf 3162443))) (node (node (lf 48929945346069) (lf 119858310889516) (lf 48929945346069) (lf 48929945346069)) (node (lf 57729796874311) (lf 1130514567077117972) (lf 57729796874311) (lf 57729796874311)) (node (lf 1648386740300070990) (lf 828743704692031500) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3416479) (lf 93464394498090) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565637) (lf 8265006138411358617658) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712209) (lf 1130500274633703462) (lf 1712209) (lf 1712209)) (node (lf 1941693) (lf 101165808386068) (lf 1941693) (lf 1941693)) (node (lf 837753097467265048) (lf 1071984262045827160) (lf 837753097467265048) (lf 837753097467265048))) (node (node (lf 8707709976289488486540) (lf 123158724870216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 794717) (lf 1103492972131467326) (lf 794717) (lf 794717)) (node (lf 3293467) (lf 936842186350477334) (lf 3293467) (lf 3293467)) (lf 112155286732828)))) (node (node (node (node (lf 548883) (lf 981890277923356700) (lf 548883) (lf 548883)) (node (lf 1369129474381414416) (lf 126457528238156) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 140202833862875) (lf 134703462678598) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260715) (lf 7453223280784909303834) (lf 3260715) (lf 3260715))) (node (node (lf 253969) (lf 1026922976333217832) (lf 253969) (lf 253969)) (node (lf 106115691389105) (lf 134699301765128) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755017) (lf 747672310840082440) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342687) (lf 936849888569327652) (lf 3342687) (lf 3342687))) (node (node (lf 120409073868947) (lf 12482723892) (lf 120409073868947) (lf 120409073868947)) (node (lf 127557309112456) (lf 137999447965722) (lf 127557309112456) (lf 127557309112456)) (node (lf 2056371) (lf 765699906978791436) (lf 2056371) (lf 2056371)) (node (lf 139646432673803) (lf 96762929381424) (lf 139646432673803) (lf 139646432673803))) (node (node (lf 57727112241161) (lf 9371954898024021098554) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973368853) (lf 138000118349866) (lf 5973368853) (lf 5973368853)) (node (lf 17248821441) (lf 6494019607249497178132) (lf 17248821441) (lf 17248821441)) (lf 102264782405656))) (node (node (node (lf 2483134469) (lf 1008918473160097820) (lf 2483134469) (lf 2483134469)) (node (lf 169328347742228) (lf 9371981937213971415130) (lf 169328347742228) (lf 169328347742228)) (node (lf 1013431976714698912) (lf 1103509466953613406) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522869) (lf 7674755346455666966554) (lf 3522869) (lf 3522869))) (node (node (lf 12013707411) (lf 14630469672) (lf 12013707411) (lf 12013707411)) (node (lf 15235342531) (lf 1130484879725854732) (lf 15235342531) (lf 15235342531)) (node (lf 136355080077512) (lf 909828288926007304) (lf 136355080077512) (lf 136355080077512)) (node (lf 3342697) (lf 8560081975002093977638) (lf 3342697) (lf 3342697))) (node (node (lf 6375858207) (lf 1008918473160097844) (lf 6375858207) (lf 6375858207)) (node (lf 59928820162635) (lf 138000119103530) (lf 59928820162635) (lf 59928820162635)) (node (lf 141303956185273) (lf 7674611223571009454092) (lf 141303956185273) (lf 141303956185273)) (node (lf 981890277923356683) (lf 909835988728627270) (lf 981890277923356683) (lf 981890277923356683))) (node (node (lf 102815948431523) (lf 9150485886046581620800) (lf 102815948431523) (lf 102815948431523)) (node (lf 8120967257) (lf 134701986119728) (lf 8120967257) (lf 8120967257)) (node (lf 3293449) (lf 909808493555908628) (lf 3293449) (lf 3293449)) (lf 125354526933016))) (node (node (node (lf 1122313) (lf 15033171996) (lf 1122313) (lf 1122313)) (node (lf 11585104751532957909034) (lf 9372063005305799114848) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 59930162274341) (lf 6493920521460625080328) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522881) (lf 1071953479075741744) (lf 3522881) (lf 3522881))) (node (node (lf 83572884127876) (lf 1116987273641361452) (lf 83572884127876) (lf 83572884127876)) (node (lf 12027736542807803314182) (lf 1130488178797658132) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693613) (lf 936823495189987336) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 999890383050309670) (lf 3252619) (lf 3252619))) (node (node (lf 12013838499) (lf 15301640244) (lf 12013838499) (lf 12013838499)) (node (lf 1062970472097464460) (lf 1103478676735262756) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2105595) (lf 909808493555531796) (lf 2105595) (lf 2105595)) (node (lf 837753097467166744) (lf 936859778536783940) (lf 837753097467166744) (lf 837753097467166744))) (node (node (lf 103915460059301) (lf 12885770304) (lf 103915460059301) (lf 103915460059301)) (node (lf 122610379350171) (lf 16443179076) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227927) (lf 999883785980035094) (lf 3227927) (lf 3227927)) (lf 139646432772124))) (node (node (node (lf 221195) (lf 837764092583575592) (lf 221195) (lf 221195)) (node (lf 69823350956091) (lf 1130480481410842632) (lf 69823350956091) (lf 69823350956091)) (node (lf 108203214782563847118798918) (lf 101165808287752) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178833) (lf 828753601907441700) (lf 3178833) (lf 3178833))) (node (node (lf 1261056275853246472) (lf 9371954890327439704108) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 57729796874309) (lf 1130531059751780372) (lf 57729796874309) (lf 57729796874309)) (node (lf 974947) (lf 7453151215494289850380) (lf 974947) (lf 974947)) (node (lf 3539325) (lf 8560199070791429079082) (lf 3539325) (lf 3539325))) (node (node (lf 1026915284114751620) (lf 8265042167208377647162) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396644407632502259728) (lf 137999849914406) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826975227967) (lf 909815095591780372) (lf 69826975227967) (lf 69826975227967)) (lf 7084324427007554584600)) (node (node (lf 1450151) (lf 126457259802696) (lf 1450151) (lf 1450151)) (node (lf 761885) (lf 138001460691006) (lf 761885) (lf 761885)) (node (lf 3473693) (lf 12348588054) (lf 3473693) (lf 3473693)) (lf 126450682724380)))) (node (node (node (node (lf 1335429) (lf 105560230330396) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 136353133035596) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 1130517869235929162) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 747682206444732442) (lf 3457325) (lf 3457325))) (node (node (lf 9961593097067841011718) (lf 1116994970222805032) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 106115288670369) (lf 1103492968507588616) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738601) (lf 765686708007419912) (lf 66527500738601) (lf 66527500738601)) (node (lf 3514795) (lf 1071946878650187812) (lf 3514795) (lf 3514795))) (node (node (lf 119859250946194) (lf 918839882200645684) (lf 119859250946194) (lf 119859250946194)) (node (lf 58829979607107) (lf 1130500273828397082) (lf 58829979607107) (lf 58829979607107)) (node (lf 1126034062429536434) (lf 87970326183948) (lf 1126034062429536434) (lf 1126034062429536434)) (node (lf 327691) (lf 8560199074089963962416) (lf 327691) (lf 327691))) (node (node (lf 57727649128457) (lf 1035930175990972474) (lf 57727649128457) (lf 57727649128457)) (node (lf 5973254165) (lf 1130514568553513002) (lf 5973254165) (lf 5973254165)) (node (lf 3227907) (lf 8560054943508725055508) (lf 3227907) (lf 3227907)) (lf 8412616101106624823320))) (node (node (node (lf 4630814725) (lf 13690830876) (lf 4630814725) (lf 4630814725)) (node (lf 12752191666) (lf 136354072559706) (lf 12752191666) (lf 12752191666)) (node (lf 1859683) (lf 5682227753418909384712) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 999883785980543002) (lf 3473723) (lf 3473723))) (node (node (lf 945853788618653843) (lf 15301640232) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 4899512387) (lf 1103473177566429196) (lf 4899512387) (lf 4899512387)) (node (lf 59930564976683) (lf 7453340364479616499720) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457387) (lf 936849888703545382) (lf 3457387) (lf 3457387))) (node (node (lf 15033958561) (lf 1144026463994478644) (lf 15033958561) (lf 15033958561)) (node (lf 59928551710733) (lf 138001998151750) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056315) (lf 101164465553420) (lf 2056315) (lf 2056315)) (node (lf 14630469643) (lf 114361558040656) (lf 14630469643) (lf 14630469643))) (node (node (lf 26941055131661) (lf 8265123235300205346880) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120901657) (lf 1103492971191943216) (lf 8120901657) (lf 8120901657)) (node (lf 3244301) (lf 7674755343157132083220) (lf 3244301) (lf 3244301)) (lf 136349643374616))) (node (node (node (lf 79790579942186610048679940) (lf 125351439925276) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105015911211163) (lf 136354743648356) (lf 105015911211163) (lf 105015911211163)) (node (lf 13134568224772871192612) (lf 666607517547266056) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293509) (lf 104464342777918) (lf 3293509) (lf 3293509))) (node (node (lf 10201768068) (lf 8412580083304722071596) (lf 10201768068) (lf 10201768068)) (node (lf 15503794375) (lf 1103473178103300116) (lf 15503794375) (lf 15503794375)) (node (lf 15906676909) (lf 8781695088973470040072) (lf 15906676909) (lf 15906676909)) (node (lf 3449251) (lf 828759099868315690) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 1117019159478976564) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 134701180813348) (lf 6376005711) (lf 6376005711)) (node (lf 2105589) (lf 720660612706942996) (lf 2105589) (lf 2105589)) (node (lf 1008889885857382424) (lf 130849266401348) (lf 1008889885857382424) (lf 1008889885857382424))) (node (node (lf 97318390243469) (lf 8265060189303468556360) (lf 97318390243469) (lf 97318390243469)) (node (lf 9224371956933029675162) (lf 16443179096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408153) (lf 111061412429846) (lf 3408153) (lf 3408153)) (lf 1008900880973791260))) (node (node (node (lf 42334217805837) (lf 94565113888808) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953575611) (lf 1130488177992351752) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 6125057697579801018376) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391829) (lf 8781397866791225835556) (lf 3391829) (lf 3391829))) (node (node (lf 101715631349897) (lf 9371981911925203976236) (lf 101715631349897) (lf 101715631349897)) (node (lf 48933703852041) (lf 134701180551190) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007699) (lf 8559955859918876213260) (lf 1007699) (lf 1007699)) (node (lf 3441023) (lf 1044928579018358826) (lf 3441023) (lf 3441023))) (node (node (lf 1324080283297005574) (lf 918836585679126586) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14027423944) (lf 1130514568285077542) (lf 14027423944) (lf 14027423944)) (node (lf 14093884496544902398014) (lf 1071944682177413140) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 9371720692151699734552)) (node (node (lf 1564843) (lf 9372062992111659581512) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 134703462531140) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 104459510726678) (lf 3162407) (lf 3162407)) (lf 139646432870428))))) (node (node (node (node (node (lf 155653) (lf 1026922976333217820) (lf 155653) (lf 155653)) (node (lf 1071961176731369638) (lf 9371927886321861476428) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 69825498701855) (lf 16845045828) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326247) (lf 111056580591638) (lf 3326247) (lf 3326247))) (node (node (lf 112711552835717) (lf 105557411659816) (lf 112711552835717) (lf 112711552835717)) (node (lf 17114325179) (lf 1130494775062216712) (lf 17114325179) (lf 17114325179)) (node (lf 1071984270166999238) (lf 738665111585325064) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3391835) (lf 7453277329477995986980) (lf 3391835) (lf 3391835))) (node (node (lf 1269787) (lf 9372062976718496792620) (lf 1269787) (lf 1269787)) (node (lf 114912455614601) (lf 138001460477974) (lf 114912455614601) (lf 114912455614601)) (node (lf 13651140118577370775602) (lf 76971719704588) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 10200743947) (lf 101166881636400) (lf 10200743947) (lf 10200743947))) (node (node (lf 15503515811) (lf 8486484160886587736122) (lf 15503515811) (lf 15503515811)) (node (lf 679955) (lf 1130525563401519142) (lf 679955) (lf 679955)) (node (lf 1153061709118423230) (lf 7674584206371291693076) (lf 1153061709118423230) (lf 1153061709118423230)) (lf 10200973336))) (node (node (node (lf 106663500726404) (lf 1008916274136809500) (lf 106663500726404) (lf 106663500726404)) (node (lf 1466515) (lf 1008926170412744794) (lf 1466515) (lf 1466515)) (node (lf 1585320401323098192) (lf 134704133767248) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3309873) (lf 792718202718519322) (lf 3309873) (lf 3309873))) (node (node (lf 5435957257) (lf 1008918473160097832) (lf 5435957257) (lf 5435957257)) (node (lf 9445602263833815416992) (lf 137997836812296) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835916005) (lf 828759097586614280) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457381) (lf 8781695104366632828964) (lf 3457381) (lf 3457381))) (node (node (lf 10478164980977407000588) (lf 1144019866924613684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 120410282221763) (lf 1130514567479771162) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800679) (lf 828753600296828940) (lf 8523800679) (lf 8523800679)) (node (lf 425991) (lf 1071953475720118320) (lf 425991) (lf 425991))) (node (node (lf 58827831877675) (lf 1116994970223198266) (lf 58827831877675) (lf 58827831877675)) (node (lf 14967005383) (lf 1103509463463952426) (lf 14967005383) (lf 14967005383)) (node (lf 3449251) (lf 8560081965106489327636) (lf 3449251) (lf 3449251)) (lf 981868288764755992))) (node (node (node (lf 11074117765) (lf 119853881704476) (lf 11074117765) (lf 11074117765)) (node (lf 16711688377) (lf 9371972933313251541088) (lf 16711688377) (lf 16711688377)) (node (lf 15369789635) (lf 7453115184498247565320) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 909818394931970086) (lf 3309887) (lf 3309887))) (node (node (lf 1946361877) (lf 139646433312808) (lf 1946361877) (lf 1946361877)) (node (lf 6778560517) (lf 1130500272888872972) (lf 6778560517) (lf 6778560517)) (node (lf 109412288167125515646877738) (lf 74772696825864) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3244399) (lf 7453340380972290916390) (lf 3244399) (lf 3244399))) (node (node (lf 2885984291) (lf 1117012562409111604) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323595) (lf 16845635672) (lf 130306155323595) (lf 130306155323595)) (node (lf 2089211) (lf 7674755338759085572108) (lf 2089211) (lf 2089211)) (node (lf 868363) (lf 909831584239665214) (lf 868363) (lf 868363))) (node (node (lf 59926403915789) (lf 8486511185782886891584) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133398212635) (lf 138000521166896) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 999880487445659668) (lf 3211535) (lf 3211535)) (lf 105557411561500))) (node (node (node (lf 110511187370117) (lf 1144040757645852700) (lf 110511187370117) (lf 110511187370117)) (node (lf 9224218816401005428890) (lf 9372063008604333998182) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1099008066820260004) (lf 74772696449032) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293511) (lf 108862389289030) (lf 3293511) (lf 3293511))) (node (node (lf 1252017190627065862) (lf 112161729380396) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 48933166964805) (lf 138001058529300) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438291535) (lf 6124985642184786214924) (lf 69826438291535) (lf 69826438291535)) (node (lf 3219847) (lf 7453340383171314171946) (lf 3219847) (lf 3219847))) (node (node (lf 55528894275589) (lf 17046683700) (lf 55528894275589) (lf 55528894275589)) (node (lf 6375989319) (lf 1130534359360454692) (lf 6375989319) (lf 6375989319)) (node (lf 2007261) (lf 747685509006147604) (lf 2007261) (lf 2007261)) (node (lf 1143997876691763224) (lf 1044949469739286608) (lf 1143997876691763224) (lf 1143997876691763224))) (node (node (lf 6936768500368374268044) (lf 9371927884122838220872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 761947) (lf 138004682702958) (lf 761947) (lf 761947)) (node (lf 3195163) (lf 909818389160312854) (lf 3195163) (lf 3195163)) (lf 102258474123292)))) (node (node (node (node (lf 286731) (lf 1144016568389681180) (lf 286731) (lf 286731)) (node (lf 35737416572945) (lf 9150593979034708475980) (lf 35737416572945) (lf 35737416572945)) (node (lf 12913288357932668928030) (lf 138004682096708) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162411) (lf 909815095994433562) (lf 3162411) (lf 3162411))) (node (node (lf 13691617421) (lf 136347495333928) (lf 13691617421) (lf 13691617421)) (node (lf 175926223028272) (lf 134702523547656) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908841) (lf 828753600028393480) (lf 1908841) (lf 1908841)) (node (lf 3244383) (lf 8781442902787499622436) (lf 3244383) (lf 3244383))) (node (node (lf 85231410240267290920763402) (lf 981886979388424244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 114362699792520) (lf 138003608223766) (lf 114362699792520) (lf 114362699792520)) (node (lf 2007219) (lf 6272586616372495335436) (lf 2007219) (lf 2007219)) (node (lf 119852807454731) (lf 855780692129726512) (lf 119852807454731) (lf 119852807454731))) (node (node (lf 57727112241189) (lf 9371927876426256826426) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698569923) (lf 1130500274902138922) (lf 14698569923) (lf 14698569923)) (node (lf 17249067201) (lf 7453232284685629177876) (lf 17249067201) (lf 17249067201)) (lf 7527109335172172431384))) (node (node (node (lf 2483101701) (lf 13422362652) (lf 2483101701) (lf 2483101701)) (node (lf 169328347856932) (lf 125358956118106) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709890896033) (lf 134705744511064) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424565) (lf 855768597501820954) (lf 3424565) (lf 3424565))) (node (node (lf 1812111379) (lf 1008926169741606952) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 1130534357481406472) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093924) (lf 8560081958509419560968) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408231) (lf 828759099599880230) (lf 3408231) (lf 3408231))) (node (node (lf 6375596059) (lf 13422362676) (lf 6375596059) (lf 6375596059)) (node (lf 14631395522) (lf 1130534358689366042) (lf 14631395522) (lf 14631395522)) (node (lf 206716307161192) (lf 747674509863337996) (lf 206716307161192) (lf 206716307161192)) (node (lf 864793387331960843) (lf 114361557975108) (lf 864793387331960843) (lf 864793387331960843))) (node (node (lf 10994736881380184383498) (lf 9372062984415078187066) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1818822) (lf 138001058758704) (lf 1818822) (lf 1818822)) (node (lf 3211529) (lf 1044936278552674324) (lf 3211529) (lf 3211529)) (lf 1008889886529028120))) (node (node (node (lf 188423) (lf 1026943867054456860) (lf 188423) (lf 188423)) (node (lf 1531963) (lf 1144037459111002208) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 666607513118081032) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 909823892490108976) (lf 3440961) (lf 3440961))) (node (node (lf 3556941829) (lf 1026915279751774252) (lf 3556941829) (lf 3556941829)) (node (lf 56629748359235) (lf 1130525561656688652) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315742797) (lf 7674755336560062316552) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 91265371242534) (lf 3482023) (lf 3482023))) (node (node (lf 6644129827) (lf 15033172020) (lf 6644129827) (lf 6644129827)) (node (lf 990906280989769868) (lf 1103473179177041956) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1007709) (lf 1071933684510818316) (lf 1007709) (lf 1007709)) (node (lf 83565568294936) (lf 1071961172301512766) (lf 83565568294936) (lf 83565568294936))) (node (node (lf 97318390292645) (lf 125357211287616) (lf 97318390292645) (lf 97318390292645)) (node (lf 104576584825608357357961242) (lf 1103512762401538096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195157) (lf 855768595756695574) (lf 3195157) (lf 3195157)) (lf 7113867292))) (node (node (node (lf 109961364447364) (lf 17046683676) (lf 109961364447364) (lf 109961364447364)) (node (lf 105565801365676) (lf 139654620758136) (lf 105565801365676) (lf 105565801365676)) (node (lf 61029942616103) (lf 693629115311538184) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 130852622024792) (lf 3195211) (lf 3195211))) (node (node (lf 48929945346057) (lf 9150566939844758159404) (lf 48929945346057) (lf 48929945346057)) (node (lf 44535120453641) (lf 134700107235348) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718439) (lf 7010429357724455305228) (lf 17114718439) (lf 17114718439)) (node (lf 3441021) (lf 7453376411968333201450) (lf 3441021) (lf 3441021))) (node (node (lf 94569074278532) (lf 105565599039546) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750395977) (lf 138001058676774) (lf 53331750395977) (lf 53331750395977)) (node (lf 1810621) (lf 855771900063236116) (lf 1810621) (lf 1810621)) (lf 1026904284635398168)) (node (node (lf 8707709974640019669132) (lf 9150593976835685220424) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510321741) (lf 1130514569895690302) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 93464394285078) (lf 3375389) (lf 3375389)) (lf 119852807651356)))) (node (node (node (node (lf 548899) (lf 1008911876090232860) (lf 548899) (lf 548899)) (node (lf 1369129474381381648) (lf 9371981929517390020684) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 17114603743) (lf 138001997561926) (lf 17114603743) (lf 17114603743)) (node (lf 3309867) (lf 738675007189975066) (lf 3309867) (lf 3309867))) (node (node (lf 647185) (lf 1035930175722176552) (lf 647185) (lf 647185)) (node (lf 106115691389089) (lf 137997836648456) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500754985) (lf 8560036922513145774088) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408225) (lf 101166076330020) (lf 3408225) (lf 3408225))) (node (node (lf 12483518610) (lf 1116994970222805044) (lf 12483518610) (lf 12483518610)) (node (lf 1663051) (lf 1130493676758532122) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 792721504743063564) (lf 1859795) (lf 1859795)) (node (lf 94560953106439) (lf 7453376415266868084784) (lf 94560953106439) (lf 94560953106439))) (node (node (lf 26940786647049) (lf 1026922976736215098) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241804309) (lf 1103490771766001706) (lf 6241804309) (lf 6241804309)) (node (lf 1157564758855778496) (lf 7453250299084138692628) (lf 1157564758855778496) (lf 1157564758855778496)) (lf 9371783742546483036184))) (node (node (node (lf 4630618117) (lf 1026932871938015260) (lf 4630618117) (lf 4630618117)) (node (lf 12819308723) (lf 14630600794) (lf 12819308723) (lf 12819308723)) (node (lf 1153045214564941984) (lf 1130534363252768862) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359035) (lf 909811793030365210) (lf 3359035) (lf 3359035))) (node (node (lf 14161191059) (lf 1144034160575987752) (lf 14161191059) (lf 14161191059)) (node (lf 14161633475) (lf 137999447851020) (lf 14161633475) (lf 14161633475)) (node (lf 61030211084387) (lf 936849886690279432) (lf 61030211084387) (lf 61030211084387)) (node (lf 3359083) (lf 101166210383910) (lf 3359083) (lf 3359083))) (node (node (lf 123708011454617) (lf 1026932871938015284) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535388921869) (lf 134701986873392) (lf 44535388921869) (lf 44535388921869)) (node (lf 140754200461544) (lf 7453277316283856453644) (lf 140754200461544) (lf 140754200461544)) (node (lf 12885426187) (lf 936859785516154954) (lf 12885426187) (lf 12885426187))) (node (node (lf 102266125508770) (lf 8043699256020504772672) (lf 102266125508770) (lf 102266125508770)) (node (lf 6510288921) (lf 138000521003056) (lf 6510288921) (lf 6510288921)) (node (lf 3326217) (lf 936830091722784788) (lf 3326217) (lf 3326217)) (lf 9371972893730832941080))) (node (node (node (lf 22541666230281) (lf 1117015860944044060) (lf 22541666230281) (lf 22541666230281)) (node (lf 11585104751532957909018) (lf 126459138850916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13134568226422340206660) (lf 666607516205088776) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3547567) (lf 111063023747146) (lf 3547567) (lf 3547567))) (node (node (lf 10201768082) (lf 1144008871808237612) (lf 10201768082) (lf 10201768082)) (node (lf 12027736546106405347334) (lf 87970863341588) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315497005) (lf 999873890375893000) (lf 7315497005) (lf 7315497005)) (node (lf 3375481) (lf 1044926379995103270) (lf 3375481) (lf 3375481))) (node (node (lf 15235063971) (lf 1117018059967332404) (lf 15235063971) (lf 15235063971)) (node (lf 1062970472298815628) (lf 792723702625468452) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 2056429) (lf 936830091722407956) (lf 2056429) (lf 2056429)) (node (lf 864774695634042904) (lf 111056580591684) (lf 864774695634042904) (lf 864774695634042904))) (node (node (lf 95119232770189) (lf 1116998268758081600) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610245066955) (lf 134703463465030) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 90170691190806) (lf 3277079) (lf 3277079)) (lf 94561490010140))) (node (node (node (lf 352267) (lf 981879282806915112) (lf 352267) (lf 352267)) (node (lf 69823350956063) (lf 1103463281693196296) (lf 69823350956063) (lf 69823350956063)) (node (lf 108203214782563847118798886) (lf 909815094786473992) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211601) (lf 7453232293481722200100) (lf 3211601) (lf 3211601))) (node (node (lf 88520954912905) (lf 125355869110316) (lf 88520954912905) (lf 88520954912905)) (node (lf 44535120437257) (lf 1130534358286712852) (lf 44535120437257) (lf 44535120437257)) (node (lf 974931) (lf 7674512144379207122956) (lf 974931) (lf 974931)) (node (lf 3359103) (lf 8781559999676346351658) (lf 3359103) (lf 3359103))) (node (node (lf 125355869642884) (lf 109963645616186) (lf 125355869642884) (lf 125355869642884)) (node (lf 12396644407632368042000) (lf 1103490771497566246) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826438225983) (lf 936836693356052500) (lf 69826438225983) (lf 69826438225983)) (lf 8264916047727113371672)) (node (node (lf 1564849) (lf 13422641224) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 1130525565012131902) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 111063023042582) (lf 3490077) (lf 3490077)) (lf 7113965596)))) (node (node (node (node (lf 1597573) (lf 12885426204) (lf 1597573) (lf 1597573)) (node (lf 3959857203) (lf 139651667968076) (lf 3959857203) (lf 3959857203)) (node (lf 53332690018385) (lf 138002265997386) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506477) (lf 7453250302382673575962) (lf 3506477) (lf 3506477))) (node (node (lf 1140957193) (lf 1144016568389681192) (lf 1140957193) (lf 1140957193)) (node (lf 141300197695665) (lf 1130514566271811592) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731139051561) (lf 7453250292487068925960) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539297) (lf 7674755351953225105444) (lf 3539297) (lf 3539297))) (node (node (lf 119859250946194) (lf 981890277923356724) (lf 119859250946194) (lf 119859250946194)) (node (lf 99739700883462732043010058) (lf 138001058578458) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040053) (lf 1071944681640542220) (lf 2040053) (lf 2040053)) (node (lf 11543085067) (lf 8781560002974881234992) (lf 11543085067) (lf 11543085067))) (node (node (lf 10920940892388331929636) (lf 126456320278586) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1531274456747098180) (lf 1130517867088445482) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 3252619) (lf 828759098391920660) (lf 3252619) (lf 3252619)) (lf 900803495471939608))) (node (node (node (lf 9463472261) (lf 1117004865827602460) (lf 9463472261) (lf 9463472261)) (node (lf 12349489318) (lf 139652607492186) (lf 12349489318) (lf 12349489318)) (node (lf 6913040483) (lf 6124949611188743929864) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 1044919782925336602) (lf 3506491) (lf 3506491))) (node (node (lf 1220629) (lf 1117018059967332392) (lf 1220629) (lf 1220629)) (node (lf 6778560579) (lf 1130494775330652172) (lf 6778560579) (lf 6778560579)) (node (lf 61030076801067) (lf 855758701897170952) (lf 61030076801067) (lf 61030076801067)) (node (lf 3506539) (lf 101166210547750) (lf 3506539) (lf 3506539))) (node (node (lf 123158188531864) (lf 1008926169741606964) (lf 123158188531864) (lf 123158188531864)) (node (lf 59928820162629) (lf 134703731703882) (lf 59928820162629) (lf 59928820162629)) (node (lf 1040507) (lf 909828289194442764) (lf 1040507) (lf 1040507)) (node (lf 1144034160575987723) (lf 1071971072872398928) (lf 1144034160575987723) (lf 1144034160575987723))) (node (node (lf 24741897609229) (lf 119859653066816) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769417) (lf 1130514568956166192) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 909808494495481876) (lf 3260685) (lf 3260685)) (lf 139648178307096))) (node (node (node (lf 79791760533807327459983364) (lf 15301640220) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816351084699) (lf 139653278580836) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108474425509) (lf 8559955857719852957704) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162439) (lf 111061412429892) (lf 3162439) (lf 3162439))) (node (node (lf 10256524826167014998022) (lf 9150449846254446313516) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15503777987) (lf 1130496974890811412) (lf 15503777987) (lf 15503777987)) (node (lf 15906480301) (lf 666609712141336588) (lf 15906480301) (lf 15906480301)) (node (lf 3473785) (lf 7453277332776530870314) (lf 3473785) (lf 3473785))) (node (node (lf 29140078370853) (lf 1144040757645852724) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449747535) (lf 1103490771363348516) (lf 7449747535) (lf 7449747535)) (node (lf 2105581) (lf 7453178241490100633620) (lf 2105581) (lf 2105581)) (node (lf 1026904284635299864) (lf 936857580050448454) (lf 1026904284635299864) (lf 1026904284635299864))) (node (node (lf 103915728511117) (lf 112163608428616) (lf 103915728511117) (lf 103915728511117)) (node (lf 9224371956933029609626) (lf 138003608961118) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424537) (lf 10738139158) (lf 3424537) (lf 3424537)) (lf 1026915279751708700))) (node (node (node (lf 80999653353768227677749252) (lf 11543085096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 140200686117051) (lf 137999447818248) (lf 140200686117051) (lf 140200686117051)) (node (lf 131407277777063) (lf 6493992579054663139336) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 765702101170208804) (lf 3424597) (lf 3424597))) (node (node (lf 87971199090824) (lf 11543593004) (lf 87971199090824) (lf 87971199090824)) (node (lf 57729796874249) (lf 137999849668630) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007667) (lf 8781316788803793485836) (lf 1007667) (lf 1007667)) (node (lf 3539327) (lf 1071950177185234986) (lf 3539327) (lf 3539327))) (node (node (lf 10847144904496058220550) (lf 112162668904506) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15034097868) (lf 1103496269055787046) (lf 15034097868) (lf 15034097868)) (node (lf 14093884496544365527102) (lf 6272631656766815633428) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 837753097467363352)) (node (node (lf 1958059) (lf 8265123241897275113548) (lf 1958059) (lf 1958059)) (node (lf 1826911) (lf 138001997414468) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 999903577189629974) (lf 3211559) (lf 3211559)) (lf 864793387331960860))))) (node (node (node (node (node (lf 286725) (lf 102261695397916) (lf 286725) (lf 286725)) (node (lf 1450033) (lf 8412724216084984234060) (lf 1450033) (lf 1450033)) (node (lf 69825364451407) (lf 138003608223812) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375401) (lf 122052099637270) (lf 3375401) (lf 3375401))) (node (node (lf 11543879812) (lf 119852807651368) (lf 11543879812) (lf 11543879812)) (node (lf 17114325179) (lf 1130496974085505032) (lf 17114325179) (lf 17114325179)) (node (lf 1071984270166999206) (lf 8560027915313891016712) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3440987) (lf 7674638258362913259556) (lf 3440987) (lf 3440987))) (node (node (lf 50029725442067) (lf 864793387331960884) (lf 50029725442067) (lf 50029725442067)) (node (lf 128106595147913) (lf 138002265882646) (lf 128106595147913) (lf 128106595147913)) (node (lf 2056437) (lf 1044912086343401484) (lf 2056437) (lf 2056437)) (node (lf 3489890315) (lf 1044936280431722544) (lf 3489890315) (lf 3489890315))) (node (node (lf 1892519) (lf 981886980462428218) (lf 1892519) (lf 1892519)) (node (lf 1794259) (lf 1103509463195516966) (lf 1794259) (lf 1794259)) (node (lf 1148555359906676926) (lf 738671708655091732) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 1116976278525083672))) (node (node (node (lf 1089541) (lf 1026930672914726940) (lf 1089541) (lf 1089541)) (node (lf 12550824099) (lf 123159932829786) (lf 12550824099) (lf 12550824099)) (node (lf 123710025212065) (lf 1130525566220091472) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326257) (lf 909828290133966874) (lf 3326257) (lf 3326257))) (node (node (lf 5436219409) (lf 13690830888) (lf 5436219409) (lf 5436219409)) (node (lf 1597507) (lf 1130525561388253192) (lf 1597507) (lf 1597507)) (node (lf 128108608659657) (lf 792708305771692040) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506533) (lf 828755801064947750) (lf 3506533) (lf 3506533))) (node (node (lf 1279072873654419468) (lf 981894675969933364) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 119860459299010) (lf 1130517866014703642) (lf 119860459299010) (lf 119860459299010)) (node (lf 2039929) (lf 747674508521160716) (lf 2039929) (lf 2039929)) (node (lf 425995) (lf 8781695110963702595632) (lf 425995) (lf 425995))) (node (node (lf 58827831861283) (lf 1144016568390074426) (lf 58827831861283) (lf 58827831861283)) (node (lf 14899888326) (lf 1130531061228175402) (lf 14899888326) (lf 14899888326)) (node (lf 3514795) (lf 909828289731313684) (lf 3514795) (lf 3514795)) (lf 119856968712216))) (node (node (node (lf 11074183301) (lf 14630469660) (lf 11074183301) (lf 11074183301)) (node (lf 16711622809) (lf 126458870415456) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 7674476113383164837896) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 91270203244582) (lf 3350935) (lf 3350935))) (node (node (lf 3556974613) (lf 16643981352) (lf 3556974613) (lf 3556974613)) (node (lf 97926681079912863791333380) (lf 1130507969470382092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288176132714901618730) (lf 1071931485487398920) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3285391) (lf 855775194571587622) (lf 3285391) (lf 3285391))) (node (node (lf 6644080675) (lf 1144034160575987764) (lf 6644080675) (lf 6644080675)) (node (lf 114912724082829) (lf 134705744969832) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056411) (lf 909804096448970764) (lf 2056411) (lf 2056411)) (node (lf 16643981319) (lf 936853182003937342) (lf 16643981319) (lf 16643981319))) (node (node (lf 11068262641749675245580) (lf 123158187999296) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232909840411) (lf 1130525564072607792) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 1044916484390453268) (lf 3244303) (lf 3244303)) (lf 112155286634524))) (node (node (node (lf 10201669764) (lf 868380) (lf 10201669764) (lf 10201669764)) (node (lf 12953559227) (lf 16643981418) (lf 12953559227) (lf 12953559227)) (node (lf 1099008067021611172) (lf 720660611901636616) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3342663) (lf 936859783905542218) (lf 3342663) (lf 3342663))) (node (node (lf 1253401) (lf 8486484153190006341676) (lf 1253401) (lf 1253401)) (node (lf 40136939708425) (lf 1130507970007253012) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648386740300103782) (lf 6272559594774731063308) (lf 1648386740300103782) (lf 1648386740300103782)) (node (lf 3375485) (lf 909820588183814186) (lf 3375485) (lf 3375485))) (node (node (lf 88255274378863047984037892) (lf 1144050653250650164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731143) (lf 1130496976098770982) (lf 7449731143) (lf 7449731143)) (node (lf 2007229) (lf 765699907515662356) (lf 2007229) (lf 2007229)) (node (lf 774702701744554008) (lf 1071971067906162768) (lf 774702701744554008) (lf 774702701744554008))) (node (node (lf 8707709976289488486564) (lf 8412724213885960978504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6241869901) (lf 138001460527166) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 792726996127137814) (lf 3244315) (lf 3244315)) (lf 105557411659804)))) (node (node (node (node (lf 548875) (lf 900825483422728220) (lf 548875) (lf 548875)) (node (lf 11215908654132547092496) (lf 9371954907919625748556) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12913288357382577569822) (lf 1130514570432561222) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195179) (lf 87971265708058) (lf 3195179) (lf 3195179))) (node (node (lf 112161729912964) (lf 139646432870440) (lf 112161729912964) (lf 112161729912964)) (node (lf 21475369022) (lf 138001058430984) (lf 21475369022) (lf 21475369022)) (node (lf 66527500755045) (lf 747672309497905160) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277151) (lf 101166076166180) (lf 3277151) (lf 3277151))) (node (node (lf 85232590831888008332066826) (lf 1008908577555300404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1044949476249747592) (lf 134705744510998) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2056419) (lf 7453178237092054122508) (lf 2056419) (lf 2056419)) (node (lf 125351036682247) (lf 909823886718697520) (lf 125351036682247) (lf 125351036682247))) (node (node (lf 26940786663433) (lf 123157785346106) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569875) (lf 138001058709546) (lf 14698569875) (lf 14698569875)) (node (lf 17249018081) (lf 7674593213570546450452) (lf 17249018081) (lf 17249018081)) (lf 8412553050711841521688))) (node (node (node (lf 4630585349) (lf 1144024264971190300) (lf 4630585349) (lf 4630585349)) (node (lf 169328347856916) (lf 1035947768177016922) (lf 169328347856916) (lf 169328347856916)) (node (lf 141302345375905) (lf 134706147213400) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473717) (lf 8191210137324945391642) (lf 3473717) (lf 3473717))) (node (node (lf 1812127763) (lf 1035947767908483112) (lf 1812127763) (lf 1812127763)) (node (lf 13624729795) (lf 1103463281961631756) (lf 13624729795) (lf 13624729795)) (node (lf 128108541542600) (lf 8781442887394336833544) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457383) (lf 7453277330577507614758) (lf 3457383) (lf 3457383))) (node (node (lf 4228112407) (lf 1117002666804314164) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 137999716450340) (lf 1679437) (lf 1679437)) (node (lf 206716307161176) (lf 8560036924712169029644) (lf 206716307161176) (lf 206716307161176)) (node (lf 981886979388424203) (lf 12348751940) (lf 981886979388424203) (lf 981886979388424203))) (node (node (lf 10994736881380117200906) (lf 8265042170506912530496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14899888326) (lf 1103486374122078256) (lf 14899888326) (lf 14899888326)) (node (lf 3227913) (lf 7453340371076686266388) (lf 3227913) (lf 3227913)) (lf 123155503644696))) (node (node (node (lf 319495) (lf 1035951066443415580) (lf 319495) (lf 319495)) (node (lf 34638576050203) (lf 136354475212896) (lf 34638576050203) (lf 34638576050203)) (node (lf 59930162520101) (lf 720657313366704136) (lf 59930162520101) (lf 59930162520101)) (node (lf 3473729) (lf 936845490254381104) (lf 3473729) (lf 3473729))) (node (node (lf 83417800140907063963435012) (lf 94565113954348) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12027628456416746422278) (lf 1103509461450686476) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315742765) (lf 909801897425715208) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 7674755353052736733222) (lf 3359091) (lf 3359091))) (node (node (lf 11208532131) (lf 1117015860944044084) (lf 11208532131) (lf 11208532131)) (node (lf 1062963875027697804) (lf 1103475378200330276) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 893021) (lf 87970862514196) (lf 893021) (lf 893021)) (node (lf 774702701744455704) (lf 936857579513495620) (lf 774702701744455704) (lf 774702701744455704))) (node (node (lf 103915728511147) (lf 126456722931776) (lf 103915728511147) (lf 103915728511147)) (node (lf 104576584825608357357895706) (lf 1130534360165761072) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162391) (lf 909811792090447894) (lf 3162391) (lf 3162391)) (lf 327708))) (node (node (node (lf 13423018121) (lf 1144050653250650140) (lf 13423018121) (lf 13423018121)) (node (lf 1564735) (lf 16442679364) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 738678308946083848) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244363) (lf 1071984265401319528) (lf 3244363) (lf 3244363))) (node (node (lf 48929945329673) (lf 8412724198492798189612) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933166964745) (lf 1130525562193559572) (lf 48933166964745) (lf 48933166964745)) (node (lf 17047609574) (lf 666609715228344332) (lf 17047609574) (lf 17047609574)) (node (lf 3473789) (lf 7674755355251759988778) (lf 3473789) (lf 3473789))) (node (node (lf 125355869642914) (lf 9150449853951027707962) (lf 125355869642914) (lf 125355869642914)) (node (lf 101553310987325458780586000) (lf 1130507971215212582) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9445858999802391134396) (lf 87970862891028) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 10200875032)) (node (node (lf 8707709976289488437388) (lf 9371954905720602493000) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510321693) (lf 1130517868430622782) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 909823886718533654) (lf 3391773) (lf 3391773)) (lf 123151745187868)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026926274868150300) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953460909) (lf 13691076684) (lf 12953460909) (lf 12953460909)) (node (lf 17114587355) (lf 1130525565549002822) (lf 17114587355) (lf 17114587355)) (node (lf 3326251) (lf 828753601236353050) (lf 3326251) (lf 3326251))) (node (node (lf 253963) (lf 102261695397928) (lf 253963) (lf 253963)) (node (lf 106115691323553) (lf 1103490769484300296) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273269289) (lf 8781397851398063046664) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440993) (lf 1044936279626416164) (lf 3440993) (lf 3440993))) (node (node (lf 14631002258) (lf 1144016568389681204) (lf 14631002258) (lf 14631002258)) (node (lf 58829979623499) (lf 1130494776270176282) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 855771899526365196) (lf 1859763) (lf 1859763)) (node (lf 94560953106443) (lf 7674755358550294872112) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 57727649128485) (lf 125356808634426) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241853509) (lf 1130512369530224682) (lf 6241853509) (lf 6241853509)) (node (lf 3187075) (lf 7674611227969055965204) (lf 3187075) (lf 3187075)) (lf 105563317338136))) (node (node (node (lf 2483200005) (lf 1035940071326973980) (lf 2483200005) (lf 2483200005)) (node (lf 12416606375) (lf 1117012562409242714) (lf 12416606375) (lf 12416606375)) (node (lf 1153045214564843680) (lf 1103512766159634536) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391803) (lf 8560199061995336056858) (lf 3391803) (lf 3391803))) (node (node (lf 12013756563) (lf 1026943867054456872) (lf 12013756563) (lf 12013756563)) (node (lf 15235375299) (lf 1103472078054785036) (lf 15235375299) (lf 15235375299)) (node (lf 61030211084363) (lf 101164197281800) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391851) (lf 891813892429758502) (lf 3391851) (lf 3391851))) (node (node (lf 12886220952) (lf 13690830900) (lf 12886220952) (lf 12886220952)) (node (lf 59928551710789) (lf 138000521756720) (lf 59928551710789) (lf 59928551710789)) (node (lf 140754200461496) (lf 8560081960708442816524) (lf 140754200461496) (lf 140754200461496)) (node (lf 13690830859) (lf 111063023157322) (lf 13690830859) (lf 13690830859))) (node (node (lf 1417261) (lf 8265060184905422045248) (lf 1417261) (lf 1417261)) (node (lf 8120901705) (lf 1103490772168654896) (lf 8120901705) (lf 8120901705)) (node (lf 3178765) (lf 81369766592532) (lf 3178765) (lf 3178765)) (lf 126454038577176))) (node (node (node (lf 40134926016521) (lf 1144037459110920220) (lf 40134926016521) (lf 40134926016521)) (node (lf 11585104751532957843482) (lf 15301689444) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13134568226422340206628) (lf 7453151213295266594824) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3195205) (lf 12349341784) (lf 3195205) (lf 3195205))) (node (node (lf 83572884127876) (lf 837764095804915756) (lf 83572884127876) (lf 83572884127876)) (node (lf 12027736546106338197510) (lf 137999447916564) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429720636300764741676) (lf 1044909887320686600) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3408249) (lf 1071947978161979430) (lf 3408249) (lf 3408249))) (node (node (lf 15235080355) (lf 1144039658134208564) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 138001058660388) (lf 5436465227) (lf 5436465227)) (node (lf 2056413) (lf 81369766215700) (lf 2056413) (lf 2056413)) (node (lf 918817891967795224) (lf 114355115524164) (lf 918817891967795224) (lf 918817891967795224))) (node (node (lf 103915460059277) (lf 136352327729216) (lf 103915460059277) (lf 103915460059277)) (node (lf 122610245001371) (lf 134703731900490) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 12349341718) (lf 3293463) (lf 3293463)) (lf 837764092583575580))) (node (node (node (lf 614411) (lf 1008900880973791272) (lf 614411) (lf 614411)) (node (lf 1432179870104240158) (lf 1130484879457419272) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 108203214755541699262988326) (lf 87970057748488) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244369) (lf 747687704002871332) (lf 3244369) (lf 3244369))) (node (node (lf 101715631349909) (lf 9150611975841031946284) (lf 101715631349909) (lf 101715631349909)) (node (lf 48933166948361) (lf 137999044263958) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 666609716570521612) (lf 974899) (lf 974899)) (node (lf 3383707) (lf 936842186887659562) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 8265060181606887161914) (lf 1368103) (lf 1368103)) (node (lf 123709085556937) (lf 1130512369261789222) (lf 123709085556937) (lf 123709085556937)) (node (lf 14093884496544902529118) (lf 87970863054868) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 8412490000317058220056)) (node (node (lf 1958065) (lf 136352864600136) (lf 1958065) (lf 1958065)) (node (lf 15101305051) (lf 1103509464806129726) (lf 15101305051) (lf 15101305051)) (node (lf 3522845) (lf 12348751894) (lf 3522845) (lf 3522845)) (lf 426012)))) (node (node (node (node (lf 1335443) (lf 1116998268757737500) (lf 1335443) (lf 1335443)) (node (lf 3557187603) (lf 9372062994310682837068) (lf 3557187603) (lf 3557187603)) (node (lf 12986944728738600517712) (lf 1130525565817438282) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 765696604954247194) (lf 3178801) (lf 3178801))) (node (node (lf 3288473613) (lf 1008911876090232872) (lf 3288473613) (lf 3288473613)) (node (lf 9445602264933595545776) (lf 1103496267042521096) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500509225) (lf 7674611221371986198536) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375461) (lf 909817290588504100) (lf 3375461) (lf 3375461))) (node (node (lf 15944730714125) (lf 1008911876090232884) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291179273090748661770) (lf 1130507970409906202) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007269) (lf 7453223273088327909388) (lf 2007269) (lf 2007269)) (node (lf 102258474123275) (lf 936845485422542896) (lf 102258474123275) (lf 102258474123275))) (node (node (lf 10920940888539839889416) (lf 9150620990736868098106) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1531274456747098132) (lf 134701583630378) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 3260675) (lf 7453277320681902964756) (lf 3260675) (lf 3260675)) (lf 109961363914776))) (node (node (node (lf 10000343173) (lf 1144026463994478620) (lf 10000343173) (lf 10000343173)) (node (lf 12752191654) (lf 9372063002007264231514) (lf 12752191654) (lf 12752191654)) (node (lf 7181475939) (lf 6272523563778688778248) (lf 7181475939) (lf 7181475939)) (node (lf 3211583) (lf 909817295420342308) (lf 3211583) (lf 3211583))) (node (node (lf 29139004465171) (lf 126450951569448) (lf 29139004465171) (lf 29139004465171)) (node (lf 5167980613) (lf 1103475376589717516) (lf 5167980613) (lf 5167980613)) (node (lf 61030076604459) (lf 891787497708224520) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244397) (lf 999900283486847014) (lf 3244397) (lf 3244397))) (node (node (lf 123158188531864) (lf 1035947767908483124) (lf 123158188531864) (lf 123158188531864)) (node (lf 44535388872717) (lf 138002266587210) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007723) (lf 936849886958714892) (lf 1007723) (lf 1007723)) (node (lf 15033171979) (lf 122058139484248) (lf 15033171979) (lf 15033171979))) (node (node (lf 26941055082509) (lf 9150566950839874437184) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287234073) (lf 1103496269726875696) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293453) (lf 8560199058696801173524) (lf 3293453) (lf 3293453)) (lf 94560953106460))) (node (node (node (lf 79791760605864921497911300) (lf 1117018059967332380) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9224227824150620029098) (lf 15435907174) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1099008067021611234) (lf 87970057207816) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3211591) (lf 10738139204) (lf 3211591) (lf 3211591))) (node (node (lf 10256524826167014998022) (lf 109962706092076) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 126457260597442) (lf 1103478675661520916) (lf 126457260597442) (lf 126457260597442)) (node (lf 1957999) (lf 5682263784414951669772) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 7674638261661448142890) (lf 3506553) (lf 3506553))) (node (node (lf 55528357437477) (lf 868404) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302214727) (lf 1103492970386636836) (lf 5302214727) (lf 5302214727)) (node (lf 2105565) (lf 693635712381304852) (lf 2105565) (lf 2105565)) (node (lf 83569997479960) (lf 1071965570348023878) (lf 83569997479960) (lf 83569997479960))) (node (node (lf 130304007577741) (lf 8265123239698251857992) (lf 130304007577741) (lf 130304007577741)) (node (lf 9224362949183415074970) (lf 134705745166440) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490073) (lf 909817289648668694) (lf 3490073) (lf 3490073)) (lf 11543085084))) (node (node (node (lf 81000833945388945089052676) (lf 1116987273641295912) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 17114341567) (lf 1103472077786349576) (lf 17114341567) (lf 17114341567)) (node (lf 128108608413863) (lf 828752500516749320) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 7453250307880231714852) (lf 3490133) (lf 3490133))) (node (node (lf 101165808427156) (lf 1144008871808679980) (lf 101165808427156) (lf 101165808427156)) (node (lf 57730333745161) (lf 138000118136854) (lf 57730333745161) (lf 57730333745161)) (node (lf 811091) (lf 87970325643276) (lf 811091) (lf 811091)) (node (lf 83564762955787) (lf 855785096081817648) (lf 83564762955787) (lf 83564762955787))) (node (node (lf 1324114368224616454) (lf 9150503897146556252218) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 15034097864) (lf 1130517866820010022) (lf 15034097864) (lf 15034097864)) (node (lf 140203773386943) (lf 6493992585651732906004) (lf 140203773386943) (lf 140203773386943)) (lf 981868287690702872)) (node (node (lf 1564839) (lf 8486484170782192386124) (lf 1564839) (lf 1564839)) (node (lf 53332690034767) (lf 138002265882692) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 111055641018390) (lf 3227943) (lf 3227943)) (lf 918836583665713180))))) (node (node (node (node (node (lf 548869) (lf 12482723868) (lf 548869) (lf 548869)) (node (lf 35737416605737) (lf 1008918473831350348) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825364451359) (lf 134705744511044) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408169) (lf 127550328864790) (lf 3408169) (lf 3408169))) (node (node (lf 13691363460) (lf 123151745187880) (lf 13691363460) (lf 13691363460)) (node (lf 2089151) (lf 1103478674856214536) (lf 2089151) (lf 2089151)) (node (lf 1044962122311188646) (lf 8781388844198808289288) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3490139) (lf 792723700276658212) (lf 3490139) (lf 3490139))) (node (node (lf 50031738724379) (lf 900822184887795764) (lf 50031738724379) (lf 50031738724379)) (node (lf 128107132035209) (lf 138002668584982) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007267) (lf 1071933684510277644) (lf 2007267) (lf 2007267)) (node (lf 102258473926667) (lf 1071957878195994672) (lf 102258473926667) (lf 102258473926667))) (node (node (lf 26940786663461) (lf 119859250413626) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 1130534359494672422) (lf 1728707) (lf 1728707)) (node (lf 17249067257) (lf 6494001592850987663380) (lf 17249067257) (lf 17249067257)) (lf 1143997876691959832))) (node (node (node (lf 872488965) (lf 1035937872303685660) (lf 872488965) (lf 872488965)) (node (lf 12550824083) (lf 9150593986731289870426) (lf 12550824083) (lf 12550824083)) (node (lf 123710025113761) (lf 1103509466014089296) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375413) (lf 101165405241370) (lf 3375413) (lf 3375413))) (node (node (lf 1204243) (lf 1117004865827602472) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 1103509461182251016) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915977) (lf 7453277314084833198088) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539301) (lf 7453250308979743342630) (lf 3539301) (lf 3539301))) (node (node (lf 2080595991) (lf 1008916274136809524) (lf 2080595991) (lf 2080595991)) (node (lf 13691871426) (lf 137999044771866) (lf 13691871426) (lf 13691871426)) (node (lf 66528440295513) (lf 7453232280287582666764) (lf 66528440295513) (lf 66528440295513)) (node (lf 139646432870407) (lf 909831590682116158) (lf 139646432870407) (lf 139646432870407))) (node (node (lf 10994520700901422022666) (lf 136351925076026) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1818834) (lf 1130534359763107882) (lf 1818834) (lf 1818834)) (node (lf 3383707) (lf 936849887495585812) (lf 3383707) (lf 3383707)) (lf 9371927857734559154200))) (node (node (node (lf 738671712145571973) (lf 1117012562409111580) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 136902151184537) (lf 9371981940512506298464) (lf 136902151184537) (lf 136902151184537)) (node (lf 15504007363) (lf 630578720528236552) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 909820593955225642) (lf 3375425) (lf 3375425))) (node (node (lf 1946329093) (lf 17046683688) (lf 1946329093) (lf 1946329093)) (node (lf 1630279) (lf 1130512367516958732) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 7674737322161552801800) (lf 1941613) (lf 1941613)) (node (lf 3309935) (lf 909818389160558630) (lf 3309935) (lf 3309935))) (node (node (lf 2886000675) (lf 1026943867054456884) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323533) (lf 138004279853160) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056379) (lf 8560199054298754662412) (lf 2056379) (lf 2056379)) (node (lf 16643981323) (lf 999903577189843006) (lf 16643981323) (lf 16643981323))) (node (node (lf 11068532859376786292772) (lf 9150593972437638709312) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 50033349713947) (lf 1103509463866605616) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 1071938082557329428) (lf 3260687) (lf 3260687)) (lf 123151745089564))) (node (node (node (lf 109961364447364) (lf 139646433312796) (lf 109961364447364) (lf 109961364447364)) (node (lf 12685107373) (lf 17046683754) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 7453178234893030866952) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 111061412544586) (lf 3408201) (lf 3408201))) (node (node (lf 13745439023113) (lf 981879283881033772) (lf 13745439023113) (lf 13745439023113)) (node (lf 48933703852103) (lf 134700107071508) (lf 48933703852103) (lf 48933703852103)) (node (lf 1648378493627318350) (lf 6493920523659648335884) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3391869) (lf 936842186350690346) (lf 3391869) (lf 3391869))) (node (node (lf 125905692565667) (lf 7379562422871689527354) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 1103478676869480486) (lf 7449862223) (lf 7449862223)) (node (lf 1941725) (lf 792721505279934484) (lf 1941725) (lf 1941725)) (node (lf 83566373699608) (lf 1071978764487606360) (lf 83566373699608) (lf 83566373699608))) (node (node (lf 8707655931444491223180) (lf 1008916274808094792) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6241869853) (lf 1130512370872401982) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 909820588183601174) (lf 3277083) (lf 3277083)) (lf 109955995041820)))) (node (node (node (node (lf 286739) (lf 918839882200645660) (lf 286739) (lf 286739)) (node (lf 1369121227708629008) (lf 125358016593996) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15101321435) (lf 1130517868967493702) (lf 15101321435) (lf 15101321435)) (node (lf 3244331) (lf 1071944682580066330) (lf 3244331) (lf 3244331))) (node (node (lf 139275) (lf 981886979388424232) (lf 139275) (lf 139275)) (node (lf 21475369008) (lf 1130507969201946632) (lf 21475369008) (lf 21475369008)) (node (lf 57731273498665) (lf 7453232278088559411208) (lf 57731273498665) (lf 57731273498665)) (node (lf 3318163) (lf 909828290805055524) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 102261695397940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 127556839325832) (lf 138004682096662) (lf 127556839325832) (lf 127556839325832)) (node (lf 2056403) (lf 693631314334793740) (lf 2056403) (lf 2056403)) (node (lf 229387) (lf 936845484885573680) (lf 229387) (lf 229387))) (node (node (lf 57727649128487) (lf 9150593969139103825978) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973368901) (lf 1130507971483648042) (lf 5973368901) (lf 5973368901)) (node (lf 17249018049) (lf 8560036929110215540756) (lf 17249018049) (lf 17249018049)) (lf 837753100688637976))) (node (node (node (lf 1409392645) (lf 981896874993221660) (lf 1409392645) (lf 1409392645)) (node (lf 1387137825643986964) (lf 126458467762266) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1153045214564942032) (lf 138004682096728) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506485) (lf 7453376403172240179226) (lf 3506485) (lf 3506485))) (node (node (lf 10403094675) (lf 119853881704488) (lf 10403094675) (lf 10403094675)) (node (lf 14161600707) (lf 666609718919331852) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093896) (lf 101164197117960) (lf 136355080093896) (lf 136355080093896)) (node (lf 3309929) (lf 792724799788285990) (lf 3309929) (lf 3309929))) (node (node (lf 6375596055) (lf 1144024264971190324) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921925) (lf 137999850668070) (lf 44535388921925) (lf 44535388921925)) (node (lf 206716307046488) (lf 7453250294686092181516) (lf 206716307046488) (lf 206716307046488)) (node (lf 12482723851) (lf 130854232637508) (lf 12482723851) (lf 12482723851))) (node (node (lf 12550774955) (lf 109964048269376) (lf 12550774955) (lf 12550774955)) (node (lf 6510288969) (lf 1130507971886301232) (lf 6510288969) (lf 6510288969)) (node (lf 3260681) (lf 855765298966937620) (lf 3260681) (lf 3260681)) (lf 9150593950447406153752))) (node (node (node (lf 581639) (lf 123152416636956) (lf 581639) (lf 581639)) (node (lf 32439015923739) (lf 139653010145376) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731139018789) (lf 6124985639985762959368) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506497) (lf 96767761383472) (lf 3506497) (lf 3506497))) (node (node (lf 83572884127876) (lf 11543150636) (lf 83572884127876) (lf 83572884127876)) (node (lf 98531217785703672605851654) (lf 1130534357749841932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 8781559980984648679432) (lf 7315693645) (lf 7315693645)) (node (lf 3391859) (lf 909818390100131878) (lf 3391859) (lf 3391859))) (node (node (lf 11476967587) (lf 1144037459110920244) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132620) (lf 1130496975964553252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 208915397443676) (lf 101165002047508) (lf 208915397443676) (lf 208915397443676)) (node (lf 83566373601304) (lf 108857557303364) (lf 83566373601304) (lf 83566373601304))) (node (node (lf 97318390292621) (lf 9150620994035402981440) (lf 97318390292621) (lf 97318390292621)) (node (lf 104576584816600607743361050) (lf 138001461477438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211543) (lf 84668301131798) (lf 3211543) (lf 3211543)) (lf 136347495235612))) (node (node (node (lf 106507) (lf 94561490010152) (lf 106507) (lf 106507)) (node (lf 35738356244511) (lf 1103458883646619656) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029808136231) (lf 765699906710355976) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293515) (lf 6494001601647080685604) (lf 3293515) (lf 3293515))) (node (node (lf 1261056275853262868) (lf 123156845821996) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 48933703852101) (lf 1103509461987557396) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007735) (lf 7305577262904345001996) (lf 1007735) (lf 1007735)) (node (lf 3506557) (lf 909820589123387434) (lf 3506557) (lf 3506557))) (node (node (lf 125355399856260) (lf 8043681238323460374586) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396576851988690042896) (lf 134701315031078) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089087) (lf 891800697082265620) (lf 2089087) (lf 2089087)) (lf 774702702281457688)) (node (node (lf 1450155) (lf 125357748158536) (lf 1450155) (lf 1450155)) (node (lf 761933) (lf 134702925807678) (lf 761933) (lf 761933)) (node (lf 3440925) (lf 96762929217558) (lf 3440925) (lf 3440925)) (lf 125351036878876)))) (node (node (node (node (lf 1204357) (lf 1035933474257109020) (lf 1204357) (lf 1204357)) (node (lf 12886352044) (lf 1144026463994724428) (lf 12886352044) (lf 12886352044)) (node (lf 139653010940122) (lf 1130534361642156102) (lf 139653010940122) (lf 139653010940122)) (node (lf 3440941) (lf 7453232287984164061210) (lf 3440941) (lf 3440941))) (node (node (lf 647199) (lf 12482723880) (lf 647199) (lf 647199)) (node (lf 106115557171377) (lf 1130512367248523272) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500738633) (lf 6494019600652427411464) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490145) (lf 7453340379872779288612) (lf 3490145) (lf 3490145))) (node (node (lf 14631256219) (lf 900825483422728244) (lf 14631256219) (lf 14631256219)) (node (lf 58829979639883) (lf 1130496975293464602) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 909815095054909452) (lf 1728691) (lf 1728691)) (node (lf 126450682626059) (lf 909823887658270768) (lf 126450682626059) (lf 126450682626059))) (node (node (lf 57727112224777) (lf 9371972912422530613306) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241853461) (lf 1103492970789290026) (lf 6241853461) (lf 6241853461)) (node (lf 3195139) (lf 765693306419363860) (lf 3195139) (lf 3195139)) (lf 8265042148516679974936))) (node (node (node (lf 4630683653) (lf 112157300195356) (lf 4630683653) (lf 4630683653)) (node (lf 12819308711) (lf 1144034160576118874) (lf 12819308711) (lf 12819308711)) (node (lf 1153045214430625952) (lf 5460866824533992112136) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3440955) (lf 936833390794637338) (lf 3440955) (lf 3440955))) (node (node (lf 14161240211) (lf 15033172008) (lf 14161240211) (lf 14161240211)) (node (lf 1017928978064261315) (lf 1130493675819008012) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 61030211084331) (lf 1044936277747367944) (lf 61030211084331) (lf 61030211084331)) (node (lf 3441003) (lf 909828290939273254) (lf 3441003) (lf 3441003))) (node (node (lf 15033704600) (lf 1117004865827602484) (lf 15033704600) (lf 15033704600)) (node (lf 42336231399437) (lf 138001461280830) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905574121656) (lf 8781442889593360089100) (lf 136905574121656) (lf 136905574121656)) (node (lf 1008926169741606923) (lf 1044946176573243466) (lf 1008926169741606923) (lf 1008926169741606923))) (node (node (lf 26941055131685) (lf 9150503900445091135552) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973286937) (lf 1130512369932877872) (lf 5973286937) (lf 5973286937)) (node (lf 3195149) (lf 7674737328758622568468) (lf 3195149) (lf 3195149)) (lf 10201415704))) (node (node (node (lf 40134926082057) (lf 1035953265466703900) (lf 40134926082057) (lf 40134926082057)) (node (lf 11585104749883086422042) (lf 1144039658134257764) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 13134550210374361710628) (lf 7674512142180183867400) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3227973) (lf 909831589071503422) (lf 3227973) (lf 3227973))) (node (node (lf 10000416900) (lf 9150422824656682041388) (lf 10000416900) (lf 10000416900)) (node (lf 13490512067) (lf 1103472078591655956) (lf 13490512067) (lf 13490512067)) (node (lf 15906676941) (lf 1071931485487562760) (lf 15906676941) (lf 15906676941)) (node (lf 3424633) (lf 8781695105466144456742) (lf 3424633) (lf 3424633))) (node (node (lf 8338730055520019054755) (lf 15435874356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 1130507971080994852) (lf 5436465223) (lf 5436465223)) (node (lf 2056381) (lf 1044916484389912596) (lf 2056381) (lf 2056381)) (node (lf 981868287690506264) (lf 1071971067906097220) (lf 981868287690506264) (lf 981868287690506264))) (node (node (lf 103915728511141) (lf 139650862661696) (lf 103915728511141) (lf 103915728511141)) (node (lf 9224371956933029675210) (lf 134704134553680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326231) (lf 10737975318) (lf 3326231) (lf 3326231)) (lf 918828887084204060))) (node (node (node (lf 1155085) (lf 1035922479140667432) (lf 1155085) (lf 1155085)) (node (lf 1432213954964701214) (lf 137997836271624) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 128108608643271) (lf 1071944681372106760) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342673) (lf 8560036937906308562980) (lf 3342673) (lf 3342673))) (node (node (lf 101715094446217) (lf 126455380754476) (lf 101715094446217) (lf 101715094446217)) (node (lf 57729259970569) (lf 16845635606) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007715) (lf 8191020978444014092300) (lf 1007715) (lf 1007715)) (node (lf 3408255) (lf 999892582073565226) (lf 3408255) (lf 3408255))) (node (node (lf 56627600613411) (lf 8486421110491804434490) (lf 56627600613411) (lf 56627600613411)) (node (lf 123159329734856) (lf 1103492970520854566) (lf 123159329734856) (lf 123159329734856)) (node (lf 14093884496544902529086) (lf 1044923084413141012) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 94568200896536)) (node (node (lf 1400999) (lf 139651399532616) (lf 1400999) (lf 1400999)) (node (lf 14832853197) (lf 1130534361105285182) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 909831583300042774) (lf 3227941) (lf 3227941)) (lf 136347495333916)))) (node (node (node (node (lf 1597587) (lf 1144019866924613660) (lf 1597587) (lf 1597587)) (node (lf 1532083) (lf 8412724223781565628506) (lf 1532083) (lf 1532083)) (node (lf 1585320401457348696) (lf 1103509465611436106) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 828759098794573850) (lf 3211569) (lf 3211569))) (node (node (lf 5435957261) (lf 12885426216) (lf 5435957261) (lf 5435957261)) (node (lf 9445602264933595545760) (lf 1130517864806744072) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282128667113555558440) (lf 765686709349597192) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391845) (lf 999889283538681892) (lf 3391845) (lf 3391845))) (node (node (lf 1279072873654468628) (lf 12885426228) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99740291233317385855918090) (lf 137999044608026) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523817079) (lf 7674584201973245181964) (lf 8523817079) (lf 8523817079)) (node (lf 105557411659787) (lf 999895880608448560) (lf 105557411659787) (lf 105557411659787))) (node (node (lf 10920940892388331913224) (lf 9371981919621785370682) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1531274456344330260) (lf 138000118513706) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 3293443) (lf 7674638249566820237332) (lf 3293443) (lf 3293443)) (lf 9150485864056349065240))) (node (node (node (lf 11074084997) (lf 1008926169741606940) (lf 11074084997) (lf 11074084997)) (node (lf 12752142502) (lf 1026943867457142880) (lf 12752142502) (lf 12752142502)) (node (lf 7181492323) (lf 6493884492663606050824) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 90170691616804) (lf 3244351) (lf 3244351))) (node (node (lf 3556941843) (lf 15435874344) (lf 3556941843) (lf 3556941843)) (node (lf 6778593349) (lf 1130496974353940492) (lf 6778593349) (lf 6778593349)) (node (lf 109412288176133265261609034) (lf 909801896486141960) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3309933) (lf 1044936279760633894) (lf 3309933) (lf 3309933))) (node (node (lf 1335331) (lf 119853881704500) (lf 1335331) (lf 1335331)) (node (lf 59928820162573) (lf 138002669240400) (lf 59928820162573) (lf 59928820162573)) (node (lf 1007707) (lf 101164465717260) (lf 1007707) (lf 1007707)) (node (lf 15301640203) (lf 130854232637528) (lf 15301640203) (lf 15301640203))) (node (node (lf 59926672416805) (lf 9371927879724791709760) (lf 59926672416805) (lf 59926672416805)) (node (lf 66526963769369) (lf 1130517867491098672) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 936830092259754004) (lf 3326221) (lf 3326221)) (lf 3489988636))) (node (node (node (lf 79791760605869319544422404) (lf 1144039658134208540) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9224227824150620029082) (lf 136354877866086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074085041039229092) (lf 765686706262425608) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227975) (lf 130852622024772) (lf 3227975) (lf 3227975))) (node (node (lf 1252013892092182534) (lf 9371846803936382615596) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1646665) (lf 792714906532446228) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 720657313635139596) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539321) (lf 792726998811541546) (lf 3539321) (lf 3539321))) (node (node (lf 55528894308389) (lf 139646433312820) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989323) (lf 134701180977188) (lf 6375989323) (lf 6375989323)) (node (lf 2105533) (lf 8559982885914686996500) (lf 2105533) (lf 2105533)) (node (lf 10200776728) (lf 999910174259609674) (lf 10200776728) (lf 10200776728))) (node (node (lf 103915460010125) (lf 981894677043822664) (lf 103915460010125) (lf 103915460010125)) (node (lf 1810525) (lf 138004280049768) (lf 1810525) (lf 1810525)) (node (lf 3522841) (lf 90165859352598) (lf 3522841) (lf 3522841)) (lf 1116987273641295900))) (node (node (node (lf 81000834017446539126980612) (lf 1144008871808172072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 17114341567) (lf 1130493675550572552) (lf 17114341567) (lf 17114341567)) (node (lf 127008828350631) (lf 738665110243147784) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539285) (lf 828759099465662500) (lf 3539285) (lf 3539285))) (node (node (lf 101165338624136) (lf 136350985551916) (lf 101165338624136) (lf 101165338624136)) (node (lf 99135754527527676485861384) (lf 134701985955862) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 811059) (lf 747674506507763724) (lf 811059) (lf 811059)) (node (lf 837753097467133963) (lf 101166881472560) (lf 837753097467133963) (lf 837753097467133963))) (node (node (lf 1324114368157466630) (lf 9371864826031473524794) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1728595) (lf 134701315194918) (lf 1728595) (lf 1728595)) (node (lf 1153061709118554334) (lf 828752501322055700) (lf 1153061709118554334) (lf 1153061709118554334)) (lf 1026904284635496472)) (node (node (lf 1958055) (lf 119860458373196) (lf 1958055) (lf 1958055)) (node (lf 69825498701915) (lf 138002668585028) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 909835981346619414) (lf 3260711) (lf 3260711)) (lf 981886979388424220))))))
set_option maxRecDepth 524288 in
private def p28551 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cc44498ff48b37013403a8361013217142cd85fd211e07e4598508f809a3fe2846c54506522b1c196802700f9422e36885fca06f02b481b5089814241cc25e8a9a969f06f40dc8b4ea10b4214843c2930269421603287bd802e00ec01f803d11f2404c5598b2d15aa2c4408e81bd030e1ef283dc6d10b5941b62a28a9b1f722a5a597c04d031a41b255dc1fd165e2aec57d907b024e3fec58a4b2f80e607e45b24abb95762cba83dc1fd15f641ec0b99081206d420e02580dca10315141b0836516f23ee45ba5037809640da55dc0a1013a2a0c8008abaa0f7029c056907aa0ff08ac7e682528c671bd4319507d81420274816904f14e141ee47c8b14958f15147dc8329158e0d146075079814229ea83bc22b20eb3f54295507383f20294050809d16622e6c5428abf052603e401d806701120dd409d5071824e2c4281dc60d2076083a837c46b14b92ade0db8ab69f5b00f47d6506d80520162606cb7908de303281ed03d00fd16de37185b69feb3fd41074f7f8a8a2c54591846f1f722c822d3c5030a9e3dfc36645798b4e15e2835c5a71fad41a604c85c50b3617f40be506780e601340a39051035241962fd90638dc61832830c04d20a1417e084899aa0632de454d905101423ed22d0c5c10dc216d22cac5f90c0216542d085a90cc640c282ec59b20b7171404c5059813217042e285950b3616a432f9031a062017282bc099059e171482ac6d10cbd414e026804f16e941460a3817aa09f1514389504d8a2208ea825c54506c20d94824cbbb1f722eda821c54311ee410c47d50478f6a1eec822c4df0f6d410e26f8900a083016481fc00301b53e5601f8f94a07b16dc81dc6e30c3d40e636885d0a06f02642e290358b36174407146238b42188a819c12702562c2a818c007059d40be0388073162d40b605280a1153d40ae58c8127160140a658b812715f9409e37085cca04b00ec042502382be233a805c04b2015405e07280649fe702647f985a89ffb1b142f348938a8e150c0d1889b09be224a7f1c54310f221fc26f887697c70c141d44af38132171435ac59b0bfa3fe20b9c17303e62f320b9c6b502e6155c2a9820503f207922e5c5cb0bf11ad680b817303b22f345f18aab0d6a06347f18b868d6b3ff40728ffb16562f8c555804915e616542e68b0f0d6a408609380da95e73ff4072901702e607645e68be3155602840248b490a2216a402c802915e603d480fc1fd04753ff65a48ffd02692f8e5a4901700863e645f1501d894a05ba80dc5950b9a037280cc6e10bf1405e0b981f32025405637185e2a027155c2a981f903d14046370865aa01f0d5c027812b013217142cd865f0599403637185c2a01702b4804c0990b8a401e2cd85d101b905ce0fc8ba702e607cc5e681b716c606e4567900580860212801c5d30d8a17fa7f4c0db00b221ce2e685cb8dc216a2282c6e30b9505ce0b9850503fa07cc5c38bcd030e05b45b1487186060e92389c34506511ad605380ad1fd106962d0860082e721e42a3887103f22e9c0d2850511e6132421e87130e2a1514439854310fe05cc288826d03fa07cc5c3823b179a05e42fe859b0b8a1ad404c809d01422b3c5a48aab200303e47ffc03b00c91ad629c8fed062e15ec25f86f70dd21ad27fecbe305262d227fbc601013216842e441739ff63fdc595416d82da00640b94ffb8a8e151408b4ff9828e05e27fbc127161d3fd604c861d1fe71b842e04ff1808202127f6c54506c60d7c7f5cc171f7230827f2c5431201237e28f85771ee614a2282c5530a1a141422e8feb11be3f9425188dd185e154c28685051fda305c16e84631fdf006c010816a9fdb0b8c6054feb91be23fa7f4c8f916553f967f284a911fd3f9e2bb85a78de6169c372c6e50a9d3f962a9850d0a0a117247cc5470a8a046a46fc5530a1a1414136845d0a8614e4287848b1eea23f47f288df094a23e421f85210a561b4c2d386a908e20b1c1d44fe5876a30ba7bac51f1ee93f8e11b8be29fc3143c1d44fcd9f9a18ca7efc51b094e14ca7eec39d0cfa14b42d2c5a50db93f6e1f6841e9fb3041c08f4fd78a3e18aa7e2cfc50c653f5636a86298dd218a229ac51b0b1e090c29a4fd382a6008a7e8c6790dd21a4a315c53b0af1168e315828d0b46192a7e7c6f31f9b1bd43134fcb845a3e8e2a78fa30c553f262f7867b8db219ea340c6810dea17aa2c0c5430b0117762d285dc9f8f1bd43404fc58dea1b4a7e1c5ef1f831b643154fbf89ae0d227dec6d70db21a52131c25f03f2098a7ddc0b1019d0c9615683249f730ab41954fb7819e00740b74fb5841e17e47d9c6e10c39098e2a382629f63150c2c58faf84d215b27d6c0f300cd3eae3308fa98d8a174a7d3c2dd08ee14627d2c54f0d423e8e36c86ea82a705440a985189f4323fc7cfc267134d3e761fc834e9f37144c1d34f9981f201927cbc0f501b125b61fc835291b7236c133896c9f2b0c1c0344f938a3614d27c8c42706f93e3e216842b0ad93e3609a81370b2210942b64f8b884e105a7c4c30305b93e1e181837c9f0b153c14586e70dd219227c1c3e50a7e0c542658f818792153c3408f7f8dea1b927bec52b08aa1b5434fc6e90d3d3dee287850909b63de61fc856c9eef0f841e54f758a5615dc7b9c6d31ee31bd43794f6f816e04527b6c49d077614ba7b5c4cd1181) (ReplayFast.packedGroup 6 0x434456180490a8613b42338bb316ea10145db4bb380920d8c82e8bb29587028404d8ac29767012432f85fd059e0b945b88bb3028e06340bd50d1878a04ac038804921a22e2c45e8b651722026c0138363031a437a86cc1fb03fe07d40248b9917762de40508405831a051c2a1854709da119c7fb8405135142e60ff81f5078a04ac03885450a8642e486d8fb906560a9454690d8a1bf0b9486bd0d701314376338836ea1b304ac03890d916fa2efc6078bff031a02841b182e520b1436609580710092028c1ac90d916ea2edc0a3818d1fed436e024854318322eec5bc80a306b2051c0c690c9951a3fda85cc1fb078a42e2863c1f3177542fe00882cca173436c45e500fa01e080486e8bf2a01f041c08480710092431c807836903ea08040fd90bf171e42e45d7809b004e06e42d0807aa01f431c03885550a8a154c86f832906560a941a98077040242fc80790c8a1bf431c1e2820117d5437612681fb1741431e12690dd03f6431a86ec24d078a041c0848071009215141b190db06d207ec5cc90d10652026c013832d0b4201f286dc3c50a8a436c19582a521b207ec5cd50db83f62e6286cc071201f028c175900ea1af171483d805ca1ab2b2c8278c24a1a72b3c8278c28a17f2fcc5f68ac5078a42fa868cba1157e2e6c1e2904f1731433e5878bf7015a093408750cd87ce093429c85430a8e12f41e38319029326940d581ad063a15c40a450cb917a0d845d34feb8a8a3faa864c54517ce2fcc7dc83c517d5431e45e83c517412f6e16682e5172110362b9840c96170cb41944aed83ee2cc22d3cb0b15da2b2c056811d0215101e589840716550c8625e8320829708dc5ed41498296052426985a6863309340088013021e0c640d6505980924162862c0990b8e1b143208276a18740dc57e50c18b82026285fd04f17d542f68178b17028e3fda85dcbc908f22eda85cc54506be0d8c5f58fb917cd42de0da820ea16b093413b4ff79fee05ea850c54506c20d9485046cf8dd21b3c28150b382f2180434785d501c542c628890af84da08fa856c049031200ac02c50ab849a09d2854d07b0c413fce7f98060a14f012402d901ba03616a2852c2f517e1428e024802d05ee016a7f4c04920821a3c3008179001e00147f45041809216c42ea90409fdb0d9c7f650a1967a3ee459c509f8d8a190284ec29903b2085a2f2c0ad024e01cc126810b01b640e42f2500d854e0d5c00a8099201a165a84dc68f0c25195e36886568ccb191433250998c861a3c2f445a18b42026284bc04303a6053c0b550958b860262849cb8b049a2eba848d07b0b71036e05680daa11309340d3508580e6069a83ec207051d2c9e138828a96273fec3c04b118dee18d6374863495a31b14308478196222c9c3c08ad1162629e47cbc03d00c92c4e83f8b190f022b44460819316362c4c0228f96964f1e045688b2701ea2c6a593c78115a241fc0728b1915ea2b5402580e10b9a1b842d4908514f22c9c83e802d163d421607b8b1aa0ff07cc821c1f116592ace309868f0b791e0646080bb0f02039458d8b1101f22bd453c8b27009600a48218b1d165a04b455985cd0dc216a483e81f1163141f6050805b05ea2c7a821c23703e6410a83cc1d9200941ce0f98b18a0e31b5c3254781a0621e0457a80e9164d410e58a818d16311fce818878101861fca818c0c501921d722cfc68f0b3d401e2958fe58a9e1b5437486e68c131b2c3044b438a1e0e9257bcb4315ee03ac53d4fdd87020ee41f18fdc8b4b169433e4fe39f7a107a7d9c51f0a552f7e803860e95772aec5b446838dd21a0a5aac30106f11b5e36c86d68b93172404c46798dd219e25a3c21b0459182e3058fb304192cfe2a389a0965b144411f4b29835a183c36885fd15e74144546c46709d9239e10d822a91ab2fac1b08bf690f304fc0d946f38dea1bcc7eb4095812a21ea203cb17097a2c8a04ac20103fa05cc04a8b6b030e06340c78b55151a2f7c01f850d00d20c1457941198212101c5944095812a080455d40958402046404a88d511f2005c7cc854510f205cc0ba81f90a1a2cc425e8fe509be2cf47dc848911ed235656a88cd81f2421a43cc1190a8a151c473887911aa061c084854711aa09b429c88cd0e2b086c83f40958232025402681f90a8a151c38a88e710f223540c68109150a29e40a388f90352007c05380af0c1e0cac53a86d11536166454982a9006e005256ad07115ed1c5608c817303f21c547fd90288e2b05d402685450a1a12f438a818d1fc6119c3dec4891f7240c238ac54514ee2a6c093832b14f2007c47c4119840a05cc02681f90b3603947f28715031a046407c80f514ee2a1453a8073028e02a406d85d30d8a18443de81a920fa4222559c0db015a02a456847bd809a171c2ff809909c605fa08cc715030e063c59f818d040a166c072804d03f215142a38af7166229ec3de8b2d00e603dc56a80a901b61734802816b0dc22acc00e85b5005e046403d811d16212cfe83c80a5168e2cfc7ca8b2c8e2b08142cd8fe502e605d402685450a1a3f8c43c8715091213847dc8ff5211241cc07c84bd16792d3e370860a956f2d3c55b8abe95e7122482148bd8a8a2e647dc8b948e2f0134579459b957601340b981fd0a8a1434842908720f229ec0c6859b167a3ee42448b3906ca11bc38b88bd03f2)) (q (ReplayFast.packedGroup 6 0x2bee2a281190a86105c20c80dd0a8e2f6c5fb835b17e207cc0fc8b0116ea049c0848afb031a225a5bac35b00e2012404c85c10b8a1b8436886710ba20dc45c082f9031a1c5c5cf4b0180e2040c815903716012cd6286854316ea2cd45db4bf181ba01c40248b0317e202b409380eb20112f6e06e81f5170615141008be717b63ee41aa8bea97b70374038804916da2ebc0c68b0317e2049c07582f91fe5001e00382cc972b15142a18bed1f162cda5c3c2eb06ae012410081fb171e2db45d78147031a2e1c16682a505562dc45f54b878a86198c3478601151a05ea5c1c2c71fc1196e233865a96e31514195465b85a6196c370867106e12cd6244818d161f22fc46084df118d25de2a3899a917b137c4bb40dd8232037405080a30b5a07c485845ad8a8a150c59a8f8b177d0dce2a28543062e3e2c0f78b30862f07bc5cd414983de2e9a082c5e30c1a19ac0a440dd8232151406e83131f72041418b8373160a0f1e1ad81ff1fd50dce2a281191f722fec2a1841708320ca41968b75117a07d45db83c7031a00b402482f300ba16b4368867506e522f62a28fb90626150c7f5835b078d0c5e082811901ba22f41b28357161e07fc2a28543082e0ca4126854703ea2dc41ba831712e52dc60248b7d177e2ffc0c6802d05ca01742d486e10bf23fe2587c5450232150c6148ac79f162d22082c5450232150c06e841708320cac1528329065a3ee445e812900e2012404c85c10b8a1b8436885b50ce2197c2e88b0f17f600b40828b8103e22edc59c8ac7037201fa59cc2f306d9041606e854502320cac7dc8543082e0ca419682a5117a01c409480490132170437086710b8a1b4432f8b0f17f600b42e186e30b2e16d420c8147002a04148468c1305f20db2587c049059a0c5e17682e51805037608c85450a86037418b90b103fe30841ad900e862f22f406e824d0a8e0c5c4d04b058a8a150c1e3cc0f1f162ce206ec8bd025201c402480990b86171437186d10bc6183433585d1078e052458280ad01ba03ac60d43c780e204a402480990b8a1b442e883c703fe42c21e3c049161e02b406e80eb185d0f0e276804908ce3fdc0c6819121750526126812900e214e42a18547078e0f0c18c84bd029122f6094811900e215142a38b8306263ee4194832b065a00845b888bd03ee07ec0d981ef036a2e1c7f58b75176e2fec1ad818d005a2b1c81e820e970f15147dc836506ae302c8698b87005a424403f48bd8a8a150c18988bd06ae2e6c7c58b3096e3151419582a51f7201245ca81f703f607bc04c85c10b8a1b8436885a90cbe2e1c5b88c0516e92dc602482cd05aa0b942378b70972b151419582a50626012445e8bdb20ba197a5c1c1190a8a150c5c18b9506b60d84807cc191f162cf25cac12900e2012404c85c50da217445ca81f7183b2bf405680dd01d62e7a5edc04917b52e565ca81ef025201c402480990b8a1b442e88c1d1703012457d80ad01ba03ac5c04c1d809202642e286d10ba21704370861d0a8e2f0c0c68c1d216e06ca60ec5c50da217f4024900e978701245e18b0101d60382602c5c50da217f42e086e10c3a01242a38bb7031a43141074b9580e204a48614b83918609b42888ba7159707dc11f48c383fe04a40fa81fb16ca2e7c5c58afd01d610160c68fe8829707ec5ca41198a8a101456581191f7230545c18c0511862fcc8198c3302960d940388049028e07cc2378c1d1fed230e6028071025209344614c058136028c86a48c39866230c2a28fb9182a0d9460289a98a86151c4d484df1341301602480990b8a1b4432f82cf054e30125c1c405159630cc2a281191f7230541b28071174207dc5c1846f219207e45f9812920b143265658ba1014207bc5e2505983ee2e0c46185451f7230540f79059183b06345e248c38a8a3ee460a82e5180904662028acb1866307408c80a1178a07cc5f981ef174212f41268b3e823310145658c33183a0d848648bf303f22e8425e81190297052c5c14119959607e45d080710206150c2a381f3178a0634461871702322252864c405159630cc1b08071009204a404c85c30dc6178c306866b219207dc5d084bd049a43340d6800f021543262028acb18660d840388129009202642e186e30c1a2e0c8648ba1097a09340a381aca1932b2c5c1840518660d840388129009207bc5e2818d218f02642e286d10bfa151c7fa90c5836a06cc807c13f02f12ff60dc8b0b17652dae55d8b6a97ef05cc5fb4acb8a8a2b2c7dc8b42970f01245c38c17179a302c0c6802d05ca01725d9c02700fd2b2e1e284051fda04ac0388bb317322ff45f581fd03e62ca45654bfd878a2ecc5cc840518423fb40958071009209342b990b103e22eec05090c4976710147f68071025601241e281ef1776028404c85c10dc216a40fb8b79031a2ff4016805d05ea306a594c0a1218d2b2e5bc8bbb031a1c5a202c07100921514807840516523ee40fd8c151742301401682e5176630948278acb013607d40ff8bc5170606e40a3818d034e017485cd07b0c1d2ece038804901460d5c0fa81ff04022f145c18bf3031a04a486b4b29880a403c03880490a8630740fa81ff040207ec5e28b8317e62e840508147031a04a45d9831716512ece02485432191101685c836903f607fc0fa83c50256403c038854521b23ee4827832b054a) (ReplayFast.packedGroup 6 0x2c645908b15162e00b417280a1031a01742d486e10bf22bca06ec66b021e19ac06e8ffb000e2cac0458b1916462c5403a8361023204b457a4119831a028402490c6821f07dc7fd808a81bb001c2a28547170603747dc832b1642007c08d40dd83ea3fec0f7808b800e101a02ad0110b51001e2a280dd000e0284051808b021e2b0c5df904f165208040b981fd0cbe2da45db81f9171612f44578055032213844ef410f83e6022e00380a301420374045810f208616b45fd8bc4821f037400380a10146022c0a585450a8604642d68baf179a2e2c5e281f70ae62da40878bb71166001c05080dd0a8a150c02a819109c2278a08cc11903e2001c55d80a306e6022c0a480dd0142052c2a28543062e2bdc580857303de22cc00380dd0a8a150c02a819113c60c045d243178a8a14342a182c708de122451885731601052e2a2850d0a86151c5df8bed18520c5c1268985131612f426f8c1913063ee40f884888117001c05080dd0a8a151c04581f518262ebc12681ff16d2052c5db888f000e028406e85450a8e01540c8896f09c30c045e4414b83ea0b1c00380a1014616b45a1408b800e028c05081f5177d001e06e907f0116001c0a5817303fa17041b2908103f2432c0c6861c82970804003c08b01ba15142a18547029619ac7f685c3000e09344c2898b09c2196a003c08b0cd63fb4003854511aa2fdc5f98fb906ca2c12335c1ff1659052e045851102963fb42e1866b06ca2b2c865466b8a8a150c32dcac71865170e0458fed000e15146148c2506ca0d845828fb9183117068258bcc829707ec4618b8e811741fc06e814b011617040b981fd0b86196c30ec04900a2151428685430a8e223c45988af09be068c25e87bd1159170e04585c103fa05cc0a580dd00e2040c02485450a8607e45b2818d116622bc26f902920d11706100808b8296001c06e8071009215141e380990b861b8c306866b10f218742e088e517ee2f9c7dc8beb097a0c8418f8013065a06a40da81b901162b122e0c61d10f2001c1e380710092052c04c85c30dc619ac2e086e10b6a03742a2871717da2fdc5cf8beb209e2ff456247178e2e1872472c24d1809187630e8007078e07dc03890c290f307fc30ec007078e01c402480990b821b842d4814b0c3a2db40c68be5005a429402e461d800e18741e3c129172a2e6a1e1c32d06f1052e003907f01ba15142a18547177e0f0c1e38bcd03fa2da432f8bb7029607e45c584bd130a28dc457824f032206245e48bab0602277c02b87a3048a24fc51a822b0ce3147c83a465f83fa2da45e685570a8a14342a98547058e11bc2448a2d1306197c0d084bd03462eec472904f03d10f1e1e1826d09ba2dd2003c511000e0d5c1ad83551fd60f1c2f1c201047d052e2a29048800f41fc06e85450296178c0fe80071162196e0c68b6a800f001c83f814b0bc607f40b98b350cb6197e0fc8b8a8cb715147dc8bbb01ba30322f1c14b000e037403880490a8a151c32d81f70bc604a404c85c50da217444c3824d17b5196e581814b0786001c06e80710092151c30e8bf716da178c5ff818d08ce3fd47fb81b510f1187603880490132171436885d10b821b8430e83c301ba15142a185471476261c1388213031a2e022f1c54517ee2f9c5c78fb9181d0f0e83f807100922ebc09480990b8a1b442e88bc2829708040ff8b03000e41fc038854302962db40fd83c3171d052e38b8543000e178c27681fb02962a3423c82fb1749178e83f80710a862ebc09481fb03fe2e2c5b483c3828e0f0a003c0dd0a1a0b1c00385e303fa05cc2448bfe8bc7001c17580dd009215142a185e302522e6c5fb841717fe106432d45e3800e178c0fb80dd05d601c40248545013217042e186e10dc619c4335865f17ee2e3c5cf836f16162faa32fc0070bc607dc038804901321704370867101ba0bac32f8717849a302a32fc5450a862e9c51d83710ae6106420b8ba08bc7001c16380dd00e2012428684890bc6300c04c45e38b8a1b4432f8716821f0b1c28684890a8a150c5d78b69179a2f142b9846f1461001e100907f03fe001c0948b86800f0bac0388049182a02642e085c50dc21b442d4865f021e302c1268b6d031a001c02e410f80e2012483f80990b8a1b4432f85c30dc6178c0d080dd2126043a60acc1505d607ec546c0710a862d940c68a8d15a9305683f8c1383f62e2a607cbeb181b12f45194c0b81ba30162a28547130d300e0948bf717ff15142a18a3b1466137c5174bfb975e2f345f8c5450a86151c126857313152f6e0248c1c973f0aac1904b038252049c5814b9b825204ac5f94b7d83e62cb2583c00500b12c060f78ba095fb197457dc6e30cd51c5e02482eb0e2d043e85f810e95ef15142a18c15182e15cc51d4ad5809202642e086e10b5201740028ff6957707bc5b24717858e0b3416982a505562dc46068c20823307bc5c740dd8232037438b80a101462e540f985ac8e2f1c5c0fe8b008e2f2bec5c185450232150c0818051173e13745808bdb160e3e2c56a904d15ee2aec8508071009202642e085c50dc21b442d485d103f216b40c6871700b240fc57e4b0780e215145be8bbf181e2c1c0c68fb9024e30641b0871703f22e6a5edc1f316012e7e06e8bf704022c025bac20117ed2c0608c80dd172a2bee06e8afb03fe2fdc1ad81fd17e1))) (q (q (ReplayFast.packedGroup 6 0x16202fc04900bd016e024805a80c3012403044c58a7a1312261c53d0985130629e84c0897f14f425f43cd8a7e0f321e4c53f0791042e038810a82f301340bc407f80de01fa040c06f010106a603981a8821b01c408642d1809e0b42167c04f059d01ee037807a863b01d418e42cd809e0b3216ac04f05a90b4e02782d282ff01340bf417b809a05ea0bec04d02f9038e02580e281bf012c06f40e18096038218dc07506350c7e03a831e80fb01bc03e41ad80e606b22bac53b0ae909462a08250879f14fc1e743cb8a7e0f2a35cc53f1eed095e2a0825684ab150412a42538a82094a2bbc53b0aed15ee29d857a835701cc0d545db8db2176a350c6d90d411a6637486cc8bdb1ba42f645998da216622fbc6d10bed19a637090c08ca71b8433446518ca61942318c6530c6117d632985f48bbf194c2ef46978d321a5a343c6990d0d19f634c867c8be71a642f946b38d961ae2356c6cb0d591a8e36586a28a071bd428146a98dea1aca322c6f50d51135632284d48d7b191436446b18c8a1ac2348c6450d2119de32286768d1f1a3c35e46c58d1e1b1a357c68f0d5d1a36362868c8b2f1b8c2cb46558dc619522a7c6f10a9d1b9e377854e8d9b1b9c2a746c18dda153a35fc6eb0a9d140e366850289ab1b0426a46bd8d7e13522cec6bd09a900562ce80148b33166400a45978b2e005213ac24d025209d2544c0ad00964082542c0451f75117e28e845e8b0b150c2c2425f8a8e097a2bfc5430afd160e2a185828a67146c29943d98a8a0f621edc54507b50f762a283dc87af15141eb445d8a3a1172232c51d08c9118628e846088c7147423145378a3614da130c54704c109762a3825c834f0c4c0d34a83800e41b253fc007155529ee0038aa494f3001c5514a77800e2a7a53ac007153529c60038a96946b001c5494a31800e2a22516c0071509278e0038a8293bf001c53f4983800e29da4b7c00714e923e60038a7091cb001c53c48d5800e2a3a461c5890ad9182e30581a8915f03b47a148ad89ae15b2449cc55023a310a447c62d0c331b2c30c48799b4a21de0508b2e868f0d1c7c747d7810e021409a87d709b609a40f247d7810e021409b813509b6077c2c88f788fab136c0f247bd837234ea30fcd17023a35c2309c073049a06b4309868f0b7a16b4001807a8c1b06a430686e30c3e083414481348e2f06e40db8d1c8b5b01cc094824d0b5a042a35ac6b51a821c5c3c0ce97007e19aa38bc071028e06e40d4860d0dc6187c04e8187041d1ad601d866b9f323c9a32dc04d0282061c85945fd828e01cc02685c71a1a06e40d4860f0da217f47fc81870c3b187401f8e108b8f04b40a38073009a09342e345d18bce174432d465f89b60d2232dc03b1c8e3e6477045d18ba21902321c03b202d1906705863f807618767cc8e248ba3051c039824d035a183c36885d10076405c06d8df32002376206dc129009a036a2f3ce170076405c6f180ad009604a4753824d17be179a300c0ad024e17e6050804d20362cba2f3c073035a06ac0a181b5200a39ca2e9c5e10b9b04a40508049049a01cc06d85cd0ba6174437086c50da216a42f386110c7e06ac10390aa8bcf012403990410d1e184c58381ac8bcb010406745e181d63b3a2e3c0ad035a40d430745ad8b5a06b22e2cfe90b8703ac77745ad95a2179a2d3c68f0c85167e094824d1ff209dc2fe86d10c7d101e780818d19610dce0968fe886431e045ff85c3167d0c6601f8064834f07cc06e410f8dc21782082c0150b3e180206ecffb165a07dc06e81ff080d03760828bcf020a2cb406e81f1175e001c54781f7171e2fac2ab85550aa603e40a5806516ae079401e803b036e2b9456285c517c9041606e851106e604140878238820b03741b985c7049a2cb40fb9043025240bc2ab85510aa6151c144829d01f2052c03281e5007a00ec33590ab0c86190431e868f0d8a1b8c2f4866f0c2204145dd8ae915922adc08e87d4820b04a42a285430b4e0c647c585ad020a0c848674105820a2f345b18143034d169e12681290b4e0f145f890ce86e72cb40fb81ff000e2a6c1b98aaa8b8f037459681f720862e340038a8517322e2c2ab85550aa603e40a5806503ca00f401d8adb157e2adc5c885c586a2047419b87d681bb037459b45c3820e219206ecb3d165a19ac06e8aec8b8305340b740dd849a151c06e8b488b5b0d541b08c288b430b641d440998132171c362868d0811138601f806886e7001c2a38a85049a03720d3c24d00e2183408281a703722b3a18bc5c70131052e01f8f98829301342f241198b4201fa087c0f90269037625e89a0811729ec003c00703fa0372003cffb01ba001c04581f9162d022e5be800716322c540c6854501163ee45908313021e025c04880dd16260124286811902e612247bf889310ee41448098595209e0bac592411984020372045cffb01ba07e406e82010115043e7fd80dd0292052c7fd811916fa15147dc80dd000e012458a8b2116320634087817306ca11bc0fc90bc82333fec06e8119029708dc0038b1a823304640a4cffb01420374003907282333fec5be80dd04da001c58c8b23162a04641b08b74823306340038b2300ea0374024809903f2171435a8b1681bb001c06e8ffb163903762a280dd1f723f82087c5451f72001c024854303f62dc400f88f9163e) (ReplayFast.packedGroup 6 0x61c0a3804d00e608246398e3d1ca639a401d8fff00d203dc7ca83051ae237647328e5b1cc202ac093803684130d1c14982090f7b039409a4347831e061c0a3804d00e6101c7478f37007617f40348f951b4a37cc1828f331e5202ac0938f31006f029401b900c841306340a3829304120d1c300c0f5026908261498091041206a43079039026a03e456d4347852606340c3908701f2320462a8c61015618046658a7515322afc02183468c03049c0c686010402333a300c04d00e60d6c804420d8c16051c3de80a1041a180468b81b9151d18360a38a848c0308343de80a10c16051c300860d01ca03d469d81b9004e2a8a306c1470c1a2b24572cd0101d63512564c1470c1a22bc6804601841a1ef43058ac901ca2b1c0dc8cf10c023402563c1470352183c83d8ac6959308343de860b028e1834678908f034a16c443b80e71a011836050807303721832106c20d0f7a2b24568cdd901d6399a564c20d0f7a02846ec80ad024e396c01685f6841b1ef4050860b028e01cc0d5820d01ca2b245688ff1036a1832568cda501da3cd2567c5cb211d2b2607290868deb1bd407380ed1c0521e683d805c8deb35440758dba841b02840a386f51592010c55f8acf10f23fc40da820d03520a24307907b00c2001c5ea8f35068e0be479948798dea2b3c84781a50b6221e2567c0f5211e06942d88ac695932a947478aa501ea36043008ddc8deb421c37a4ac7814221dc02c802d1b611bd6003814717aa1bd45638da4954b02840db8aa4958f21dc561c5a9150b40640bc47bd8c16051c3de8a85159e2b0c04e8c431a76051c0a5871715752b0e0a38ad101ca0c645634a858f7a2a143218c72950b1ef4072864314ea2a6437a8c5518c203a466647bd8f7a02745428d1718862b0c0a58d3a958b0a9c1674ac3813a078c38b8d3b01f21dda542c7bd014a02443058ac518e639945428e3d158641842ff8fa915923762561cf951cd211b45614a85828e06dc0d4860f1ca640e47ff80f71ae22a146ec4ac58c162b14572804315d22bb60da808495d3182c5628091028e06a4307903915b632c21a3c087068e04e256dca9914ea1bb462a80ab15b52b960a38c81036e2aea56dd08318c12b160d580a500762b147d680f3010e233409b83751e652b16562860b028e06a4307903901223ffc07c8da51be62a1605590828f7b182c0a38a850f7a2b3e5678d1683cf345c30f81e71ae11ef60a387bd15a3310c567c1b915752b2605690829127310c44981e718a91ef6563814b0f7a051c55dc1a91576183a563c1470e2e2a3a0f3c02f00f5078e0f3856903c52a163058147150a31cc5478ac5836a4092561ce61156f0c0c2704a858c162a1455b4abf8086077c0424ab7956e06d40db900519012aee8458178956f051c5474a858c1640044578df282e300740b848afa11e400c544460b915e390a067cfc7079102ce3688a85019e116c0598518841b01cc106860b0c42001483d805895570be47674aa5828600ac551c1a92172016254fc03102862a5e03d8ab3035122be0d588af1a4e06e404e8a97191e009c75b908701ca03d46f18d8b024e02b408e807b0b722a6e81c9082952f17f46c5811d005e01ec2da8b4f0352050c739814b1d6d2a4e85c805c951f40ec0d44a8d8a9e237e328828c915f22bc6c58eb72002378c64780e7014200a45448fa90b5e016c76782f51d8d22be5bc8b770dda3ada439c05910e62a223ebc5871f251bb607a86f48cb71624209857e8bef01642d49027210517468008eb68b8b17dc30741ab835617442e28e211db634cc7258f09028e171c6ce824d035a183c84581790bfa101c65380f503123a0c309ca85047d17f60798f968b8f04742e945c58b8a391c2e285c71c15179618284e08b8f06ac0a385d10b8e183c8458179031e06340c38611213e171411e8c731a2e395c04e81b904ea184c144861f1cd238f407b803d0da20924254806a8b8f06a42f281b91a1917160d585c71c3617446978ee3025208f46f380ad0bfa326c0c6809d025202b42fe85c5193517f60a5865b1cf9171e0d581470ba208f42e38e291a1a37340dc85fd0352319c307818d0d6b422c84745c7828e17943079039211605e40c685c70d6a32e22e3c18d030e04a42e385e718c1171e0a585c71bb917960d681a9049a06e46a045d1835617447848e2102523b6c1268147035a183c81c85e71bd917462e881ab0dda386c64d80a1031a179238ac37d068e0de237ac0410fad179677181291bce3fa407280e71b261794378c223047d1bb60d585d10dd918f60d690630c791bb60a386ed1972063484785fb034a418c2d881a9036a3fc46d688af10ed1bb60a386ed031a319c630824d025202b40d6860f0ddf40e407146ed828e423c2fd81a520c606b40d4824d036a319c6e68ff1014204b482080e71ab5174e05585ac8ba3174c2e88e568ba700ec7cc823c8357385c7618ea71d5a093409485d31a4e06e40d5860f2072378c2f3c0ad01c5174e70b8ec31d4e3ab42f38c8f0ba6378a2f3c5e71d85046603781188dd701347fb45798a7615e22cac04f0b29167e026859e8dd301cc84446e381462ce2206c36708191b8629d906a8b3708142cd46d98a763dd2368c0451f6d098e2a382628d9b01bc5d946cb8a821c52364c04502d51b1e29d88de80bb012402e40598092)) (q (ReplayFast.packedGroup 6 0xdc0f9810f0592138c2158e5718e6079c0a48df288570b24087842b0bfa32c2271c10f059202ec27187808857079c21544e3958e19ac2718cb08593043c0a382c90b7a18466b880ab0b5a395a2dec10f059216f455545d39e4e051c31f45bd821e051c01b82c90b7a32e42e98c548b7b03e4282c29902690b260a38611158e138c0a382c90855138e0a3842b20022a6a215c147153d0b2669d9025036a06a43078f27085637ca066c03703e60b2477082c91dc6043c066803709c6062473e85050c26391a282ce7d20f234bc70d8d93023a187401385cf1f5216dc2d7807d00b60af477244e39c363b8c0948fe91bcd0d1e0a08ac32159033601b81f30199071e08e8d930bfa391a066c0370592326c0878ee3068e3b8470d8129040a079c2de8d931a5e02ac017811d0dda16dc282901509c601ec03e80cd0216134c473888f038d1bb62e7861d81b6379a271c02f0b6e141403d815b01990d1e1648c9b1dc2386c0f38d930b7a34bc08e87ca859300dc0f9861d1c520b240968dcc8277109c09d42c989c6187401b810f1546382c3768e25031238446868027028e0a6430982c900b616a45a78abf03510b2668680271ab6373416f814700e6013405490830b9e17547d48597034a0c5c15282c902fe0d1c71746ed8dda3432551ce0b15460624708909d1c492a8e30685a9215a2a8a564c189154741e47084297852e15b2547c5890826160a30ec4e3021e18740c48147006e1c545518e971e4e350472b8299151e36b4309c0f50c252a3e08e8a8f157f06d410b4aa3821e051c12681ad0c1e40e406d907b006e138c30e81890e2a3404013805b1c060bd46fe463f8c7e34ea2e3cd1d0b8e360238ac71520f23a5a38ac147049a06b4307903901b641e46ee46ed804e1bb230ec037021e1874271463f8b8e369230ec1470c7e37dc12681ad0c1e41ec85680591bba009c30e463f95463fa230ed0791a01138e01b81f309c5079e01e81e689c7043c2718e2918ce382c31f8d0d1b9a04b430e85fd1ab518760a380a92106173c83181a903761872271c10f006e1c542718781828e184672b824d035a183c81c80db1bb1138e0a38073009a2b1c3c08cb9049a04a40d6860f0c22418c845909f212a05fc13b84e303ea333a3c0c5f70f02051c2e38149157d2b1e0a3811d153e19ae5638dad007a19aa563c147049a06b4307903901b62afe2fe8d5095573c9c0a385ad0156369238ac037021e051c5558a9f028e2a6c81281db04c21c5472b4aab821e051c54f810f028e2a6c0a39025007606d40d4860f20723e6479380db1be52a8e09481271bed2a7e65c824d035a183c81c80db18c12a6e2e28d408e2b09344d0460181b638022e2c24d035a3404307842ba072036a087c03703e617146478ea71d8610ac693809b0c02009c70b810f0b52016c2da807d15563b3416f83c28c03385c2158d27006e04747218d8b1d6e0a64300460b884e04e213ac28904e910b62c585808857390c2e28c8f006e3adc7538e1716f22ddc14c81dd1d9a028c30590791ce6050c12681ad0c1e41ec38a41dd8272085c216842b03b607742b64715a0f239cc015805b0e2a2aac766410f849a043c5a78a97001e06b254bc24d0252042a38ac2df16f22ddc14c821703b61c522e2ce17006e17147218eb70bfa362c6938ea7029639cc0a187178b8e182e0f98ec28b8b17447214165828606a42e2816481670a9c1664037816600dc780434788ce0b7201bc0b3006e3b82106c46b09cd00de05980371c4906ae7b083671ebd02ce0d5820d068e3ab40598e4a8bef06ec54f40b39db6388469988cd194e026c013860b1b3a37b409380b30bee03ac78b40b381ea2ee45dd818903223a0c78c80450165182e30580ed1e2d182e0a3804d0c16064478c8ded023a02ac03881271e2e009c04d8a9b0b7201f41968a971e2a1c5c1bc4a9785f2429a547c02701362a5a305c02701361bb22fcc21b04a10d1e1a3820d035617e470d8d0d1c16051c0dc809d119a319c0c68a8e8bf30d1c10681ab006e34bc72388cd193617e42e18de68bf3233464d818d013a379c0138872868f385c3058ea6841b06ac1a38a75041a3ab465385f91c951bb656780588bef02b42fb45f99c4201c476d8147009a2ee43768ded1b3a049c05680e7005217e4457818903223a0c78c8abf0e2a1c5e1808f131e1a0a9c8418fa9002917e60268f15014617e402d85a90e2e19a22fccf1505f23c5a106c34714ea08347538b97193617e46c986ed1c8d17e670d80ab1bce049c07385f8912707840ef856c841b224c1a38ac9041a2a8a552c2f900c108360728893068e08346338e0b154a03d47088ac700862bb2551c893068e2a8c564c18d006e319a551c1ab041a421c7054a9988d63ed40bd48938c16385a1a3c3471ffe03e4725471786b6080478d4347868e16f67ff80f91c8d101e33490dc868f00ec01b8f991c1508260d2817883cf03dc03240378c16051c0d5820d030e06340c7803704122cf459d8d1718e638f47298e690372027401f81a9213616f40f380f7016508260c7818d030e051c10485fd080e0d1c0d48c610c1e049c05686ee8413082469d8da50372027408e802f152d08261a381a9213616f438b80a5013a08246218d1d1f2a351a38bc8cd11250d1e0dc87170296310a104cccb02963a6a01bc18f031a) (ReplayFast.packedGroup 6 0x1403d45e7824e179a5e4c387056a14625e2c3d50649038e09680e297871bb4297465b951e080432d4bbf85062a3a5c1c38517052eee1f183f110892ba61328ae897732ee406480c50eb52ee63bf80c30fdd2ede34081209767151c132856c975f14842944bab8b223eba5d3c03d00d52e9627f822e97430afc5cfc43d08a52e6e27984f516c52e6613e8b48972f0e141eb8ac707592e5610081729723147c2944b8f857e2aaa5c3c441170d2e3622082d9090d2e2e35f8fc1045505260a4805c970f129422e4b05960a107a5c1c413074d0a8e09982a297030dd421b4b7d8cfa0e6a5bcc6d50c522d1a5bbc22d0c621b7c2964b758d4618b25b8cfa311cd2db636a862911cd1e061f4878096d7122c22f478187621b9c35f867d0f012da61d98b6587020e725b1c39d16bb08b45abc6310cfd2d262c5858296871b043518452967f110428c44c18c86130259ec21b1f952cee1ff83ca96730e141ee4b37804e016c84886cc8b4b16941ce4b3595860e6a597c11d1a31070e3148699038608c2594c6830d26107a592c0eb01c12c7e2918576963b3ba40f78f10849f150412786ce8de71bcc3694b1b87020f2a58cccf501d6336a589c3c506352ace0dc8ab29617011406a4ab380f62acc8424b0787023e0a582c6970dcd2c0e15485970b552c06324828c95ef012c8044af5828606ec842408d88c6135c26c808c95e7050c0db81a895db3f043254ae984f22b9610f825c95b72584568c88909322542567c43b08a903662c7856c81a7036400b80d2959312a429942478b1e091c7c94ac7855a0b7235bc6a10d6d2b0e33e86e6957f0ffc1f0841e957713243004aab8cf21a7c22984fd07352a8e138825489871b0435984c28c6f18dc54fcfc1168d2a6e136825e915b17cc37343cd87fe0f32447c51f0a591ef61fb851d11591a5634986950cf21e0636b839d09e614b238bc4450886008a2e5c3ed0b951c561c283d88deb099c2b645c387c6170a376d071051919ae06481228c871acc360464184da0a3231fc6330bd518f62f785f50dae187e2a784ef0a591876372821b0c66095a309cfe50a51184610d82568c0301d403985c48bef16042f0c1fb04b9174e36b86b68ba33f9429645cb80e201bc09045c78d0a1b5c29645c5887a130a2e1c381079d16f6026866320aa069482d800b02f516d600b816a8b5b15a42b583488a0b0fdc1ee44e392da0ca2236c04502dd10d62368127086911b62368dcb025e38b2236c12d025204c46e84435825604a46fd4055859e015402e4431a04e16d2215c51d02dd0b2e01680a103320bdc02e42af805a0b94167805500b509d601d808683bb136c1a841c788d2139a087c4350aba10c206dc12d2105023e1c283f5081e0f5a03ec0af0225014e04f8033067a01fa01bc113022e02dc1eb4007806e001c0298ea71bce01f42e18c9a80fb391c072808f1dda01f404f8fff1a5d023e0728e1b1dc20c6473e8ee5007207740a08071009a079c6c9806d01560c1c1818ef11dd611b4153810502f501f670d8eed1dc201c402690011f3234bc0f98025038e3b8c7728129067a01f42da866906b607d47794053800e023c06d810f00a6026c37a842b15c9043e1578e0b055e023c003803704ea0b2c658810f000d0b2e0f38c7284eb051c63980e51ffe187c0f9861081b709d40038ad101b509d606d800704ea37340758e3284eb00dc003808f0f7a051c14a829904ea3c9a06dc2af18e600dc003808f01b6043e0728f9681b7382c0a380e506323ffc30f80db03e6043a157c037011e051c00380e5055e17f46338135052a32e413ac24d0c7a09d2164c413085d0abe01b8007055e32c401b8007055e389401b8007011e0abc07286430ba60a5409a42af81ca1412087cd410bee3a5a06dc5ad0b8e02ac2fb8cf0819b0ac41578518811f001c0478c8f0bc2378a047c08f03ce3ada047ce43006e001c07283191ce6362c70b81430ba21c5c6934007806e043c0668007011e326c04d8d2f1c36036c83c8e7c81b707cc06d41498b9605ea06dc18902823b8c6f380db200605e2047c0071c8e043c0668007011e34bc04f8eed03ba00dc0f9814883bb3b840a580f91cfa01b40c583071de105260038e1b021e379c77180db0baa06940bc81411cfa052c11e408f800e40047704007819a02440878037028e052404d80071a1a2b2404782cb1ab5023e5648dcd0152423c8019082800f03340a4809b021e00dc003808f03e63502047c1470b89001e06681490146043c01b808f09c6001c0c482c91fe207647478b5d1d360a640ee44e3811e043c215c14705973fc40da8aba811f00dc0f9808e859341e471e408f819a05240878147011e013401b82c91cae35c412680ab005206b4307907b2116166483c82a51c7a062402f906105be0b2c23382dd1cc10b260a4810f006e0b240c48714859303340a4808f021e00dc1648da5015600a47938147009a09340d6860f20f6422c2cc805f20c20a9416f82cb08ce0b7479842c981460b24047842b015600a42718299000e2fa40ee44e3828e013412681ad0c1e41ec81c908b0b32017c06d9061054a0b7c165846705ba37fa215c8af1aa10b260a38f41049a06b430790390c010526066810f0292319c3208d0d013e38c47058e25029603e40368e1106060c1c0dd8e2f1c6a11b40c590668293)))) (q (q (q (ReplayFast.packedGroup 6 0x40960b0815f10f9211e4238a2707ce214a423c3e107da211a810c05701e1406e80d87ed07ce24ea80dc3e107da1faa80bc81107c2204a7f1cfe30a59382e2e886bf09ea382a807c5d10a42218a509c51f0a42284a806c15b1169402e26484cd0fb5402610f828104b93ff67fe883b07d6214a7fec3f307da282a502ca0507d60fb44194a05940a0fcc4254f759eea24c41f987ec9eeb0fac1f687e895373f5c0818a9a8ba713247ba848d0ba53fe6268869896fb2df4352483f87e220fa7fbcfa5173d1e0606487809feb03141ce4feb8c623faa41fc3e307d220fa501c3e307de280a350c6a10c953fce29085d09fe3137c29185749fdb0e0459a4feb89ea08aa4fdc3e307de0fa44fd4fe5818a3a0a7f0c65d0b753dde1f88f769fb3030c3c34fd596ba0e8278acf150d493f161d889489f7b2dd41184fbb843e08ea7dbc65120f93ed632585db01e13ebe57682309f5b39f41174fa380ee049258ac49716293e662bf84dd097d3c062908f009f2f0ec42e84c6798ce153a7bfc6c10d663dd27bbcf3714853dd621f84df097d3d06132821f04f2097a79bc3b11e6b0324741483187de0fa41f888309e4f1a9435386310cfa3c9c1174f3187623a0e5cd8e82875b0e141d64f278a020e7a78dc4cb0992281278cc4cb099220ca78ac67d07413c4e7ea85289d9b03245cd8ecc9e1b0e3408883d89e13057c5674f01891a14aa779c62f0c6219f42a784f9073d3bc614185829ddb37541cf4eeb855a0c9a46fc8df0df53b9626486989dc714f421e84c91dc33e9422a46f58a8e1bd276dc5430a313b36725852c8d8f394c36340d984d20362763c5870b053b0e610846481ab007c00d80d49d5b146c2c6856c8b8b13242e24ea7856a0caa74dc58b0afd39a629e843f0a421b3c7344e978a822cf22fcc2711f663f142fc46718cfa1a92321c671168d130e37284c31f8e190a70bc1071c4d1be670b86f89d1f0ec41da89e89d0714b46ecc6d50c5219e46ec4e7d8a020e72609cc130a5d2d2613d8b489ce714ec6ff4e698daa14aa619c6990d7e1b547e08c330a552f265e4832a9ccb03241184ac395860e7a730c4df13e1396e26f8a449caf032406287629ca7137c4ab4e4b983a1b52723c3890a31210e06488429c87032406287529c7b144c05c4e35871202e2718c49718a9101e05284068b8f147c2e34e2f803605ba06cc51b01b138b67de852e9c5318447e688e69c4b1bcc29644c5887e137c2624e2186ea10ba70dc16908c5385e36b8fb29c2303244344e0b9f8208b2700c48b0a5537fe34c86d51f65130e29e84c29bfb09c43654baf8a761a6436a8b908ba7174c5d74dfb8daa14a26fbc3af1be703246ba4ded815e035a6f3c8650992216a6f1c4c91481374629e84c91ba137764ab84df12c537661ce8dd58a0208b230ec5410c39374621e84c2990314ec28f85d097433f94297490f8a8214f44874b69875e0ec4496495f8a7614f44af4b2b92a213244ae4b23870a0e9a590c0a50425071e1b281c69533063c54c40318062320258bc3e316d12c562648ba0879b0f841e6440d8262103218dc35506351b3604d86cc8c0301c42a2807516463ee45908073162e07dc58a81fb165614343004da58b1636926e6c5870a65372e2c68f929b7700ec0344db18b0e16026d6c01b064d1c6623780548c8713f41e7461980e201cc30841c98e860724392460188de12243a041c98c0214f4263871b0d8201bc03986190392056c38c46018a7a131c26c873f0c8618026d2c27d0b01368e247815d09a22b3a6cec01d002e05ba6c9c2990271362e28b823a8b2b0a9c168405580aa16522bec57d082d36060a3817e9ae3105438a4d5b8b12160a6a8c04501ad20be1f1882e9a8f351c52a84cf1429351e26584c9141d20be1f883ef105d2cbe5978e0c9a8b1ec416087a0925311042414825925203244124d41a0060382699c3e71fb134be224802286370aa4197831a9a4f11e416e4d1d842e07bc0f54d1780720bc422782c49a1b0f5420b436d8052028402c409f85de0cf404f83570b76415433a83b306d9340609b8bab0269333e2678452999710ec246852b0daa1a7c367854908a50e6e1f18381073532e62ba8f730a5932c61ea811499570a3c21186970c9d329e28b823e993702a406d4c8f831a0dca640c1bd00fd0a6e20486910bad0a5e14d829698e705040bc4c678c6208c2630c52b1faa08b21a3c189068d31563798fb2834f069c53a4b6587c62d92621c2df096130ce27a822c8013198482a8fa920b600248414c2f887a132422a4c298882117a612c51307512fa65f48c92984312c4257844108c5307631482309837147c2ba4c1984e23f5a60bc2ab06353056093900a98271b54607c629045530365bc852e9817168c5a34c0587d2107a02ac013000a015232ac2c50caa16aa601c5a920220b325fec4d90ad92fee0628c58855f0a9c1574bf7830e06246544bf396ea08aa5f8d0a9041d2fb66b480e71ba92fae32886fa97d3061c6554be79b4631440c88d8697cb2d5c5a34bdf843e08fa5edc18d031239fa5eac4d908c92f3e2208486979b03347c445958b2a05ea559c5130a2e055a43cc21f0bd3099c12f45bb854e0b8c166410b828205ea03dc8790ce9019e01d8066801f195c3364003849a06e403d810b0006003c559407b8bd23ff484d85bb0dd2) (ReplayFast.packedGroup 6 0xc540675165848a03fa8b1c4d708c91c661b287188cab00b415483370caa026c02e516187e21a628aec01b00d11236246915d1189222e45d888b02c221f28afc15b02ba254a246d15f1172123445f515f89261264529515d94b2123c52f515b893629628acc18d1a5945560159154a2af0664030503f831a40fa8aac19300b1454e7fd88e4a2a3009c02d514f83de2ba28a6cfcd04a5342e03980711a15452e01f816f02d6452626c845c9a3b14cc2ad855f1a39451e183837ca28b1104251845ea28711ac08586030d62127a009c00d00261baa273c4cd09cd45061fa841107b140ce1dc83f10ba12fce81984f117e540ce819852a9d0703241f88e8297e302845f8805ca27f0d541b742b58a260f7415a8326a27b145c1d3477387720ec43b9513b87120ea289cc58d0a6531a605080a518d144de46091358996229200ac2a90072005286bc04921ad1896052820f06de19dc3124d17865e345a899c3570b7544c61ae82ab059944a68948648967f09b459f512f81420172896c4d9170d44ae1f48f309f9f3f3c5a34beb97d643e2894c635224f086c1294fa59f4a333a7f1c3e907623f8a892c5410436140a2d2c5a50a5104160a0810518e538861fc8e20a1a70fe486944bf899212fa891c4db1c352e7e2648b9ea243135c2314031813a00c2886c4d92219441e29d9106a21314ec884434d8b1a4312004c04b00110d2e1a685670695447e179802d00b540fe2ff85af00b200140bd4c1580e2305281ec03f1fa5070681e85490382070c81f503d8d321afc3248fc1207a0a3a88ec57f0402160a88dc4eb0b0144660648b46a193041c8644fc39a6634be7e18b4684c316040fd8d2f04c202d408a46ed8dda14aa7e4c3e70702030c1ce8fc91a6542f685e90f8972329942658a188de71bcc5c85117842a07b288ac2dd0751391e7b98e46a2270e9c888c517047126ce1f183ef1365000e04e80029fdb0f8c7f6490784e2241a887c515047127661f483ef13b14436222816708bd31c60b5814d04752fb65f68c70812b28c404a88f8a217086c88151098a8214f44d251078a7e15044c5510589ea18aa87fc54521fd440e1388252a2030fa421150ff9ee6428204ac1f9012a06e451650fd8a2a11722dac01d0b6943ee7678ccd031a3c5a4b8c3b1076a25c285ac44308c5039e6ba8ddb01ce31d284cc4bd0351168e2d1822a952f08ec0fe8238920702ac54b90992169068e0d18902a1f309c414650f786460d22877cf730a312f6e8778c7d17b639c287ac15b11cd068e53481a313550596015818902c93dce1108f72a1df43d48774f738446008a65cc51f1ee5273e77c8f49049a38ea4cec5750af6148c4ce8271139d25e628f8cb8868f028c1a348bd917a25e287ac193030e322a876ccb71e0a063475f49f9871243b24f6c9ed13f1271e10d8c12936343d44d883af138d43d61da83b1135927e64fc83af14a127b61da83b113d943ce1388250a1e303146ba50ef9d562f6c65150eba1d63aac0c88ca296db2db47d950ed84461462873c36b21cd42362958fb3211943ae0c78199191543a649a836b1255439e15e83af1ea91be637c8c1aa1cb0e2c19350e391ba0edc3bb44e389c63e72870c38107c62d7225fc43d097d125e24b84991141437e28f8a3aa1bb126444f50db84f62a3a164c58905912d765ae86e4a1b32fac2bb467395f619ca86ac58d1fbd434e2c68b8094030f8c1f78a009a5f0a142fb4bf397e61152223c519088e34ba868c5010795433e1c08a9b8daa1b4c3418f7115360f2a712c51f1c494336052836ea1972d74313469d85820afc4ed40cf819e1a72864c6830795396e72d8a4e82e301140b850c78766031473ec6bf1f9619ec73e5035a06a133426488f2a18b09147c94ff78a7a3fda861c15d0ecd28a629f853d1451430629f853d146542fe14690bd95da08b285dc48b1b9942e620b83a6a16f12a46e64f738a5a3dcc2bb503789ba0fec81b50b383f610b2858cfb70a9d42b61c3851896bb3f1c1e54b17818a2d7458b50ab848a14da854c23704b92c161d88b04a14f1a6437b8574a14b14ec29e8a68a1430e1428c4f9987f63e6284fc0c5162d42160a185990c1e421284ec55b08c93f961dc8fe4a12b11042305093848208e2848c2d90905423e1e58b3f87f6160a35cc3810d71288e29f853d14452cee28e8b3e946f14f451b461f8c3e18c411584fb09ea17424f5c38116751e7e4f5879e8f2f0ec41da83b90f2d27ae1d983b713d54236290895a96d3081c145494d8702289a3d7c7af125a0ebc4a647af96d20ed4493479f8f5e0ebc3cf4225844a097249fc53f0a7a24fa844c889093a24aa843c49312ad420e12f8225844a089c0115081888a055a4e9c9d3137a3e0c4db461f8dbe187a83fc32b06a141ce1418238a0db299c2668900a0d713cc1e7503ba076132c26688e29bab37541e5506994661334474506794ca133447f505d894614da82cc15b0455414626688eea09b135c5c3504b819240aa51bc53b0a7e28da824c21f0506097a821c21f050609727f6c53f1fd9410634c903f8c920a3a81ec1bd046140ee50a84d311f540de2c3857ea06b295426888fa9c17382c27784fb16ed40ce7be86d509fe303a5f9c4f517e540be2f785f51f82153c27d822ca0570fb408f487582c2057c43a4ba59f822e92814c3ff1fe1)) (q (ReplayFast.packedGroup 6 0x5062dd8ce319ea33b467480f9029601b467083070282061c67991330412198a2ddc17f03fe33ea0bfc17f19ce11a433a417f88d233b41b28cf50b76198c0d2831919c207c4671846f028205fa33ac06519da0d9400d806d19ea0b7c18385bb19e64154052867506de0cb41938e9489cf0c1c03644e5853233a2250c0a300b9127e036846981f233a21b8c0a506e1100e67582d3825a336a106c36505a5071e0c78187031a33e46708c37038e3e5467941c7841a30dc0e38ce8841b02940c682eb0e3105ee1ea8fb8801b0244235818f20c2180c35e817b097a0034678417b84da11ac10684e506ce05ec0a381f919c905ee235818f02f6180c35884a11fae1bec328908b0c420a34109400188d6000456a400d801a0526235818f03f233940a39061153240640db85a919c233b41658ab7186d0036679800d19de3ee40a48cdd024e336a0a4c3d519ee04bc66d40018002002c0a442e999b62c647f4400da2b200341748b20801b0034174c199032a30dc6748ce1038f052c66f400da2b211a417480a506ae013c557820f001a0b3c33190550d5e1b1433a849f0942071c27484e7219a0dc41f58ff90dca1bdc3548abb20b609cc2018fd6801b02948ac820f08d20ba41ab804f001a0b4c33190550d5e1b1433a905b094213a427390cd06e209cc20183eb0dc1456623482e906ae188482a82d29eab0bb467a4cd18c6e449a4c2c98519860bac7aa498585c20b94668479f8a7a26123cbc7970f3d44fe0cc81931d4143b607580ed1a9943ae1d8891d076203244094fd9903a032449047d39ee608e23a6c74d018603143e9474d8e9a03243b749858a7e15044c24e959d2a36e419b8cf29d2b0cf41978cf080f7028c03d8caa9cdf14742e04e5780360b726c7c07315ed34d62e790630dd12cde04d8b36996f010406b4cab865e44fa56ac19115a931f61cb8c2a98930d14775401187da32aa004caf7001200441664c3f987e3a5475f8189196d30fe61f8191031631f261fce71032e322a61dcc491a6a30fc0c78c3a9a6b06440cc8d20989334d48ac8c489b0f43ac8764c899cae3f643fc4c4f831606446434be797ce313c62d818d1b1d31e605a8112989f361c0c78c4e97d32fa46448e6f18f22fa46448e6f18f532265f48195032e062c6444c79831e31e2894c07901920492758c0c91d61436637385f3023d2cbe5978d749b0f06440cc8d86a19306ec0dc8d7ca17b0fb45465083843642f280bc0c11acd39be0c88199032e39ba806cce1089e33b2725c49902be392c7d94e7789ae117270dc53d09960fcc34c4505803e0e2c089850490a70fa44294d938a9a332e24c8e768fff0f8c1f887fe9187150c4614981999626041f687fe99970f9c1f088009887405c1f683e71371303e011811121052db61f583f3100129b626c8e1a920f09c486c90f8817b087405e822c889b09c489490f8874b0bcc6034397874a45ac05d8509120e0e5c07f8be317b90e5e1cb91791b26113242ecc0f09fe115a226c44d120e1d2e28e851b0a121d2c1d4444da2f20e9407c844d01ca45ac5538b0d178e00a405480a110b9241e8bc83a522d612cc07c8757154e00a48b583a5072e11340728b0d01520df461380a310bb016c2d4902701bd11361cb9179074a45ac16f84b301f2113455382f906fa309a259c51d0a3612c45ee444d8a3a146c62143978a120e9c209890722d614741c88397019229b4114885d096611347d944b390be057c3e8444d8daa0fec28e853b0a3e1be473986cf0966113442c4a6d8a36241c06488690a120e9c209890701920e5c1c88399081e0fec1d4916b0a3a142c2b283b514da217c4208fb315362db44014a6d999620ac16c8860920f45e41d2813322d614241d38413081e14241d383fb0a16159428d89071242248c3f2891b07220e5c7d98a9b0daa432448249078a3625841cc8509074e0fec1d48391072e0ed44838a6d05b2423436a851d16561a62483c50b0aca24bc4928fb318aa2a6c48348c9910e251c0ae88c890eb21d480688ec90bb032428d885d02be1f3a8c1c4ff0455460628e851b095545fe18084b0a2f30e9405d917901f545f62848be30ead45e68b5851d0a3614245a283a9060a12c23abc51d0a3612c21d2d17907491d2e16c84aa874b0e9428d87b8874b1e0c1da879d07621eb4064839707220e648be916b0a16159432d83a507f6103c3a587630eae17847d98a9b0ea145f628e8bb8874b158c2ac8509074a45cc2174dfb89a237ea665c43b0a4214ac66586d504521a7c22b517b84fe2a3a8bcc51b077245de06280c30fed45d60648822a2e70c04603485d8a3a146c42e51718146447a7fbc4c91fed45b61d883b90f5945ae8b5851d0a361f340648adaa2d745ac24c849b22da45be28e851b0a121684246516d8a3627d28b5c51d0a3645ac1da8a5890bb254c064885ca2d745a48b582d91f0945ae28e8824a2d314241d44f858a3a146c24645e182be2db212dc25b0bc13ac61f88fca87a715047c242b385660f4c1954dfb82c22fca555caab1bf539de0af8bf29c8f136422f4c859c8e008a5f4ce7717d2321273bce77031a06247444e779cee064c7584c93832a061c6494e4d8146393218bc04901420c5a236c14d08d9459e1ff8c1a801f0aa418e800f0589022601d8088887b010c04440cf87c60e0421e82c1199e) (ReplayFast.packedGroup 6 0xb4c0068cf300aa01340048ce3029230dc0c686c519da00b4179809121ae16a40058a84812300b417984a0801b05040a48c37009a0024671818d012e100c0fc8ce5001a1ad4336400d801a004c677809308ce0b74152809119e233ec04b840303f2339425e805507860c72049c09119e233ec0068097080607e467284bd0012338c0a38055009a052461b818d012641842fd906315f606b41258379065a0c7c1e0810901c5025e026800919c61b140488cf100ea052461b8055031a1394104400d812233c403a8cfb002633bc02a804d0012338c0a48c37031a1b1416f830101b6082467c86210d8611ac006821309d209cc675409199f601340048ce3029230dc0c686c50122071c6754091802633bc02a8149186e01340048ce3031a07e40068ce519f20c04563846720c233b480c802d0b520ba468b4055802633bc026800919c6052461b818d0d8a071c58c8ceb03f233940488cf30282015467d836119da33c40168ac700b20c042d48cf9203211ac8304091809a002467186c5029230dc0c681c719d60d6c358405582821aba009c055012e004a02ac00919c602440268149186e06343628f5500a90246237814119f5004e026800919c61b140a08cfb06ca004a004c00919e605241b88c36801307fc67d804d029230dc0488179033233e46748301001233ba0bcc1ff19f607dc67281fd19d6052461b86c505be01cc0248ced005a01742d485b10c46084c66f828919b604b433483670c1633da05bc02b032601742d886230ce90246026809119f2052461b819919da0bdc450409195622ab40488cef08fa0b7415880b7215902460a48c3703fe33ec026800919d101366738ac5012233cc673804d06b61baa026c1790c1a33940398149186e024467986bd19ce0134024829720b505e667381f30805024667382d503e2338c04881ef19ca051c0a08cfb009a085c0f981b519d636042fd85ff20c61a3484c86e919e2337467d8fb902f60f042068cf68123024467c82d50602050467d81ef19ca05f45aa832d009a05e41a18cf119da0d8425e82a9063a0a5c33642d599de050467d8365009a052461b81f319d633d46768cdb054e04b416a8fab16490a5e8458d8082f32ac4556829719d101360f88ce308ce024467c817903ea33ec2378cef009a2b1c5578cf316aa085c0be81dc955f07bc0488cf903ea33ec0f88ce308de33bc233804d158e33c40a48c3719ca33b425e836906c200b41798e95001e112c256404d85be024467c81f519f60c0467681ef029230dc0168cf30d7a07c4671835b03e62c64026805a81232b14048846b0dd707d467d4091829230dc56a8ac5029207bc672809120c240642d48149186e2abc0a486eb186d2b560c88ac583e2338a38cc2f119551bbe72b80688c1b07bc67345bd846a03322d9c35705c22b121b8c1f119ce336c58c8ad50b52409c0fe80e1025a33aa174c2f519e9036e83d908b1a3901ee676802d05f2063403d8cf10b6619dc2d4902705f206345638ced06e233dc66d8b25012e049c06d8cdc838f336c09682e880130d9467a86c505da16f467280730012338c0e38718801333d4176823719d6336c58c812d001116f636285bd03ee071c67145bd85da1c6467044e589ca33d20a0c1f519ce337c0a08c370b7a063437745bd99ea1b140fd85bd19ca16a430686ef83fe338a2dec141186e1bac272c2f519d905f61bc83f906f905e62728cde812330dc66d8b190d8a339c0f88ce3032207d467d846b012205f2071c11b19b902de11a8ce8802711bc0e385bd00260b52049c093227502d605a80b708fd036e01686bd00f60dbc678832d1789024e00b809301b601a461b40db81b6339c362801f01260b742338cf51632038c7d485af207e338c23e8cf905fa455a06dc01f01260b7406d81f50d5d024e3778fa90b5e052461b809319c607c467386c502f233cc58c8ad58d8a2b520bcc301163233e48518cec8127052461b86ef1f5216bc2ea81a505be34740bc8ce70126036a0bcc2df02f2064467c830116322b54679417982f2017268ec18d1a2e05e600281788ddf337c0a08c3701c7336c0538b1901bd036e66d804b014e007c0fa81f103e607bc67d8ce319d6339409680730dde416c35e8cf301c60c0467c846b1b02069418185d5186e2c6406d40e385ba119c07190031b01082610490d686e30b7c20d83590cee0dc2026c04d19ca01cc2d484030cd1345e0c6912e99c307dc671417d9a8205f2590c1a51b012b5688f8cec8d7b028c35e40b385c202ca000c19100011bae58c80608d8b028435eccdf028230da332c0a122a911a601f816f0882452a0a4c14119bd00360fc81fd03e633946718ce700e6051c35e80a10dd6003417d814919e505fe09685ba8283050467c817f19d203e40a58ce1032a339c14c8d1d049105fe674846903e2339c0fb8ce5029605fa301c30322ba3e2224fc6030cca1652234cce3028233e424f8cfb08d20c640368ce105be062c8069142893f338c0a08cf903ea339c0c781fb19ca11a418c817f99c2078c0db887a8283127c677817f19f60504362449f860a127a55bc0cd05b92abe17b8cec95330aa468b46c583ea339a35ec46b0d63080467d46af99f60d6c1b2836706c233cc6778cf719e20b647dc840f06f919d60db820e88ff11fc28c45bb80e6416a104c02d19d9))) (q (q (ReplayFast.packedGroup 6 0x2c8c20780b5158e15ac33683850aae15a40da8b770c16279c59c83450f56119422e815903ae05a40e8851509da0b7c54b824901ca0ea438b8f87014e30e413682370d9630f42d18b3718760b2c6838cff1a0a12dc83742cb81be22bc7d48d251a5a34842d782ca8b47168c63b4c3d987a168c6504c3d966e3442365c4ed1c1e382425b895d0d96268261ccd1b18722cdc63285a398de12dc4ae84b71a1227442d189a0987333f461c8c41187a342612684b7134133f667e8d091a2a344468984b70b99346e68d8b3718ed279e305807d18f2279c12480fb179a0ea25bbc26904ce33bc591840f16ee1eaa5dcc1ff047d2dde2b585650aae157c2b4916311260d4a563d04d0f55279e63c8a968f330ecc526447792c221a44ea8a6b189e269a201c56b0ad20c041a440b59646103c1fd826719de0e142b582690abe02d486283a908ee2ce415687990a2a0c9c20187ab965631c4264886514922c945324799958e157c8628cef070a155c6788b3b04da31c466f84c913e638c45324477881e15942ab83d518f22d7406682dd08820df42d68d46816b0e1413382690aca155c2af879918f2044c1d48b5d019a0b7405a8477047614cc12447999646103c1c282690ad6157c59c879916ee14cc2518ac707511e661348b23081e04f43cc87aa93cb04f43d5c9e509921eaa4f2c0d312ba40c46ba47ab81a61e6e5dc8d748f331e641d783b70f5213243d547998f320ecc4f284c913cd1e663cc84c90f352dde09e82490f2e3952407c7fd101e1fa441e8b771075342e61290fe96ef086c5bb4cfb813a04625bbc51f19b62ddc06487fc99f3242466d8938992b32544aa4a1d9d06253a49bc83b126e032450e4cf782b2118a67aca0d164a20f2379c919121224e449b82710de533ce48c8e83101d33c62b2855708fe08fa44ac15f1bf9224644884c9112933be2af8415223933b669786ea99d7202c59289aa99d303240628750900b20144ae4ce7900e03244884ce3881e2c8a402c0c91009337e53384c914b532f63d884c90f6d287649b897d136e420c50e4c93918a222444b8643118d19b6649855f19be2b24265832d19c6257413384cb1926337c4d0866d0abe2b24196837719ce27a465e885099cf132c87389f28cdb157c56489f3075e0edc3364ce38ad6157c671466d870a431433687ac99bf0e141338cdf19d2339c4d383b10cda2632674c38512c20ec4336894a99cf337c1968b9104d20ec459183fb081e10544e28851149e0324672cfcf1831338e207885299c33a0c3fd4cdf99be33742658e8310c9337e1968b9096af2d5c1174cdd8996257266dc2711c49331e486891d1832253a40ac0c91029330642d89511e6a296265ec2bd00c132ae60c8c959eee217a649c26904ce133c591841518e3216c4ca89cb12a2296c627c2710436032485f4c45866a0cec1a08d4282cb134c26784cb000e0ce41988d31188a34a40b28d1e87bb044c1ee41e19cee078235ac5230d69141619185048bc312642f04c378326324a18bc073062d305e1ad90cc8cd70fc43354bfd87da0482001c12900052fb61ae8c1681670d5c0594095a02602525e2c0a11c992ece04d9150850b01bc6854261850a09824cecc1b1339130e29f84c2974f09a488b4b8187e23b32481c129120509fe13f90b296eb0fdc87b4b5d8a8a4282594c3f9170127ae1f189ea964b0fc479b4b19808a3f4a589c0f7174d26161fc84370ab60d22173c3d5065501ee03d898505da0b9c1718cc080f701ec58982f505de331a589cf4d05f232f203dc07b1e9d10f61fc84d706ea0d220f0c46108ba078421e4aab87d60b041d88aaa95f70efc7168fda95ab14c47b44acb818635d2562c44b09551a860fb825c8307368c350907c82af060c0ab48c387f2230a558c21f20e52abe1f3810716b92ab626d86f4954b14745fe407b80f63d6a542c4a70a6d214e1bc842e8dd703241f8811e8d8b28ec083886a8d87297c26f8a648d7b03e403646b5887e137c23946b19c9e182c78e46af8192207a33ac15b02ba2542336c40f074d19a63248b268c43086c117460d8b0e431213cc2790bff087c11c427b84f60f822fdcfef02f23dcc63845d182be11522d8c4151645168e10d85a288ab1b042a786a30c62115227bc4d102c21a7c3148455a3061152274c88f0dbe194487c44e587d23e5a250c3e9218d11ae1dd888e881b031411844038a3a448c87f43e18b160a740fa858087873f5c37b86350d06434412943718b222eca1a1c35f16250c7e35f84f708a50c7622e844320fd0ba6020808685ab0f841ff8b29079505ee0af817b04610b4e01f806a854b15042e842978e2e1182139c2731dae3a8c0c48cd884e7313c64a81971cf1084e5748279159508261608cce838f13dc7be41ad88821294230417d8aba0d4a0bdcb7508ad05e6022803f01fd042608490de8293351c546414189de2e82084c65b1449038e06180c50fe9036e06180c50fd5025e2ad85690539024e1ba896c812327fc2678a2a80f726141798cc880c30fc40648be50741015626c8462809b0fc442940138a7e4382006c0e501a62fb2005c0af022900260068cf3029230dc026800919c60634362800b19d607e4672801308ce418480c85a919ea2c645524013801a33cc0098cef029230dc026800919c606343628cf516320be403d80608017) (ReplayFast.packedGroup 6 0x7dc0ff8fb9010202b46e18ef7023a000a056c071078a0d7c04c8c150092318a040ce0303563052017c0e51a9234fc07a80f90012340c6238a8901423ea460a85af06ce21dc6a581ff1a55005601780151a7e00d421380150abe02040804015805e109c038803501ca001400a8049015a34646ba871303aa077c0ed8cb71cce392471f8e4f014e39740a1802b16061992056c051017603ea00ac035084e00bc00a80bb005e109c01a855f01f63464040c275165236ea00ac0e5000a02045448fa9002a02b407b8c4703aa077c64f8143190502b600481d503be365c0a18d84802b0204056804b00e2005407b8d74802b311c38981df199a320c00a8cc2805f109c01a800504ce06d40178e548103355407b8c62805f104c883842707f603946ed8a890b9e3ea480a85b70b5e00bc07b8c750d9a2ecc1968e5d066e0b9473383251cc500be6ed8127015a01dc0818b2f1aea04340178e5d07c60e040408341066e3e023c2d01f0fa5036e09481271bf100d61338005022e034c40782690ad6157c01a81f9026a080421b8b2f0e2635d408c8e0d020e036c3d18e491cd612f4733403588ee1e142b7880f0ad615942ab855f0ad200d43bdcd01086d04660618ce90ef504161998118806b099c002811701a63e2c597871303aa077c0ed803503fe35d47068e591cce3924735824d097a030c3c740359aea383403880ab1bb6399c71f8e4f1cba391402582a9006a061c082478584d215ac2af87610f261e141338005022e104c48c880f1c1a041c4f287a68f271e1413384131232203c3c989e5818226d60698d7482330d5408c499187ce047c2f785eb1f823f1c6ea4919901e00141338477082625143c38fc91229203e13382690abe203c48c86e10ff124662af856b01a624644bac135086d24663f187e5026a1d3c21980e707f6336c3fb84e72271203e3af8785101d207e0f8823e901f034c87847858aae15942b585691a011e0606290828ec304d421946e188264472365cbe516c91876062875e8b47086c0838b4704da4532272c315123111de2b585650aae157c2b48d0108650e861f880c9205e1baa05ad1770ec203243c2400599c602d4134826719de00141c2856b0c3a0f641fd83a1115e33bc2b48477129e1fe448a83ed0a822c1223bc47710aa203c4c8447799d615043c0880b103e15041f483b109ca1a645b88ba11fe613cc37b81590916218c59a8c2913cd0e861d0826904ce02d46778476874314ec13480050ad21b2c2d186bf1f8219ec3708baf12d2122c48f881b01920e843108159089e11944e546e187621b824b4c26704d225aa370c269138a1b2e36583e90ad60e1430e83d907f61b84400cbeb18311b86133898c8d9715ac1c2861d07b20fec13380050dc209c44c680050a76147c272461d84ce00140818b2307f625d430e88010d9626d464083b113191b2e002897504d2099c677861d0a76040c59183fb10021a6437b89e512d2331c1d886ca93cb2794409496984d2099c0028b2312ea187408183fb100225a44f2c53b0a3e3e5a4b4c53b0c2a25a2400c26904ce0fc41f487ed1002204c60c8b1122151876677861d07e20fa442a461d84ce02d4677861d122a33ac4c8461d820609a467780050a82187449189e5103d1876002897519de150434c869316460fec30e894f0ff20ec47ed49e7889e32aa30ec541000a099c677897516e2056437286330206449c136861d034231e41c283a913ce21541d88cf1201d279e37385f30242410403b820503c525d61338103016a33bc002897510da29444b289ab07da15044f2c6e70be61baa4bac26716460fec08180b504d200144ba49b584e214ec37285790c6613d488149758a76013434c86bf0dca1b9c37b8fc10c6617cc484898f1012412c4894909921209c449bd105220524267ec8b47124122be43689651356203e2a086148f5725d41f687fc8de707e40f14431886201fa365cc8107da1f8c27487e4816b338c677826904ce157c05a466d9aee31340cc8d668c4b145454b461587e2032459e45a387e20fa440940b5a18a02d43ca87910f761d7c6278782816b04f406980e3016a0dbe1d98d74816b293c4a589c521062632002c26704d2157c6778b23081e02d400290c5159232f463884c914920ecc4f242cb876637ca002c0b51646103c1fd826719de19b41c28269000a0b2c1b789370b42284c30a85a3076226d22d1c48b0a561b4c7b885a3183233d230ac3b112e9168e4848c1912710dbe49b85a3136a0dbc4ba45a389161bcc592880e85970014591840f07f6099c677866d0ad609a42b28569059643f45ae82b502062e4423281590b460ec44078cf3170233e22d1c9b512ea24c46fe8a0c89ab15a45c3436f99f2336c67a42cb9a8e00162b582670a0a02d4591840f19de19b413485650ad206d456382cb095613b42d184630d960d241a98d0d03aa076c041840f02721454225848b05be0e146858717060a029c05c80bb01a60394002836f192639440c98c7686df135430a80df0bae3ea433b85af06de32743328edc86df0d6c60b836f178a325a30acc5f1bca37a40c9835b0c4913560a184b70352135430a400598da2f1400280df1ba500162e78fa920c616bc02d8005005a3a6473d84b703511b2e1c283010751168e2b282670a0a05a422d90fe85971594134826719de)) (q (ReplayFast.packedGroup 6 0x15ac2af82690ec2157c862826904ce001400089bb036a0474070825711b624847ec8fc284af0ed44b389170357041c0648cec823b09a41338005006a26ec2af8e210239069638b816908c9050e180845c823b157c2b5842f0ad20eac7cd830108ba0f8c29f8d470dce17cc343896b1036041c37585c309ca2572086c0c1132101860838060806b09a400289bb07c60e044b4826907f600d2070c81d076a203201ac81b123e041c01a408187ce041c1c08061a1962d1a01ac3cb01922a7c3424015820e0f9c1e140078aca155c61283a913f2145c1c3823f0302008a001c2b31f720ea2000c26704d2157c0da8035218a000400188db19c22412001c56904d2099c00280350006157c2b5842f0592431400083fb022e038400380811c4a00542d684e312f21374712826d000a15942ab81d503b6080c11a8bc8802b001413489b3190233cc194801500c209340ea8ee906763bd2040c921137a3f64365406199e6223c62286d50cf20054030839b1021018608380611235005671b83311c65000601a808101c215ac2af8003086e03e421782c904ce001408b80ad218a441c1fd80e50ad204341d18015000206840e881cd03aa07e411f811d09c6086428a8271140606ac0a181a5115d06ae36a86350d8a095a0d2c3fb0832050c29686e709e6042434386c50795000601a80e5000615ac164855f085e0fec21b90c5010209a41338005015a038407c810d074600548838569000208140ed81d703e608fc28a828f1f72192c3288f9d0dae050c2a78a0109d2280a0a1cb911a8e2dac29740018ad6157c21b80f9022e0b2488380e50002080408e826f034a06ac1268d971bd6327c77a81431d5106ae6e78c6b1c3231a420241a59c46093476f411d9c563d146d78df91e1632ec0a18ec48003157c2b5842f074610dc07c90c5059203942b28557040609b4119828d019a192432586290c6a1b5c08e8001034a13a429684f50d8a094a000c6b11c4637bc7918ca91d5e0d6c09380a305f600020d2c48b12c2086c1158c37118904765e1811d19aa3b4c71d8e071b8a3d8c7908143814600a40c68872823b15942ab8fa71f72100c5c88a01151900560028267022e15942ab823503fa07dc0c085bd08fe07c405c802305ba0b7c08e81690622122c0a18daf17860054535414384e21b1471b8e231c3a384c63580a5016d043601a80810abe43141338005022e15942ab8c25075227e428b8387021a08fc0fb8181030a008c536811d891a12ac4e7410d806a0ea41c385650aae30944fc808101c215ac2af8003086e03e4862842f059203942b4826d03f207f410082b309120a34324864b0d3e18a436b810d00462acc0ac889302ce239c7ce848d1a8e42344a98acf12b104362b4810d06160154610848d19aa3a8476983471ec504360ac816911ce0c2c03d848d211a24b2070c0350abe15ac0018437015a03fc01d80db875244440fe8d8a807700ec00d82d700d100ee06d817900c600ec16e8185047a07cc3794081806a157c2b58003086e02b404040db9ee61e12056c0f5015a07cc0fc81fd0476088c65b8d5103c502b607a85650aae443c11e89f903ee32dc6a881f103c5020601a855f000a099c2b58003086e045c04080ab84ce339a040c0e51aba35546df8a891f5203940408c5901f236a2040c5af22e236d2017c9150192202a00ac27121f238ac7a28df91976191c03880ab01b6028c7b8857b06b62bda003c9bf12461abc365400384ce001408b80031c4e00541338005022e000c70681f3000600d41338005022e00540e68e2b03b60a1468780e504d2182c07a80f91c7235746e783ab086a31ac64d804b1f72026c81c80071c6500561338005022e000c7138267000a00d408b8003002a31ac07c8e0c802b099c0028035022e000c6e78e2301ca09a405080151c5608dc70c818d1c1a3fa4305812f1c7100561338005006a045c0018dcf00960394134826d025a3834070860b207238e41d5913d047e3ee40fb8e331c3a0d7c2dd400786be416a001c081000600d42af856b002a039420c8005036a0eac7dc8007039a076c0eb80ad005e0c0c0ee8852815b04347a1402f820610d414d8325028600bc5448e051a06318c04d80ac805f173c2eb90630d221ba40178f468103000c01a801501ca106400283ab1f7207cc003cf1f1e2e02046f74003806a157c2b580150866040c0728419000a000c1d5811d1f723d7c70181f902562a2477785d50bae069434881fd04023b3c00381ab1ec2360426f840a823b03940fc829b05ca3814095835f005e1a3418b811c85cb03940fc829b024e2a242eb8fa90d2200bc172831719a603e479e42e586c208047b3429b9dee37ac040c12b0535000e01a856b0abe005421980e5083200140da80030e2607540ef80810252043419282e51dee0a6c6f543259d3e377c14dc3c506be0a6c54442e581ca050c374860f20f640e43328a89023b318c07c8df4821b3bbc74e8e03028634d454440819e8e3d0c09583c506be10243459039151237e2001c035002a039420c800500063d1c0958df907562a247dc85d71e861a44017c3c506be1022001c0350abe15ac00a8433005e444c04e8129040a00d42af856b002a10cc0728419000a03d407c83ab000602040568fb921f6380c66683731d9d02067028cd3191e3b42001c09d0252) (ReplayFast.packedGroup 6 0x111483f8083022e001c01141cd904a015441484411cd2209a0d2c82b030312743e6416587fe336a0aac52f0dba1a5c2af8bc302872cfc20f4081893a1f1a023c3b100020ed48ba403584923952001c6410b0500062af86e1008e00042af90c5000600d400282690102050c1fd90f90c92191c31486351ee230644848869020e05920a1c003006a020413880010abe431402380050ad610bc1d383ab1f360e1c0aa814302ca041c226896082cb03244a141558abe4314434855f0ad610bc1d583a7070e3e6c13881438a3e050c16e89070292137424581850909052614690711f65050e2af90c50ad20b640a1848d0dd9020643589630192011e0028003008e0fec209808110d628ec1f3810702922d1c4b141498c4e3f1c58d4119876a20b2086c1a508b902b626589348103000c01a8001008e157c86283fb000a09c4841828d0c92191c2f68f711fae0202023c0050002157c8628003006a15ac2b4842f07563e6c88e804704e2420c14686490c9617b436b80811f6642240a18ada8103250c69987f6808f21ac4b1821b045a18bc2f980ac8003000c000800504d215ac2af8047021a04643b083fb082602043b183b910d902060a487a701021e1a0a4c3b9147a06ac4b2411988ee104c644410d806a000c023810d016a11dc1fd8800821b000c01a8269000a0004023856b0abe04341fd8760821b09c4841810d07721d3c00a877c821b250c3fb8271020e34cc2f58f710c6624da056cd331475011e002855f0ad609a43b0841307f6000c02387bb0d8a21ac4b1810d1475011e0028001000600d402380ad01c6420c1db892a815b1e0c3d2875f0436041c88c8fcd2205011e2af8ac9008e1e0c3d2876d0ebe1ec40838894808f1e043fa90f90c9217b40618d331281000e133880704ce157c00190c50232000c89c855f218a000413382690ad6011c05684e701a61e448768c4c815b182c3b040478abe000c86282690ad625d201dc9a1099625ea001c1b51f4200ec13380ad082615ac2af8003086e00142b28557029203ec02381550a2a30942208bcc82ab15ac13380050abe10dc023856900aa3e5422e804799ce011a0a4c003015a104c1fd80bb000215ac2af800504ce15942ab8569008e05240aa818105ba11044fc816483030ea4612838902cb354402a4155803e006c06b41498ffe10dc88383750536052448888970a9e39cc318848b092608c44cd8159185105264d084cb12f62ca41da8972808f011c4ca81490fc62204485895d07ce12642648e728293392c44b4047913624544d289970992332a01dc269049200ea003c5151c79000e13480ad0c16099c01a8413000a441c1fd8117007604d407a80f90ffe0554546854f0d7e1a6413686510dae1bdc1478003000e144c28a8c25056202e4678814905ba0a6c4ce83110ae238043614007840a09b401d80ad04ce104c00291070aca155c023801b215a001c10c823505ae0b6c0e6820303a212bc5f487c11d622202023c5650aae27e413380050ffe02b420991070d321bdc01d83fb04d2052414d8165008e08fc0c28181133a123473986c2808f081411a8f73040607440ea804682cb13741428c1b0432244c7588808829305240ef8f73050905560aa826d04d204d4056803b01f203d4305826708260fec00281170006075c0b285130872145461282b1017208fc1638cf103be05d416e829b17220c4428f848b0a561be436d88bd0d5a132c23a899883af001405682690006182c2098569050a145c1d481cd1ee605246a384ed02d211e461441cd85b613b20b2c5650aae27e400280ad04d204d4001815504da00ec07c860b08260fec2b5856902ca42b411a8349039a080c6a381d100a907360eb80551a8d0596133811703be0a6c15681cd03b6075c0f8816512f50ab613385691a8e2e4428f8181047e080c10c81d108be122c29586d50c52339c116891083030604536802283bf15ac2b4834f029207540ed80230302080a0aac269015a182c133803508260fec01d80050ad615a414686471ee205541d48389070e0cac1648237055a0d3c0a481df004607e455942c984ce02b420983fb000a001c0a482ad85363f5c5c8428584022ee20aac267006a02b4209828d0c8e3dc41348135007603e407a8005022e0e8c1428515056202e4134860b07f6001413385650aae0cac0aa814905363f5c3158989134625f42798f828537262c4d28b0712fd055628a8023088e1c5c0a98155112208fc0f984ab17d10a1605683a304d2182c002856b0aca155c2b489f90a32088414d82ad050a008c16b8349095e11746a3402f805e08c2156c329055a3dcc041896c8537159405683a30aae146400282690c160b6c7b98003050b05245368d46829315ac2b48083069d02b61338005022e00ec01a82690ad615942ab855f0ad210bc219913d1f360eac3b08fb901f2196c1d390ad13f2039407a87ff220e02b411f826d03f208040a482dd090a0de425891230046059c559414986ea050c0a440ad83ee07fc0c282dd06ea050c1808d47091a2a342a78651051e339c6de8dc91aae366462d8d5f097a173201dc55f0ad609a401d80010ec215942ab85690ef6099c056811901a6109c6b440ad8ea20ee4404403b952e145c11183a904ae02b401d80fe84af03f4080803d01ad04760848c6081c30b746124035806a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f22055c00312c1003e1c08b650d72170c1cf83af07fa12e419a84510072003a040d127221640ac1368a51144e25348474011877a4082001c00104d2004400180ab018e02040828813028a1f0a082c081018e000c0558011020a0eec0918c0c828b2de47b64123893a09a444f41058102031c05580030022000400282691372041c082849d113904164dc8c4305be149408289b10436157c5a381230c4e13cc7e3863307962cfc12941239e262d1a082c6431391020606380030156086c2a08011000200142af8b470c4e3f1c3198081020a048c3218c6109e604241f381071f96094c30883cb079e09b41fd84b90b06292a091c55f000a004400180ab018e02040828001093a22da082cb470c52192431886df0c5e1a5c2f983bb08d640ac1468fdb04da0fec2c186c48103000c00880ab168e18c436f80c70002001441f8f3101020ed429740c78022000c0638005000220fc79840ef81fa095c0588a96818f000413480c701de26b413480010156000c00884d51386148410d826918c2124c44e40ef818e000400180ab002200145a386310dbe03bc082810713ba135451081cd11550416001801101562d1c31886df018e000441184d5109a07343e340ef800600440558b470c4e18cc7e3821b000200142af8253221609b4091810510aa160c41f80ee824700040028a24820b000c00880ab168e189c10d862f0be63f1c063854107ce3f2c0918077020a0ce42e14105800600440558b470c4e18cc10d825304da442c7e38001000a157c0a2810519e905162b58569063a0774245831320d63182063c0030156086c0088001000a09a42af80c71382212c50f83e7020e2d1c3138fc70c66094c885826d148604162c180ef87f62c6a063c0c70992000452440c7800602ac0088001000a20fc74b40ab84ce00044c6800504ce00044c0800300223cc202cc0f101de047c0928423014600ac2f3833f086100d6267897a80070044000800504ce09a42af901b0fea00d448689050006242a023c5830d2e0fec7ed40038762005434a8fdb157e19fc1fd89150ca2000a01ac001129600144a080110fea34cc2f7867b002b0ec45b240118002011c2928269002a1ebc008813d0a4a09a401a4011802a099c00281170002149402387af04d202ac0a4901b0ad6157c2b481051c2e041c0728e0d1b9e03e405480df18d63ea401485af07020164008891d122e0b5424e81451245004608384e90022249c4a7849d0289004608385410022016c24e8145018d0046051820b002101660148883110e0db402c80a30021052602380010a4a1ebc002901b015609a43f287e70fda1fac0b287f903020552082d01b123624ec4928885093a13a40aa8944818f2e8429786d50bda19e4341839b0b8627ac19a831312722ff403b8350802b00040028047203609a4055855f018e041400a83b10fda221c1c88399020e05240e6894909aa2b444a38ff712b9052636a86db0c6a1a0c35683cb07f60eac2c1857f058e0b6413684dd1292094c290849309fe11c2082c3b1127500561d8891d0fda221c4a78271002a0fec1d582d91292124c0a440c784d2000402380ab000a031c48e87ed127607442748a1c818f011c055800504d2075c063891b09d22512063c2690156011c06387e51246041c2e389ea818f001405580470002406c0da81650ff21c9c44680c7020e076c2978bc30daa1b7436f826f0bda1a0c34b86510242170c211828f013a04120edc0470932124c4aa84d512b5075e0eb8001000a011c80d8269123622140aa8ad10926135449e41d780020014023901b04d207443f28155008e1efc568849309aa1fc20e8c001000a011c80d80ab0abe15a4083814509162b4487e8287034b2ee42c04145870215045d0852f0daa18d434183cb0b860fec2c1826d04aa12e44ae404784d2001402380c910220e040e880ab043615a40a2815908ca122c02a8441103239a440b414584d2001402380c9000243ac0e8844b188602ac29288e70c621b7c297852d034a14840a2881683a3011c055800104d243ac06488150f8612640af89c6808f032402341cd8a42124c295414384e20522023c001008e2142065c6930c92050c14640bf9d263c0c0c38eba808f1f3405f80470abe09b42c080cb092613ac43040cb87620fa40aa40478f9a001442283b107d2011c055821b0a4a032c6098499092621840a2c569170e3302065c38101960ec41f480bf008e0b7c055821b036a057c0a281cd032a0f4c14586490c9e18d433c86830d2e09441cd83c9083a0cec54c84b90d1e19620e6c38107620fa42a0852f17421b5436e86350cf21a0c34b825107360f2420e833b09720d54007414587f605641d883e90ad20eac7cd82d902aa122c249845f10ad02fe00080bf028a0ec442a41458762147c0558271000a000441f804704361f1c2f0884b028a3ecc24984d5109905162a086d50da618d434c8f7104a215dc25b884e817f02ac00080bf09d2215205fc0ab000a02fc0b2886a817f13a442440478192011c0028844808f032406580bf008e001400080bb107e02ac10d85410a4a0e040d2852f18262e8436a81590c6a19e430c839b08a2073415c82bd028a074466081d5888201520a2c52f02b21b540da85211cd21b3c21c814500aa1c342cc859c83a30014133856b0ad2215c41a80550886) (ReplayFast.packedGroup 6 0x10d225cc8cb164a23b2250c9d90d7d0c361f483ef1145069e10f8212812b069c04a410d821a0c3224cc1e504de07a224bc3f11fc9120e1d58c25070a44442be848288ff237c2bb44778a4a12342928476875b103c1d6447783b611ae24585a105b2144c0c2848680c30f9c0304469844608ea22fc8e715da2c9a1f0c27d07c1115e1388cb8889b40ac2f785f30bb6193c0788199051d111e29d853d14ad10d629e899281a302bc068443187f210da151c5910545108e0f4815304dd10761f69006879f2edc1e743e184820f8219bc55f0b010cce19b841d06660cbc69c441d9e520cf469d43379a7a3ccc19b8f2a85cb0a1c172440d83b630aa202c10301550eee2028587077627bc4f4892b05660e2c20184a0880b10144fa440b87ee35c2202c40507772efc1dd4407882616244294405905627a4592892a880713244f943db8822450487283da87fb0fc41f7882087a7030460543bb8b620eea01bc03707b50f2e26d8fb0879310545cc40d989b603621a3c3ef05820d1c27884f316fa333a1e1c3e3070203145ab8ff4877b091c3ce43bb92e62784495839b835620aa159d0c50f39033e85d82c1062a033c81b82b2871b0ec45d0438b8a7627dc2d8853f13c10dce20a8ec686db13bc27c85a486c3061c540435f89b60c9a1adc4a922710d5e80c85a91a2d0d3e8768c5d01d231321a3c4cf15550cee267843b1f490ce66c583a8864b064c648427b84ca09ea18bcef3045a13ec2808ac2859311140a6845e85672e7c35b84be853707dc0f14285807a01a213ac875119108462ac8563085d083e0ed8bdc83c3164421941db83b6125c4f7849d1171076e4fa915b118906761cb8b4082ff00040f640a7807e01a418c810d062e029a086c0a7063203dc0a681fd0671029e0a681f103ee07f40ff80a70b02156c01f816b0abe07a42ae85850a8605bc73781db046a06740bf83030219076e0a681fd068d0676159851908861c5c17380b8821b0d2413a40df84ce0972054c32d064d029e054834f029a0b240ff803f00ca05bc07281fd03e20c94737815902ea01440b581b509b205fc16385e506060a148558339229604340a58439000e029c08180df0baa188c0ce8e6d03c2076c72841e19eae0e646e041db814a0844107833b092625844d38dfd14d5067609181db033a0cec30285210c8a11d2054c14d007e39bc054817f875230942878517066102a605482c9007e0534032816f02d613641a781f701ca07f40f8832502b2179418182852156452c0868007014e048c08180df2072076c7b1835b02fd076e5878493067502a601f814d00ca05bc0b584d903fe07dc07281fd03e20c947918f4b1eb2371c64d85d70cee02a42f2830305ae452c0868f691eca0a6c00381db05ce3d82054c14d03e207dc01f806502de05ac26c800103d2039419280a9184a3e540f040a983fe07f40fb8f651e463d2c6e38efb1eba0d5c052812d0152363a0cec19d161d0d3e0a6803f00ca07f412083478672077c06d429b9eca3c8c7a58dc71df63d9c05280a906b20a6a19fc20711fd0cd61538334866342b464242c9829a00fc80e82c8864b0c9418c814d03fa0cc407b833886630c940a681fd0672052c6a68325029a07f419c814b06610cee4e68a61133637f44ab4339a21e452a19ac04f06ca415a194cc2522950c96192832902963534198cddb0732375a194cdf11bea0e646a7432586320c5e0ef80f701b50b562a282d485cb162488d42d58a320e341c580228593053423442b989b6024a142c14d03fa07dc01f828502d50ac643284cb10710ab64e590dd13a90a6e0968d8e82ff012c7908ef91e9202940bf428b807e05ba142c26715c909be021816e84af293c5358b2512c506a60a381a884a70fc40648c6684a312a429b420b9cb62922088c111071a02e20efc30508fa1bba0edc0a50e31003e21d815f001d075e1f883ef10750746071875f01921e0a0c0c35b080d0596864800882ab3eac54441238d8629aa082cbed15fa44c2055d02b07da22b204ec3ef05823c54104408189a2133c471407f8822356a02cc2872235003e2478456800b088c05c40018006016443480010006001402c81050156099c007898f108e289c083855f01924464313862f1f8e18cc2f98080801f000c00280591472003c083800300b23e7a007c0ab019204140008003000a016442382670abe1bac2f785eb0bea17cc7e0867b1f8e18cc327828d04da01fc29f86b913d6153c1fd800f0b0633aa007c621001e184203fd119131101662af826904ce001400080ab020a15ac091815502ca06d441f8569035603241c080590a7e060431786310c5217cc33e854f0c9204943758b65073e0a3c03b809d075e00cc1a08f930a6601fc59b85b920722a240e8813d01ea03e462541d183a2353407b8c5c83a3034c3c58c4d09ce0d4a0c0c0c90462431409e80d30ed2057c3c68ac91bee1e2202cc53f0182128484f83b30cfe19e42ef85f50c621a4c02c840c82cb157c86280ab02460004134813d01a61d7c1d990f082ab00144228123000a00042af80ab04d243140a2c0c9027a034c0a24149875e35d20a2cd7507661e92091c0050002099c0558a25131a06ac4284105820a001413489ba820b09a4055826712d606ac40d40ab8abe099c0558001000a1fd4488894b128243143c180c78766)) (q (ReplayFast.packedGroup 6 0x324158459f830e167a077c241026603ba3d5c1ff047909e612082788f530a5411e41578442055a3d3c491047d03fe12080fe8f4703245cd8dd90a511e661da8e73125d1e5e0648c328cff0ec433f47938d322ebc29e8a168f1f0ed41c5478d87721eea3c5c1f721511e262c884d48f0f2db43d5433f867e2312373c6e711811c3637583b10e190b5638b82d486973ffc273834a8f0b41940d447819ede0e9a03cca1900f223fa3bec7cf114e01e443e477b8f921dac57d88b4867f0cfc4ea47698ed222e219dc2c106751da626788a48e1b1c34520476394ca132452c4751858228623a7ca41099e2822393c1651af51c661f183ef13f91c4e2788ee08dd71bac47f470d89a223ba15bc517056d1bce2788fe68ddf14ec85346ed8f42133c3d844d58a8a13522cec53b0b391416282802289a71e643dc4081810223cc2698a0e8dd7134452c46e986f60c22373c4c911710f6e1ed89f28dc33aec0758de0864b0c945fb8c83031a3a1a192ceaf064a39d2014ce711a4606ec75240278052009c00446cf9932331425e8cbe882329dc51a82e114e10ade28a82b687b739844fb403787ea1b3c2088037064e0f6c00f81128d9f0a0c03f46cb843e14147b946c98a42147c1134277820e09da18fc52b0daa1b5c34f831e8d8b36ec0f644fd89fa0e7a35cc2bd0715171655d90850b891ac626688ce8d5f14f477246a189ae30848b1469589ae2dd2347c73d0b961c3a346c1eb03de07b2341c18d17e119fe1f68ba08ccb14f45d046599eea1a6231ec1032055038622080e0868f0ec41a341c789de071a12dc4a51719096612c825a8983150455743a58a7a130218ec4d70639071e2a481c685f70bec1d246238a822dc21b6c00306da2e82310c003200d18468b0885a8c1f000c5d0460b8762288a302c55b0abe0792301c74315761cfa2fdcddd12b9179e2c88133165117961f883ef0fd117861f9885a8bbf0fa41f888508bab0ec44a545cf947e173659288588b8f0ec44a345bb9e3628fa112c267003e005c0d782248b5b3bac187459d8a7a0ec452542278762291a088c2270221138e1dc84e28afb0fc41f7883c8af30fc41f788328ae30fc42ea456b87e203247ea452787e60f9c4ff44e593e6133446e449387e20fbc41c449183ee16b223bc4e5179d0dde056895c84bf008c38b90ac8007000c12f90871111097e12f90890007000c32d83770b8e1244249859c86ef0ddc12fc25f08ed12761c4911486ef0ddc001849d0cb63a3a24ec4770916110422e8e770006159c20384770916110484a81590af9115e488896308ae247a235c4d917550a8e0478eeb07590a7e3db84cd0eed043629d853d14cd02e649a895d062a2502001c10d08ee000c24980b912ae298429d829f098e136447b815b05450a7e1bb849308ee122c6718a2f07020a7c508846b07f63e0c52e446b891610de7cd845c8547094c430429f86ea10f47dc830884bf122c16c892903fe2f3a05cc003093a043423b846b19c627841c085710ab6159c26b89f313b63e0c1fd88528007173444480030eda0ee406284ed161e034c6e3401396161182001c5df0b9a222421b829f08ee230422284430a1a144c1bb810d0a3a122c6128f9b152e338c7dc83fb048210f444f91350006178481e80130171000e3648b190006097a14fc5cd021a177c44484770a3a2d7415184c70aa615a426b84d9053e27e444f85cf022a149c13188c7161e241c44b42a38ad611da14fc5690ab6090409982a303e60a7a12fc8c1226a02ec05785e504be09b42dd8527118e20bc2bc44378b9a0ddc08685df08ee122c2fd855b0ace179c2308513184a2a5c2f080f90c0610da2f3c5cd1112177c2fd85690bce11dc05d86051f361c5c54b83fb015e090413185e5113d181623b848b08c117ee23b848b08c9004e08180131161179e086837719c6122c23b8063152e118423282410a263e6c2b4889f0bc20fec05d800b04c617964638ce5112d177e2e68377021a11dc28e848b0a2e144428a8221044643f426384d908c2452c7f78b190bc2177c3b645e186220e9c21380fa8b9b11ac2e690891d061f322efc8c70f9a14ec28f90328b9f173c74185d587de1f122e7cc810c7a22a443f91290fa117361da88a08b8f171c1d888b68b8f124c2dec3b1148916767418860821b04342488493148a218459289568923167424845bb918e2c3c65c45ad83e207922d2c52114c116762ce849307d229122cec3e9116d12867b5887a892322dc4448f370f990dde1bb88a1092627c21bbc49d092222fa086c47706ee1284220848b05b22f3c08684608943128423b848b0b3311048a444a189421664292879702b2422423b84410afb122c22e8e77098e187c2d289d8894316642be8477088242240ac84d7098e122c2ce8485040208fc10c821f221208ac3188fc10a9e12842d2c49d061916762cc857d08ee1104844815909ae15a4263852503ee16744f685fb0a7608d411b825d10622dc44b8459d88ee135c844851d02b2131c2ce8b5d13f6187a2ced08908ee135c2638219043e44244188b8a8b33122c84a84768afb15c423b437788ee0ddc826837a8ae311042b5c48b08b90dde2458377088239da296c4e101fd038622180e089d3132c18a8f7e89cb029c18744e387621ea225fc21f097d13561fa856c897f1a8411f44358a82) (ReplayFast.packedGroup 6 0x13644f8827b13ee146c00080e113d216341cd84d512e627842a386e313b60efc4f940e184f627dc4f88523048626bc122879d12560f6c483897301c217de10f827b13ee146c5ae89e1018a13961d986e4856706d41c583e909ca153a13dc92b0f8e25cc13d89af177e0aca13dc24304f50ace2c382b313d217dc060882a8bef161c3e38973114217dc118862f0c5217cc324877b0b8a18f441545f7843e0a0c0ad88dd04ce17da065c3e9018a0ecc06587c18c5219e43e047c9894644e23e3c60d0f3a20ac1cd89e907da161c1d980c713c224ac88c86290792032c4d7439b9b960e6c12189ae8f8b0f4c4fb439b92561f144fb8b83073627823e2c92b069a1e741e9c27107a620aa3e1c6790c52458418fc3f1063d1f0611685011fe91efe0608faf051d0cde8218283066d1d963b289ca8f5723a410388b08f3305a40b380228caf01cc19a42e1830e31ca162c2e10b72195c82a82a70b660b142338ac48f2f000c3bec18f118905f62ad817c8317062c3be4793891644e23b8c4a31c8d0f960018dfe877f0f941df46e38a3a1dba0f0c40f07ea0782339c3a302a50cbe197867306350d560698d68865f0d5419786e2869f1e4c3cb877081cf0d3c0734797840e1dda3c9c2070f291dee83e88dc822b0454131476f89ae3de23b4c1f31b611d9e00186d88ecb22e410388f28ddf128435f41a38dde068a0abc1b102ad1306260886c8a5b00048b28dbb0a5a1364346474f83ee07f412e471389b205a40418ba681b315141fb80d88dcb2afc7e88b648d53088c71a467f94be29ac51c8a19077e29920d1ca690346298c21f83a48bcb07f40ff8db08b9f12342558e888b8f040c2e2c2672091120e245848d0906076a260c9ab098228f22ddc0c90fbd0b6e26882da8b3b057c7714161840e233a0aec15d204621ea0aec15d02c222220b2c00902ca06f46c8457d8afa1d940af876e86770fbc19d42258502089216dc53b05b515f60b090c28ae3369413e87aa85b705842b842b785b60ada2bcce5312b9120e16c84830b410ae604182b88ae31afc5d28ee08a5312c461544f1804238ba12cc16d04b113a61f887f48353426c0d444a59bce2c94524449d89a2233a228c15f0f950a8e41f894112960ec41ff841e828314ec29f88b2806f050401b8119141d00de01b8003028204642bc82a308a2173c29e879709491146001895d0b8e1992151c1410232167424e40378006050408c85790b76114473982a3145215ac37286a90f2e13c40a0811910b200dc42f445180061fbc32d8450894b050408c8579000639cc425885f07622e8429f85b110811146739845312a909ae000826a880f0c4c2e2439f85820e7a0a0c1410006101c41884e9094a14f426484511fed1296252883689d31fa44ae89310a7a132433f44a5964a281a203c407094a196c2be44a5880e0504001811909d212942948bbf107912960a0840709d2000c08c84a50a53351c22944a5906e13242528ff689d3196c49c44078282000c274854d080e1792274cfb30daa19e43148e730992257418f8836894b1ff43f4854108a311241cc8ba0863f032411884511dd9050618f81410ae100de27984190b1200dc08483151f323e0a18fc4cf00060b0418f84f109de2d0a24eccdd1265070e0e1812488ef182c4a844538192112661984ef09f6318221ac01f0939055e224815686433fec19043cf87c6433a1dfc53d09d10db62528476861b0f9c1e740b7814202da12cc00306da046412c8269077e1da4294830d086a1d3c3c787130d82401c5d08c330d4613c41cc84528e9f2e641fd88870f7e2bec1f08766886b2e641fd83e10ef50efe08c83bf1a8e332c1b682590a5209a45cc83fb12961fd41f08afb0f050efe1b6825904d204648bd8a050f1e1d3c21a84ef174229041f083bf0f6110d621a90068e9f1d3c5cc83fb10b60f8457d86ec8f1f06bc57447138a82225a305c4cf126917361da87a284b3046412c85290102173466585e19bf621ea2e6cf7511120204467815d038d09661b681190a52096445c8119010228144a889950c46056c47942599b4a099457482591e8114a68bd836d80061734294836d0bc2332c46345e1899e286a2e6c5290232296a2ddc1191a8d16762dd85cd164a3c62294c36d0232351c2038a0f0bc2147c29d8d47200d101e66585711ce50db64b181190a4a2b6c4ae8fb30daa24d470d87f4838f071c38990068283364c2f24119828207540a0844108c6159c2ad81ad000640ec1b68119080e3a3a1b6c52906da20c42ce411982320a8c7474119a0761e3c2b584f50a3e15f408c8eb10f310db6294836d07be101a294c60b0a520a8c418478b843e0a0c0d246c9843e0a0c133823f0f162ac20a0c141000213642318515092208fc0fc81f303c91ae614184be86db0a8c1b6460b905e0db20a0c141000616c432d883120761ae43058831200e14847e283b10f2e213235cc5b106d916765d0836d0a8214f420a895d1de22014705436d86da2e8429f853d108624fa0a0c0030b3a40ec0a0459d800640ec2ce461384e2266a2cec2a3146e15ac28f85210afa218c3cb895a8ad720bc8034529975e2e8427784fb0a7a257c294856b10cd050641881410d9216748034141a07605043e045298a521b5430986b90f251f063098baf0a7a257c3d188668b4b14ac7d985a48f5f))) (q (q (ReplayFast.packedGroup 6 0x29c01f804b06063dcc1d3823f063203dc00281f905ce16d414381f3000213640f48087130a197c1fb841680fb13b409180b11af201f476a877d1e4502c609184ed1cd901f61cc8e5e809700741944007800e14cc2ad8c2508b9001e00385330ab610da020d0ab03a1001e29b82450082056416b91390bbe14cc2af855d0ab6163c22e8515000e011401f804302d20c4409d80e7053e012c1bd835107aa098c3c886230f05012e83f837a800f034c299858f008201f42ad83a308ba145428e815907f644e42ef855d1b9a42e40b980070222040c686813d0096197c1a88369060601dc07387910f06239c31786970be604842108758813307445f3407d8a661544020851d0ce605aa025c31906f60c42020d09d0a6500a61c0830c80173acc0058d8907323aea005cde1001602c411d400b9d663aec00582df05ea100a005ce41001638540748a891f5216bc01485fd191500a6074838c8017012c0598ebd025e390403e800b01a603cc645824b0782035c014841901d201040228d231ce201bc5d9809b0b5202645a7836715ea0c6c76040b39962002c75b83c101a6390475980290832109c0798eb9065e322a014c0d1016600a41a282e8805300a4645828501660c0c1838ebf06f614dc6128e77090500a66918029015e385414282df01d22ecc2d49027068500a605982851aa20b7c69180e9176616ac2db8e7106f60cb459b8031005207bc75540d19d6e02cc14282df01d237840688301060e3ad464581dd2262348c33082e91f520cb4544810502563852068ceb71d660a1416f8ebf01a2010401e80451a46322c7388c3f089e1952068cde11d6e0554074828505be02cc1818eb5226219847d48a891c2a0c8406841559bc23acc14282df01d2322c01681550b52409c54483c682ab322c074805f1766361c61f90791a4502ce0598eb282570f0400540b39c823ae40aa8ebd06b23aec20d80e91bc202cc0978e1500160f0409b840901e61a2c645907b22e102ce0aa8ebd1d763ae46f08359083603a40958a890166175c75a869108120f041e28fb91d6d055672085fd1bc23ae40748c8b22e216a4813865303d60aaa059c15501650a161428eb31d76322c208c2f501c1100e1428c8a878f37b470a438d976632dc691434395123782190c0f31c810aae5448e1483bb0aac1ae8c03176503a60ee8e4101d217f46c4431b83f63a92074cebb01d2378216ac05701c10aa68b684d28407176407841eb80160f041ea831b1d6d07763708c8a83a72bc4577856c8353000c62a417382ce05a416a412984e607d45f44095918e1db445b84e51161023670889608067143426c803308b9022e04a80dc806715542a2832d09b206d404581f7011a072c0e981f903f607741a983131f720da47ca8a8320a628d48a98a3111f229fc1b28033078e33ea046c5110a1a143c1e9408b8a1a448c2ab84d9011602340f5408b8aae15542a2850d09b2022c0f481dd06a607d47dc8f9514fe29c40f89153145a07cc4f1848911aa11bc1268976811715142a1832d036a022c094904f1f2a3e2c06e8a3522a628b453a8a7b040207f4154834302e6278c33784bd035104a609484fd172a2cb2094c5450aaa13641a48fb90626022c83c820303fa029c51a9153145a28c446a8411150640b412681290719080e2a2855509b20d247dc831320f2144419682030642233411d432189ba143424490531ff618042a3915314622a0c4f1841d17fe11bc82f420389ba41e4101408b8a22136420183210116029c11f44fd83fe029c53f438d9352195a190c20103fa05cc2a2855506923ee4245850d0a72150c2448321166212dc0458dbb09522ca441f8123071a396a20ec411030229da201cf9501150ff63798b42845f08bc793862f08b20f6e33e84fc874b14f41d284ff1f950f4e28e84630aa614620b2c1650e4d0ef638b8e76871716ec468427b84f6222a159cbe9118909ee13d915f204a234213dc8bb22be23d212fc63f0cd50386070882a8487147412f40e192560acc07089f5048600dc0ac83fd071609ec1cdc54f1fd6401a13dc24313b6132c4f9424381c227d412189ef01922c944f482b30cb627dc7d986d50c5209ec11842b381c2000c4fa427b82b21a82121c40301c227d422583bb13ee000c1c5824313d2147c80383e719c62782121c38b01c2112c1dd89f513ee000c28f84030839038607089ef071624ac450815f0806094c41540e1856609b4121879d01c209ec4fb8239048e087c4d7827112e50ace13d89f704861e7407082b3218a091c82e89af114227c41cd85230c561bdc37d86290ca22da446e892b03fa14b47dd80bb168e25ca159c0e1056626bc1de85ff12e50ef613d89f7077a191c87c43bd81c209ec4fb8645047a14dc82e8175091627c435a89f287370fec13d89f70aba16344f483ff172e2782159c3bd048724ac13d89f7048625cc15989e90a6a26bc1cd826d051a191c7b885f7088227c41ed8b1e8737090c4b980e10bfd0ace0708dca848703846e5821b071627a412189af018a0ecc1f48fd5162e2d1c7e589e10c5e18c42f982b31056237406c81250682276a121c27b0f89038613d89f71256090c12289af0f3a03841e9897281c3038422082450f3a24ac1cd85f713d10e6e3e480e1848626bc122879d114224ac07088dd040e056c3df882a81c3) (ReplayFast.packedGroup 6 0x250432d894b008e000406383e10f0502e6047807f12820f8c29f8ba10cb61752047c07f12820f8c29f8963011e257435883e4811f023c4b180031f661b4c7b8807f1282459c4a58001024202e2047c96312ba023c26c851f015a244403f894107c615e45c3892b076a035c25a82a48173258c03f876704da037408880b901ad0446056808f0a3a04443b7859108ad048618980d792c6147c056891100fe25043fa81070b861a1436b80cd800614aa056c95d015a099406685d51296000c03f89410a5e1b5436e86790d2e005415181d107c2258a056c0cd0baa000c03f894107c614fc29786d50d32011e2ea80030a5e1b7434b891f129601fc05687f50546258c06b8046819b000c2a3807f12820f8c1c0808f0a3a087c09082670cb6258c7d98a9b07f60eac7cd80cd13f21e6402a4121800601fc4a083e30d620482094c51d08d501fe094895d0a7a01fc1bb8003126a0fbc2ea8ba0825301fc1bb8003126a0fbc090ce730cb6258a088c08f076a175421e80e080ff01fc67185d480ff01fc274895d0a7a000c5d086b1043e0a04082c1af01bd01fe001895d07ee023c28e87f509d20414358807f129604444b180d70796011c48f411180fe252c4ae8911000614bc36a87f509d2041435886df0ca217b41fb808f0a3e43e448f87130d9604441368fe307f61c54849810303a2047a088c00312ba151404786c7070a2cea03fc95d1222000c29784e9020a1ac436f865107ee023c26b85450a3a2eac48f807f0286258a03fc64100fd04164ae853d0c1d023e4a88ad10252038408889571e022544082894b15a204a4070811112ae10ec29086d50db61a7c3568209126a196c4b1853b011e0ee43c185e719c6247c4a083e31ff2233c0008121058e15e4238408f92a204144a58ad10252038408889570cb6258c047894107c614ec59583e4811f023c18985d312b904a61da852f0daa1a7c58a895c82230b64082894b02220eb44a041118a4a04144a58ad105b204440268001123e04861d583a907f6104c28b89631f6631541e7811584e22442088c3ad128203bc8bd89630a3e1e0c0e88fdc820b0fa41d8800312ba2cac33240f3820609b443c40e986d21a5206bc56f0ab615742c585891296177c2ea85b1123e1fd439187251282000c2978bc30daa1b7436f85ed0d2e19448808fdb051e0da41ac80a508020d4c2e480770b4e09dc09040d182c22222023cbc30a5e09b402386dc81630284579802b1525025e1fc8eac811312dc03ec2710ecd01e63ba877f02b61daa026c16d042e01343b288f3117225440ad8b5311e6056c81a825310b5013603c804d02ba01f44678bf301121b5460e80c90fb902267d9852f1202196c386407d809a01e403e815d02da085c2688089123e05840e385cf012e3ecc4b182e50bbd025e7db86de8113013403c8dfa80fb178444440798006013647f8217067e05b413d804d16a61bac156807907e221a203cd0b11189013610b816d067e09ec2e7804d14b223fc19f896113aa231417284f714d6181c324845f03362da44d3817504da2f7a026c04d14b2085c0b6833f04f62d4c375845512c101968288a4880c7054411d404b83e608f2002d1630232001c46281ad0096458c08c8005000e018c500806480c7018c03e84ed04e607c403c407d882a022410b812903fe3a6a031c4dd024610542c2806303fa2fa2032c04b22c60464003807d09ba048c032800722c6046403e812309ba012c0028be9213a160411b827d067e328c78281971cfd01f6002807d01132fa40ff807880fb458c08c80070096085c0fa8da50cfd01e603c807d19b2064c751407d8332065464340799e4a32b40cb8e8a80cb369410b4063842e07c42168291187d012e0039163023200140008e4709b21454248804b00c607940f9823e80c7073c159404b89b2000434640058096001c0318249000a458c08c800717aa018c10b8465011206b42ad84610a2a012c07c80f700ca08dc143807c80cb0cfc10b823f034a07fc0918d3700f221a2031c04b04820014232856722c62f540448007023206b42b4855b08c2111422185150a26012c03281e7002e025c149829900c602d40584063802e06cc6d680628163145412e8165022623443ef88d7056a06ac475409783ae02d404b914f03e607d4193858107ba19fa04bc2a104fa13b40918d7880c70454047813680970014232804b00c600148b18119000e13640448461052e110c89d8327060602c2025c00522c6046400380d108ca06b45ea855b03fe07c40fe80970b02012a068cfff000a458c08c8007001601945ea803d016a00246bf818b1b55001600280a7007e1c5c068914902d605442f140d1800a029c12d803f000e147438b83bd229211742a9855b01ae03a41bd8fef064e00fc0b58151060640ec0538159011e0ea41d5823f06fe0fec136828101a2297c38c81a912b6188c4cf40d1a076034429085230981034681d80d1024628040d140d1946e0342074c51d000e00fc053825b000a0ef438b914908ba154c2ad80d706120b5c2ad85670aa600fc0118673085e177c0ac8153070a28dc074867f2076148431040e98bbe40ec52f80030d321b547d985df12b6089c30f40d78cb615fc0b586730dd1034600180b38926401a002c0a7000a11a2058c3331431012e091833f1e0d00160a58389003e)) (q (ReplayFast.packedGroup 6 0x1d1c038807309b245140ac8e28802f005c3a18267003e1cd43a380e903c201d4039870f0e7a0fcc1fa8dd1154a1cfa074c58d0e79007e29d81c70e6a1c3c26588ad0b95005e1c280e904ce007400b801f0502303a0b0c24501a503a610483fb0e8e0fdc0f0826709b63ab42ef807500e61cf43a1868f02c217d46e8869b0e7e03a421042098e8e0fdc0f0826709b63ab478683d7064605863a3807500e61c3c39e87430d1e0fb42f88dd10d661cfc262879902c108061db80e083d7431437f41e98c321ca20b0c1610e8107867fd860083bb170c340866a83af18dc30c41cf8a6a1d1a0e3c3ed07d61c220d6c5250099069629280031bf605420bac2410ae104de3c18b470f21049e093894a822f108c0f240ff8002162c5a4841504c103ee11881508177057447940558d622572002c05504fa36940ff8005048208f2002c05504fa02ec0e78005216e177c1e4827d0b1609fc574879f091636940ff81f5026e0a842b484631d4e03ec08c916d069614bc19286d70ddd03ee2ef9067016a05442a78fcb0c62086c118889902b6235a02ac0bb050e03ec07f855b0abe118c25f80551f3503fe05d828701f6160c3c5805481f730941d484630a2e156c0d2405587f602ec0d6828700aa16c43cf8005216e0b1c7dc83010746177c07d846307a6131c26b82190a9e04643188151045602540ad88fe81f716c43cf8005091642dc21c8515034a08fc2ae81751f7e046481d8a5f067e1b0434c86ad0c9211d4279828f13a50156000805509b214543d340dd81ba252a05dc28701f6116c220851502b242dc11f85b10bbe07dc0ff80a70b020cdc188855d06f60c7403b80430e2e045c35480bb02a208c431786310be61b7c07f812510d103fe001852b0a4228bc43081ab133503ee0e3803f008a03ec6d28b99079203fc1fd90b702b214740ff8ca71db608640eb815105521ee41e18a3883af08642ef800322da14bc36a86dd0c521a5c115841f129503ee0b48159216e077400180fb049208e48b681d681f7011401f80fa83bb085c022803f067e077407dc13901f507761248f031dfe0e646cd41d78a5e1b54314821903b9071e0eb81c683bb08ac02341d785ae0e1c1d441cf9732162c2a1851d04d2085426c83e11f1a0a820e3c5430a3a27e47b98023029a08fa0a0c2d9028107065708ae30ad906fe0a6826e810f057c0ad88e0810b021404380010fa906ce17c80e0835f0fbc0af84cf058208ba0d4cfff063207b20d1c15f1f79049e5a3898c823707d43b440dd91ce263204bc783164a1d7a045c7770a360fe42c68aad09b6372c000809709aa112c04a806d02be277c2788d9d06560374045811b03b2260c4728a310402049c2cd419b87e203240a4c15f046205ec1ed862e823f03643c140fd8946166206cc15f012902be34f815f10b9027604e8888812b02bc44480950176041c45b80d901a502be07e87cd012a02ec08388b7015e40ac081811f09420a0443c40af823e03f42508267098e222444f8095017617bc2f98fc10c9e08c4147828d02b2081413681ed10f202bc65b411f912e222408388b70f9a227c04a80bb01fa2d1c31785f32056040c7e188b12106231c460840b226903f608388b711121f341f68095017603f474b889681fb227c08388b70f9a025405d888907da40bc8158103024a230429e90bd038209b443c887a81b344ac12388c4812b222404a809d918a041c45b8b250f99025607e8247029203f42c7819b118e041c2ef8889116e1db406283b3000e14cc7ef88b9091622fc21d809d05b6229443d80d9012903f60838889113e1f34064811f0eda04e407e419b9112041c45b85870a6a227c065860d0ed905264448149020e22dc07083af0f9a03241228da88293041c07081490a6a04f20a4c76d111203140838149116d02c60c980b08317030c27240fd848a03f20b2c3ef073d0586220877082a3011c4b0414186da06b2083cce31112050446385890f9a22c40308bbf112d01860648381020e018459f8cd082831f344588141113e054444b810704e222243e68155819233420a8c7cd11620f9c0a888c5000604ec73986d5098e18a433c888902aa0fec7cd831f019222e467b823082ab22c43e683e7043e0544462813b000639cc1e78001094105461a6876d11121f340a0889f0182047a0a0c88902aa14943e6815107e21db409981e111621f340b281410192062c0b088c68317436c54785a3112d05ce15e80e082cb1b9c0b98165025212820b9c3f9226d059646084a1006644d20b0c6990daa04ec0aac5351189050629d917b118d047e0aa87cd023e225c84181ab118e2e0c458411f8f9a05540b98649051a09b41f88161046218bc6718a8f0be6050408f8125043e05920b9c7cd07e205443148679045a13ec28087c3073a44e445c83b7095203820b0c7cd07e205540a8828f051a09b46718a8f0282087c0b0902f074204940b2c103038217a443d41618a8e131c0df887b04ce025c89b41558f9a0a2407288b7027a034c1654153818240aa0a8c7cd1112125c46240338aa200ca0a1c02b06ae0b8209dc0031f6504be2ef85cc82570d3c3b6412194d609c44ea41119c861f9206bd1210231001e2548006818f0fe455640b981920c5a03cc57d00f1023e1f887a280ff0e5c5af40478006257405c87f50d62023c056891100fe) (ReplayFast.packedGroup 6 0x29ca139c75701c209f4553827704e509f628e851b03b507065e881f30a3a146c5d48a8b005a09f45ee84b109560c0416f846717a62f640e0800b1a2e09962d490110b2907060f98ba90142158c2b285590ac207fc1328be103820d9407682ae84fb07cc5d48199012909de17e82f5180d09ce60082f7185509be016802b16b109960228e6e84c72fbc11b8bd884bf121c246425d8a36286211cc299052a08e20f9c50b03e6207a12ac51d09c606943b9424d94aa137c52d424784f62b5a113c15f0f7d05a6874894a81730fc405c412f8cb6177c001801f0daa18a433c812f02d2089c4ae80c9063e1122113c65b025e007c36a85df0d5d05a632d812f0bbe089c29e816908a22572113c65b025e112c00f82550da904be001865b025e089c023808f000a3a3a113c047044e08fe141821f047e07dc0ff8336844f196c0028525003e1b5431485df049a1a64263880711ce0564761412f803e1b4c36a812f0cb6177c113885910ae14f421f85210d32402c2d887ef10820e0489286c91005089e023865b0006177c59280c9147e378c224412f8a4a054432d8247000a038432d8247000604bc0018865003e1b5431484410bbe14f434c84c7099a089c0ab880719ee239a123c2470776097400f86d50006196c12383bb076a177c5c7854904a9097632d8525076a177c660425b8d3205a62a4853d02d2257212ac5df0a4a1a6426484a502a109362a084fb0a7a243c402822c848f13ac16c8c25030a122211ec21f020908be29281511fca32f2115c37711ce00ea038c525023201c4723406587620192113c7dd04330ed404742158bbe319a104c44309b21e6423242038c5215044738658805f239c01741dd8f0a36020b4c00303b9055e0ab8441043e151c28e81690661055e0b3815682eb023c158412987f200cc09440cd803e1b5400186991ce614fc51d401f84060334001852f02ea007c7474175800614bc10185df008e0ec452080030a5e0ec4292809d0b3a2922066c1750cb6033429080030b7a14ba101c65b02eb033429080031f662984001852f02ea07ae1da80e082d305a4891811883d30b648b44175808e05d400f80031f66149404e8cdf199505d600f80031f66296a00fd12d000614bc06685211f6614940f581e903d6000c7d9801f19c60f8c51d401f83d6033429080031f66298400f8175000614bc2928209098e0ed40708b870099007e0f58175000614bc7d985250406007c0a0804c8413033427786bf1f8207ac00180cd09ea3ecc292890120b20272101c003211907ae32d8175000614bc2928e8f000a01320f4c9ed044e05041d881e082eb07ac0f480030a5e03342908fb30a4a05d44f6822705b216841d58385082d07ae0f4800322da14ba0f4c0ef00063ecc8bd878d0a5d078652181a511e107761cd84ef09f641da00bc0170669060600b818083af005c86b41cf802e165a0d7ce1f1db2093477e41658582057c26781af09fe140422c867102c907262a1851b156d071e4a081c90f4a04744588057038e0edc0e6c0c50276080a0e4c60d1475071e51d81c58cb6177a0ddc7ab1375047651d811d02e305c451c41b98462153431686a300dd05c632d8535144a26ec2c389411f26032c12287a4823b05c44a089870436000c4228b25019204720b8c6c902e2000c0dc417182e203848268a2f0a42000c29586d520d243045dd8698837325044748dfb145505c60708171177e000c5158a25068e27fa0b8cbbf000904260648b250462042483a413b818a1f02074c49b0b3901d603a81bb037a2e2203acb4d03722d42039c171161501c689084aa80df123c784401f876a24ba00bc06f002e149439f8725003e057c04e401f802e01bc39f8003003e1d0a037c07100de005c09d865b0e9101c604a806f002e1cf47b681cd01c205043a0406f8daa17b40e3401f985e1adc55d4017839e1ccc00f80170e35007e00f872502b6025200fc725003e00a61038094803f1c3c3a3806f00e6071430b861b1f8217cc11885cb018203a48628702802f005c038807500de007c39080290e09007e0e48747003e161c00b81cf03ae07840ee87370e62032c38041e18e8e183400f41dd80e201d403781dc83af072400b807100ea1c2c2e186890bea1a3a0e4c07100ea071c2f58fc70c66170c00f80170e4218645df872c838f1c3c038806f0391007e00b807100ea01bc00f873b00521c4200fc01f038e1cf20e4c66b0e49071e00b8739038e1aec343807100ea170a0e3c6030e861d1c03a8073098a1f243a0401f8e1e005c038807500de007c014873a803f01c403a85cb0bd63f1c1e68739002f005c00f8729003e1d1c0e78b830e0a1c7c4a585cb0be6193c3208372803f005c3a4801f0e8e2e0c0e3898d05060dca0e3c7470b0e007c0e781c70e56032c0f541c783ae0fb40e487470b0e146c13381c683af007c00b87470a361c443838b830b0e099c2ef81c9038f1bd482483d11de1007e00b8747003e1c442c3870503ae031437e90c50e8d007e0e3807100de07845c1801f1295078600b807100de078431d85f30cd61ca20f0c01703d1071e00b874700e201cc2e585eb0c66186412a826d06e61ca200fc25f0c31005e3a18017039e007c0e3807100e61c74551871e838f007c00b86190e5d007e00b807500e618e43598abb098a1d04392872f0e7e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d02029c053005614245f1805d01a615840f9856500be07b4018851d0a36091a02fc05d1ffe00aa02ec031001600ac0f985630a3a15942ac851b0ac203dc56b8add03a6065445d844f15cd014e01581f30aca158402e86c500a50176270802a80a700ac6dd802b0016014c07b803100ba017c03f80310a3a146c13d405f83e62b5c56e81bd00110176070851d0a3623d41c582bf15cd014e018800b005607cc28e85650a361584169806703da02d402982468063002c015805d01f207cc2b1851d0aca146c2b0803100be000c0d48fff049209641a983071855017e005802b0d7a0172018c031001600ac02e80f900e6017c0364073801600ac02e814b01f207cc2b2856104aa07ec0f2405f805614244388210806313741fd803100061be2018c1f30aca1584005802b00ba052c0fd81e501f2017c0399001006101ce09783b90ef1017e02f802b00ba17f4575405f801600ac02e814b03f60fec07c805f09ba0e5c4bc405f83e615942b081e5025e0e5c5e08b5f173a06dc3bc80c511a501760ce800b00560174070805f01ee0ed4575405f80da00aa02ec0030016014c01585630aca15642b0850917c6074a029c1e7005501263a5916f17b9002e0248bd70016038402982f117a1014e259800b8056002c5ee830522d1002e0f98ba90a3607fc3cb800a809300ac28e85070a3600e4183830317ba07fc12f40398a3a146c258851b0a3a083a016c2ef01c100ae28d809d007200b4015804900a609fc28e851b033206345bd8b850962017407286d115b203b45bf405d88ce2dbc8b885a9202216cc16c8b7280a7014c0f9851d005a00e4015851b177a2e245b38073178e12c45d8846703e60b645da85b31642198a029c02b03e6147402f816d029e425c0da842b008a014c5de8a8715822ec456e833d05e62cdc0768bc080a7017402f814f08560114012851d02da06d484b8039005a00ac28d8075033206345bd8ab916de2b645c28053067a0bcc2df82c5166e19dc5b980ed182e11e461640758056017c84b805d029e10ac012851d02da06d401c802d0a362a745408a6f152201cc029833d154e16fc16284b10cee2a5416f8c1708f22aa202fc51b005a0274024c04900be29f40c68b4a80bf064c1b0404983e62a1c5a8818916cd00e601681f30a3a146c255848d154e2f1c5c2818d013900b60f9851d0aca146c2b0802d095612340fb8aa7178e00e40248b6103ca064c43d404983e614742b28561029a0a1a01cc51d036a05b40f98bc716c206dc5d1402da2d200e4016802b0a3a11f42408aa7184e30d4024809503262f745b082fb037e08dc6038acd17ea2c3419e812d030100e60168467005607cc5e38bbd150e11f423d80a3176a2f2c1758ba9046e2eb457f812d002e2ec2016c02b03e6158c28e856100722ef402f81bf17620d4c0168ac080bf07cc01c8a870a362d440cb809c807300e40cc805c807300ac54e85630a3a158404a819514fa06fc1a98a6f152200b619e800304b900ae01c802b09160c3c16c802c80bb146c04e403984fa00aa018c1f300ea2b0455a81b7157900b67c2802b826200b428e851b005630ac5af830104ee12aa015c18502620b7c015802d03e6050c0188039016207e405b85a900ba2d4468b8b4a80bb0b7c0f9805d16ce062402f40b783e6404480c8191016e042a0c8c1f316a22d2c5a6818d20c1042e5b38189021502de0c9810b016e16545b740b183fa00aa02ec193225d00c60a1818502620b7c015802d03e60c045e38b610072064c050805d0b5216ac80c85b702162e140fc8ba3016207fc0188c35097a307a018c1f306022f1c2d68c49065a00c4566414382620b7c0168191030a0c045b081f3178e00ac0fe814317090646098830f08ce46020c2c51b0a3a2a9c25581e90263147428d84b103222a9a05bc10b16e500ae0988467005a09bc13982df005629f45ad8b5f00722d6413281f316a2028402d80eb15f100ae09881f300562a1c05b8187030a2a0205bc02b04e62a44098826f152a0b7c23381851502127c085402b84e60b7c137813108ce07cc01581c1176a064c050805d0b5240640858b73016e07dc5c941c1805604c4137827304ee0b7c23381f3061e07045d88193014201742d490112032042c5b7847b041a30220e0c1f3050a2ea459981c101ea034a02fc2df03e6017c07280ed01a62b72142c2a700560b7c2338193014201742d4901105a109de16f846703e630ac5508bc1182200ac0c980a11802017415385a9202240641678365185a11ec0858b7e84e709bc28e851b0a5203841398a9505c62a42139c0e105ea0bb45fc426f826209bc28e851b22fd09be5538c2b05b209dc07041d7872e074a0c8c0e104ee30aa098c191005a15642c19181154e30ac13b84ed026107061cb8adc826307cc5538bc716c22fd46188c350142064c015813106ce075a0c8d181180e064421381f30ac615942ac856118560e640e980d3027203d414e4191a3022d1201cc26f152200e453e407383e606440c78a86805b00b428e851b091a00b413982d909160c3a016c27305be07040f985630a3a15942ac8561050a0c048b98aa7178e00b414481d308da2e141488073036a1a0a148c0f516890a261398285060231f2142c273050a0c3a143c49902d90a1628d851d095607a4139427f954214746ce83971aa2) (ReplayFast.packedGroup 6 0x3ba024c00307622c940ba88610f7a40a4008403b94922c9443240378a4a00bc01b815100ca3a0c3ee84cd10c900de0018037005e177c7394037805e007c36a8629025e025483680530bbe1a62017c12f006e0054017906d00760254024804d0daa18a434c805389f614f447e905912bd013600185a50a5e41340f5404980921b5400f40498a9641b48b0886a805f00ec0978525006e21ac0a8804d19c6005401d812f006e012400f86d50c521494017815900a601c425784350411012601d8015025e149401b8003209a0384082886a807704bc00f86d5006e286c5338e1b10d500de001853b0a3e00dc671803b207615aa01dc03700763fbc1fc801509ae338c802907e8077338c00a852500a61a8201bc0031f661b54314801509b200ec094811902b2012404883df006e39ca024c015007604a408c815909b209a405680031f661b54314853b045604640ac8047105e0e6a01dc015009213640018fb30daa18a4292804700fa02246738807007603ec10c8159010a0382044c0031f661b5431a86292232086c4328089103501f602380490a3e14ec00190071f661b5431a916110ca206c4038643221601f42fc83930976093a024c015008e087c133800302ae01243a7804d10ca218426f90af0db1013600a80e9043e151c001821901c20ae411282428093000c7d986d50c52147c29d811902b202cc01bc52501f61ebc0a840158006013400a80491ce600da024c04d07e2216a00ad035002a013401b4015825e013422380030a4a012407c885b002a0384082c21902a10056026885b00063ecc36a861107e2351c1178375043e099c06b83cf07f6005408740f9809a265402680031f661b54314852510b644640a8404981f20134292804910b503e60268a4081130224879408599c642d4195843c81070874281404d808e007c36a86790c521a7c001809502be30bc026886480cf0f5c008404d863e0fc42294037825e296a00ac525025e00546718133002200dc02680670852109400084271ef6136c1d48fb9069100de00a8ce3025e004401b80679a8e0f8c0664037802a338c1d583a70a1e04cc01b826b01063ee41fc84db00ce0d22041c015026606b201bc01519c61e0489e81330a4a013414085e8802b04e400a8241006e0064110823b047207dc2e08085053500de120801501f205e41208001006e136c04184910f5207b207cc24101f203f61118a9681f309e40978023070e05bc01b8505217100562ef812f003e1b542f680f907f62c8c008853f002a041464a83ff1296212c06481c2802b007c36a8679034a03f41ff87e111a6032400a40fd834a177c00f86d50cf218a4001894b03c204243ec40f98bbe04bc00f86dd0d2e1b5433c86290006041c0d280fd01f2252c0f08109863e39ca07cc5df01f1041e2ef801f0dba1a5c36a862901f2252c42582751cc9041625c87da81fb177c3ec80f98762107a07bc1030342130a077c6d904da12fa074c4d904ce087c0b381b109224202039c4db07f201ca06bcce30021033e6178acf14b9031e0c6809480f701ec18580e0816f1d743ad80cf0ea902d60e7865c8163099c130408b81161dd2005c00b022d02b60058788814b002c46140a380160f2a04ec00b15590246005837080ff002c877407580161bd2039c00b1755019e0058f8e80bb0fdc0084031818a0852008c05d147200c41a68010806300c43d2405f857e038202ec941003e04bc51d884500ba1b5429d87c3145501764228003128200447418109076a0564070803700a7035c21e8443065500c64228941092e00c44dd8a3900a60384008894100ba44e42548a2a80bb211402e80110062041c0dd822680bb28e442289410022014c070835b145600442c6805d0016112c0608053023a004401889bb01220fe45569083130d017606080110b1a014c08e853b006226ec8418987007244e404a85270916174202bca8d01e64362029c845012a0394069894101820b7c02b83b7002f01b462c4011802228944a08845002e2c9451c40179282261c01889bb108a313c0e34011802223a401889bb108a250404a815b20fa19243148e64802300440708845128228940298a390062005c25390ab0289005e00880e1107e25040298a39012a001c51580170b3a28ca008c83f144a014c51c805d1476004404a805f145e125451984ed09be0ebc56a8f3e80bf02544a080fd145603a45194011944a014c51c821f012a00441368104802300c44dd828d0c96176c86287a503a2004202ec17100a721145128b250159012659281508073002c0634031806214d451c8a2512822eec0778fe50f4900c629a8a39008e14d451c8b25108900ae09d8692802f123c517400b8072005c2b1851d0aca156428d85610a12002c069802b0b42014a015d17d0055002e01c802b0a122f8c015804901ee002c01c851d0a0e146c018909109190126024803880a712340eb40398a3a146c3ab81db007200ac5898031802e158c2b285590ac2075a00bc51d0a36005c2068757002f0b7c0058c2d03e62f04584802b0a3a141c28d8031060a0c1c6088c011846029425584670912005c09682628063146c615851d091a002c0f98bc1185600ac2838485014e2d7c0ca8094801700ac00580a70a16178a005c053072e00c4005802b03e614742b2851b0ac22d7c13d81ed2002)) (q (ReplayFast.packedGroup 6 0xa056c033103502ae01989ca815300cc3a940a580661e52051c03313a1028601989cc8137128c0014097894e000a048c033042d023e019889c811b12a4001407f9f26000a039c03311b1016e01989c4808b00cc4eb404380661fea012c0250006058401140278a66000a012c003011a01fc254808f008a009c6cf80251b72010c02d8c5709e2000404a818d1b1a07dc1af849880b7000c0218045011a01fc254828a808701140118091008a05340398d8c804b009c6cf8045012e315c012814d018e3632012c003011a01fc2548045012e315c0138d9f01420c4c04781b51b7e05bc01280431b66002474a86cd0b7241ec02d80eb1aa5025e0018045011a01fc254803f02de000c046807f060a36dc1ae809b20c6011404b808f036a129c09f814f1b2a42642768dc08137023403f83051b6e36cc7f08dbe8123024462b4097808a01f46c6807318ae008c048c14b1ae501f62f2800280e7009c0638d9e804f000c0228023004e315c1228318804f011404781d9001202346df8027013601cc02d80e5011201f2039c003011a01fc254804509e207d46e081f11b1a023c0e58d95028e076400481b50b5216ac5a785b721321b340548db8808b000c6c180911b3e025408d8d9f00e60114001808d00fe129c0fa8dc10952007a039c003011a01fc25384a90ade01cc0fa815f003e3702048c095000608146c1808f0046064c0c38c571b1a07dc0f182451ffd023e0198003011a01fc25482171b3e1d940b6815d1b0501fe001807f2272014c6b9408d9b66008c6df841118ae1af46b94007800e000a044c033026902163c9800280ff000c122802280fb03b46b940758402017c07040738066000c01182450f06034c07181351ae501c689c800280cb017c7fb40638066247a022c15f12c500f629b80028047000c29b80950006008c748803d09521f5c54284ed1e76007c0af85fa8047000c01e84a91b3a13c40228023029a018a022cf39008a019479540678fae000a01ecf39007a32cc2088f2a807b3ce40348f2b007a01961cc8da680a700cc09e404d840232ea008c03303a20042020c00302be1744633848b00810126064861c808f017c0a440379b96000a019c535000500be08588ee802304f41aa400380060044019804d01fe00ba019c56f0022023c017401182a20124032854100221852001c151006606d40328119002203a474b902f009202440428003014a014c2e3902a80670544074811900223a5c0384011808e025c0a88065006600440d58048802300cc056801101d201942638075010a014c2e3902b132217bc1fd8108806702b4000803300220174552803700921ae404240378156019401d81050b26055408e8130802302b40a880650022028c2c580ff00c20122008c04d006601cc029815100ca00dc0d380490e2644640d586270c5e01740558f710be601f407780b31fe22c7c1fd826d00ce004409081031ee6054c849810680fb02ac220808900fe048415b4075810a162401c4003800600ee087800581560e9a001c0750832054401d80f9008e150410d8b8b00fa050400280d90005001603a8419000901d632d8052807700ec038c02f009100ee02481a7006e00ec0468267208606841418151008e04641d284dd021e161201dc151006e14f4023803b019a0c540388074819b011c08c82670b8a03dc82140a380ba028a05ec217025606bc3c840b189320534302408f8f1e0212044c0ab167502160668097016200dc0018119036a092c032808f01121b0435f86b31f8219ec0a880bd01d202146338eed00a6058c02f80dd0576136c1ba83f9080e0d22066c151047a0224074826d051a013432486470c523dc407d822d02b213d42bb81d5019900be10f821302a2023401780950112056c11886290c9241f2038c0c900e1050e0d98c7a828305cc0918fec826704a404a41318206004202dc2df00b504be16f82cc81c30bfc070412d85e60382094c49501c1049e24d80e082470ebc070401187b20042090c32300210476207801081570e140084085815603cc85e407580ea01c420285c510f202c4136808482330fc4032411781a604f43cd410f882a0042052c4db0149042e1b580e0810b021403a90bd00e104267e0823102b23e6c231400380062962083c0030f710416001812081f3000c7fe408d80060232077c00314bd03a60018e1081bb000c3a840cd8006048a059c0030d8502c600190a4815b000c833409780061d8a048c0031f41023e00187448113000c4ea4085800626da03ec003143101d60018a0a80e3000c41d4065800621a2029c003149901360018a6a8093000c4d3404780062e4201dc589170602c201bc00314c900be00188fe803f0934529401591ee081c4e64003806e069c017801f0daa18a400a8003008e00ec1da83b101c203744c68127028208a488c8391109a39a4427403b805e011c001808f10a2025400a802f006e007c36a80470006023c31485df1fca201c47390f502b21f740ea8071012e090431240378a4a04bc01780150b2600dc26c803b0092177c00f86d5019a1a641fb80752211012626c811902b2007c36a820304b60f7c03a8786807704bc00a802f006e00ec2928151009a0224673912b131900ee292815104ce055c01d8049009b095c43540498a4a151c2c9801f0da63dc400180490416) (ReplayFast.packedGroup 6 0x8c3db82d512ba0314100802300da034c62c402d805a137c01187b70402025416a8129006d00b6003802c807b00f4015c3b300563012016c095005a137c233856f003e008c2bc80710f6e057c062820b183a0ecc3248693180a00f62b9828c805b02540168129006a008c16a8201006f01b466a403580460292016c06300e2016c01180a50766031400380ab091e057c75080278da23712012c0070401006e3db82d50099003611a800c801703640064003801a000c01a8027012e1af4233800b00f611f400d802d007a00dc01f809103de06d4775802519321b3c0ee402583663d5c77380251ea100fe65281b31e1d00f676481b3191900de006801b004e025c35e80c7012a061c63f800d004e025c35e801b006e00f46294037801a009c04d80f50da100b6006801b004e025c35e803500f611f46618ecb005a02540c68f10805b003401380970d7a000c005801b1eb200d403d847d1d96119c1028091163a06d47758f53004b12f40ee401b804e026c04b80370007003401a8027012e1af40018a7914ee00b451a4003801a03740068003004e025c35e80d3002600943c1886f0e9a006a001c0950046003407f8027012e1af404d80d3002600943a6801b0005009607f83f9004a136c08280ec804b003406e8024807725740328950804b00340138097006a1af404d80d900a6034c009803902da1d34012800d01ba024408d80790116050c74340378d3a05cc5074035804e025c01a8b551f220eaa01ac00d01ba0034013809706fa0fe47c880d901f1009e0068027016604d2012c09500370b541008c588017025c23c837900f500260668059001a00d432d80dd00a6006c004894b0fea0ecc5654009801a002c06e865b00a600d400d80e701d2139c7ff80370182002401d80248017003400580dd0cb6014c01a801b01ce08cc0668111025500ee6ba8d6d013e35ba01bc01b0cb608fc066803b006e26340658042806f086c58b88508037003411f80cd01ba1e0c3c880410075002e07081fb001a0384075823f01ba196c029803500fa03a4066803f0226002c0468037021e329c1d48d27003601ac0738791008301843af400b81c207d407484ad001a08fc075803f0226010401b80dd0cb6014c01a807d01d203342a1810f020a329c1d4800b060a136c073879100c202da020c00d01ba004c32d8053006a01f42b7809102da1d346b38d591ac635946b5859f1ac100fe03e86f0807b003406e81d0806f003406e865b00a600d42b7878312960ecc7248d751c1a39640618902806b003406e80d2805f35dc3368d67014e063c6b1402381ba003200ec023005e00a432d83f1012a00dc2638b2b02be08c431785f30cfa035c0928d3300ee007401a4037812a0fc48b080410c92258c87c891080470fc40118057005f196c08640298cb6111c08c865b07e2254452d9083132a008c54680f30741008e05980391a8d00561f880d30052022400a8ad3051e410432485ed0c5219e40928077004601dc26389511dda035c1a0801d141d008e263831f0046182a00ac09107e202543c180150dda351405c40158f06196c05983f9013a03dc3c88137002a18a433487b2805300a40698adf005e0a3c324862922c208c4595402f95be0fc40ac828f0ca219242a785ed1f46131c0bf402981a62b7c1f8816d1afa01e414786490bda19e48b08125098e020403b802381ae00765b280930401004e06981b503a2004c00e8023012200a404a802f02da00446be402f82620b540368c508047004c0e880d3005206d404880531acd00763c181b503a20254009820701a6024456f875f02b606d414f82528027004c0524015810a011a009c1d1036a034c0318013002a056c118862f0bba007416a820101e10076029800702da358200ac01300a6034c0e8836f011d004e04a80d303a2018c0da815b046218b4351801301de04c4048816d1afa00546d18118802708c4317867d04022d9406b40118cea02ea006c0db007a00440fb81df00fe157c2ad81f1001a02c4046801c801b004403f803d0abe03f40fe81f72012077c01b80ff001a044c08080bc8023004c008803d060a0ce200ccee10ba210ec4ab4011802603ec025809517b613c401b8011047605e47b94013806e004c00c401d806e006600c837d0045004e025807f0ab636ec00984e102fd004e01e8037228e00740b6803f002605aa00ec037007a451c011801d021600bc0b9805b012a081c77f401d806e01fc01e9147004636ec0be8169003a041c04a80bf010e00b4746401d806e01fc01e9147004636ec0be806709da007450a8a1b09be2842010c0b30865007679f802d1e5d006600c8cb5025a3cb200cc02d036632ba009c01900d2111400e8021221a009c09080130122156c16480988043008409c809b05b904e600c806900f501ae03f80dd00d5026604c8094826b03740294111860a009a045c11b00f23a12019c0330221000e0458002817b00cc05e41178066045a00ac033002902de05b800282630d6c001412b8392000a090d0ab000504767ef8002823700cc095411980661d92084c033069d041e82e8002820b00cc13540ff806604e207dc251000503e6019876081ef434c00140efa1aa000a076cead000503ae763800281d3373400140e19b62000a06ec245000503662988002819b161c00140b38b1a))) (q (q (ReplayFast.packedGroup 5 0x10ec010800f185e0aec1618b9b046218bc33e839d0706299c015c6f70d5600342ba847108e60d8c0278177016a04ba010c6a50d4e19f43188fac8033123c21d805f02f5004604a80190036004404d8956803300bc00c84670ade0034011802b0f05006600c8467003f12b400d4019800e00464a88021003e1274048844b02da018c068801b0016122c00889631d0e2d4c32d81c51296006408e81228043007c048844b02da018c068801b00160044010811d00be3a02010c01b00c6007c0688091089605b40088e870a7612742458019072a3a0200fc02f003e00340188956803f00bc2b7853b0036002c245844b006e007c01c8003023a017c0108477126a0fbc1fe402180be006c245844b0076252c1fc802107f615ec37b869f173e257201dc01b09160fa401d4039805e00dc488806312ae148c48340378a76006c005848b0062255c19d89350072027402e87f51296062c01187828063006c005848b023a017c4ae84e91fed00be0048962805b025c00d402b8036023416a820100da13b466b401b804601c400d802b00261dda015c01b0056034c02981d11aee001c2cc81330f6900ae074801b0f0600ac06487bb0f6214ec3e18649003602940698095023e01c4029828f1ac20814017402b80361d7a00fc963022a018a00dc0e3003603a404a896300c6007c488802b05aa08047da90f8805703a44b1806304e214ec03885df151a001c595401f81ca006c00f807112960ecc4da401f803e006c03180e912c6000c4ab8523001a11fa00fc01f01ca006c031809504da21e4081807112960ecc06987f500a611346bb401f80e2177c00d80e912c614ec03188cf012a0154858401d87e2073200dc01d00e2177c00d8005876600ac37283fb0009006e038801d0a76007c04a85df003600c4100815f000e290200fc071012a177c00f820105aa0732013c127008d007e03880071bc6292200ec01d00e2177c07280e9012a293c1d9813b039a192416a828f000e44fc0cc8026803b03a4022401b9cfa13e427d8b62801b00b400684df0916257404a80a30ade008c3db8467011a007c0c188fb02be006c60e82310c9218b435180cf0a9a219401e828f003a082a00dc4df12ba008c818400d8036137c4ae800d005a122c051809511f60b54103815b033e1824326828e8037008c822400d8046119c2b79047006e0104006802309be006c04a400d806e010426f809505aa00fc00681f701be028c13889a08083008c036403f807e11bc1008c90807f137c01184670402332416e80d50fe6316201bc4df005a0254136895d0046119c2b780a30f6e00dc046801f02be031460e8b00806f) (ReplayFast.packedGroup 4 0x25424980168007000c005c011012a216c00c80230f61000e00f800b00420044001809508620da400d848b00be066c0578667004a008c3af402585aa01d2010c5df012a008c00bc01103a2009a007c01101560254007801b0916025c02f819b0159003e00080a0801b022407b4001801a003c00080aa801b002400b8001001a039401a400d80220004064800708ce034c010802f001a0112010c2010149005e04a80070002008c054803301a60b5410080168003008c0108001001e216a010c0010ebe009404a8007000200443af82d500da034c5fd40018046002406980950042003c00880010f6200a452083b3022d00a600780230022008404a80d300120004064802900290006064800700021eec00cc20100310006003802b00da25bc233800d000200be2768dc68003002c100800101ae1b8c3d083bf0f6d00ae0298d75024608043d64021812a0084011801280431f74010800701220044064802301a600ac8718da08057001c0848025003100860118011001e1f6c0648073023202440698775002a014c80b401985aa0072005c00b0035003e01180110092004404a802f091e057c60e843b00120064010803100de003c617854905760b0c1c782310c4e299c2918083005500c600881a3012900be0af81b880430064247815f183a)) (q (ReplayFast.packedGroup 3 0x34002801100360074430400580a2000c0168001003600040728005001215bc00b8011018a001c0078011012a004c00586490c5208c40af8193002a215a005c28d04da002c11e88f6800b000452280190bbe002400880c500090066000801a801300040048a60802f005c006c00300320044000802d0036001c00180e5012a00b45228a53018a05940068a108037008c3da401980060004016802307661ed200bc003000e025401680110002005c0af8c8300461ed43688bfa802f000c003802d14a5002e3098a60800f001c001c0230006006c04d80010f6a000c00d809b00220254000801910c1000e011800b0006) (ReplayFast.packedGroup 0 0x1802d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28551 : (runProg 6 (evenMask 217) (s28551,get4 s28551 0) p28551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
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
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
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
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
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
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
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
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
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
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u106 := (R u42 Z2136 42)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have good : Claims4 f s28551 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4972 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5730,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2405,(R (R Z6614 u98 98) u108 108),Z2405,Z2405⟩,⟨Z3505,(R Z7278 u75 75),Z3505,Z3505⟩⟩,⟨⟨Z272,(R (R Z5074 u84 84) u90 90),Z272,Z272⟩,⟨(R u91 (R u87 Z1590 87) 91),Z5978,(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨Z2658,Z6800,Z2658,Z2658⟩,⟨Z3733,(R Z7514 u98 98),Z3733,Z3733⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z5311 u56 56) u120 120),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1850,(R Z6192 u75 75),Z1850,Z1850⟩,⟨(R u57 Z2947 57),(R Z6911 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4019,(R Z7691 u28 28),Z4019,Z4019⟩⟩,⟨⟨(R u91 (R u87 Z954 87) 91),Z5559,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6436 u108 108),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R Z3259 u123 123),Z7089,(R Z3259 u123 123),(R Z3259 u123 123)⟩,(R (R Z4795 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4991 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5818,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6672,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3547,Z7347,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1656,(R Z6014 u108 108),Z1656,Z1656⟩,⟨(R Z2691 u56 56),Z6828,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3778,(R Z7562 u108 108),Z3778,Z3778⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5350 u90 90),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1897,Z6268,Z1897,Z1897⟩,⟨(R u57 Z3020 57),Z6960,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4283 u90 90),(R Z7728 u108 108),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩,⟨⟨Z1023,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1023,Z1023⟩,⟨(R (R u42 Z2162 42) u58 58),Z6484,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨Z3326,(R Z7124 u108 108),Z3326,Z3326⟩,(R (R Z4856 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5030 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1426 91),(R (R Z5840 u56 56) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2535 121),Z6722,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,(R (R Z7413 u16 16) u28 28),Z3610,Z3610⟩⟩,⟨⟨Z452,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z452,Z452⟩,⟨(R u42 Z1729 42),Z6058,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2741,(R Z6858 u98 98),Z2741,Z2741⟩,⟨Z3817,(R Z7596 u28 28),Z3817,Z3817⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1943,(R (R Z6334 u16 16) u108 108),Z1943,Z1943⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7003,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R (R Z4699 u56 56) u120 120),Z7782,(R (R Z4699 u56 56) u120 120),(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨Z1092,Z5632,Z1092,Z1092⟩,⟨Z2295,(R Z6518 u108 108),Z2295,Z2295⟩,⟨Z3382,Z7166,Z3382,Z3382⟩,(R (R Z4907 u78 78) u84 84)⟩⟩,⟨⟨⟨Z166,(R (R (R Z5048 u56 56) u78 78) u120 120),Z166,Z166⟩,⟨Z1497,(R (R Z5867 u56 56) u120 120),Z1497,Z1497⟩,⟨(R Z2610 u98 98),(R Z6758 u75 75),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3647,(R Z7468 u16 16),Z3647,Z3647⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5262,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1819,(R Z6130 u28 28),Z1819,Z1819⟩,⟨Z2839,Z6887,Z2839,Z2839⟩,⟨Z3866,(R Z7646 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z882,(R (R (R Z5415 u56 56) u90 90) u120 120),Z882,Z882⟩,⟨(R u7 Z1993 7),Z6394,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),(R Z7068 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4749 u78 78),(R Z7839 u108 108),(R Z4749 u78 78),(R Z4749 u78 78)⟩⟩,⟨⟨Z1121,(R (R Z5684 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u62 Z2351 62),(R Z6566 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3441,(R (R Z7217 u28 28) u75 75),Z3441,Z3441⟩,(R Z4936 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4977 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1194,(R (R Z5735 u56 56) u120 120),Z1194,Z1194⟩,⟨(R Z2423 u43 43),(R Z6626 u98 98),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3512,(R Z7295 u16 16),Z3512,Z3512⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1606,Z5988,Z1606,Z1606⟩,⟨(R Z2665 u123 123),Z6807,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3741,Z7520,Z3741,Z3741⟩⟩,⟨⟨Z615,(R Z5329 u90 90),Z615,Z615⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z6218 u75 75) u108 108),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u121 Z2952 121),(R Z6917 u16 16),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4079 u78 78),Z7699,(R Z4079 u78 78),(R Z4079 u78 78)⟩⟩,⟨⟨Z973,Z5564,Z973,Z973⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6450,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3293 126),(R Z7097 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩,Z4814⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4998 u78 78) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1296,(R Z5824 u117 117),Z1296,Z1296⟩,⟨Z2490,Z6688,Z2490,Z2490⟩,⟨Z3564,Z7364,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z389 1),(R Z5147 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1666 1),Z6026,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2706,(R Z6835 u108 108),Z2706,Z2706⟩,⟨Z3784,(R Z7574 u108 108),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z719 7),(R Z5357 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6284,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6966,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R Z4311 u90 90),(R (R Z7742 u28 28) u98 98),(R Z4311 u90 90),(R Z4311 u90 90)⟩⟩,⟨⟨(R Z1046 u23 23),(R (R Z5585 u56 56) u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R Z6494 u28 28),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨Z3351,(R (R Z7133 u28 28) u108 108),Z3351,Z3351⟩,Z4883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5035 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u121 Z2548 121),Z6729,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R (R Z7430 u16 16) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u42 Z459 42),(R Z5201 u90 90),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨Z1766,Z6080,Z1766,Z1766⟩,⟨(R u62 Z2777 62),(R Z6865 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3825,(R Z7607 u98 98),Z3825,Z3825⟩⟩,⟨⟨(R u1 Z828 1),(R Z5398 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1971 u98 98),(R Z6348 u16 16),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u62 Z3181 62),(R Z7031 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R (R Z4727 u56 56) u120 120),(R Z7792 u108 108),(R (R Z4727 u56 56) u120 120),(R (R Z4727 u56 56) u120 120)⟩⟩,⟨⟨(R Z1101 u30 30),Z5637,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2316,Z6528,Z2316,Z2316⟩,⟨Z3388,Z7172,Z3388,Z3388⟩,(R (R Z4915 u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z5054 u56 56) u78 78) u120 120),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u126 Z1541 126),(R Z5871 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2619,Z6774,Z2619,Z2619⟩,⟨Z3661,(R Z7477 u16 16),Z3661,Z3661⟩⟩,⟨⟨Z550,(R (R Z5289 u56 56) u120 120),Z550,Z550⟩,⟨Z1824,Z6148,Z1824,Z1824⟩,⟨(R (R Z2850 u23 23) u56 56),(R Z6891 u28 28),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3875,(R (R Z7663 u98 98) u108 108),Z3875,Z3875⟩⟩,⟨⟨Z909,Z5514,Z909,Z909⟩,⟨Z2030,Z6408,Z2030,Z2030⟩,⟨(R u126 Z3208 126),(R (R Z7072 u16 16) u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4754 u84 84),(R Z7851 u108 108),(R Z4754 u84 84),(R Z4754 u84 84)⟩⟩,⟨⟨Z1126,(R (R Z5690 u56 56) u120 120),Z1126,Z1126⟩,⟨(R u62 (R u42 Z2360 42) 62),Z6578,(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨Z3447,(R Z7233 u75 75),Z3447,Z3447⟩,(R (R Z4941 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4983 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1206 u23 23) u56 56),(R (R Z5744 u56 56) u120 120),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z2430,(R Z6638 u108 108),Z2430,Z2430⟩,⟨Z3522,Z7314,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z304 7),(R Z5109 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1637,(R Z5998 u98 98),Z1637,Z1637⟩,⟨Z2674,(R Z6814 u108 108),Z2674,Z2674⟩,⟨Z3757,(R Z7526 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z644,(R (R (R Z5337 u56 56) u90 90) u120 120),Z644,Z644⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6236 u16 16),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u121 Z2960 121),(R Z6934 u16 16),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4119 u78 78),(R (R Z7708 u98 98) u108 108),(R Z4119 u78 78),(R Z4119 u78 78)⟩⟩,⟨⟨Z980,Z5571,Z980,Z980⟩,⟨(R u42 Z2140 42),(R Z6464 u98 98),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u126 Z3306 126),Z7107,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4823 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5005 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5831,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2502 u108 108),Z6702,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3570,Z7383,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1701 65),Z6032,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6842 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3800,Z7586,Z3800,Z3800⟩⟩,⟨⟨(R u7 Z725 7),(R Z5366 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1927,(R Z6304 u16 16),Z1927,Z1927⟩,⟨Z3115,Z6977,Z3115,Z3115⟩,⟨Z4439,(R Z7748 u28 28),Z4439,Z4439⟩⟩,⟨⟨Z1054,Z5596,Z1054,Z1054⟩,⟨(R u42 Z2254 42),(R Z6502 u98 98),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3357,(R Z7146 u98 98),Z3357,Z3357⟩,(R (R Z4891 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5039 u56 56) u78 78) u120 120),Z141,Z141⟩,⟨(R Z1469 u30 30),Z5852,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2579,Z6737,Z2579,Z2579⟩,⟨Z3619,(R Z7443 u16 16),Z3619,Z3619⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5206 u90 90),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1789 u43 43),Z6108,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u62 Z2790 62),(R Z6874 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3854,(R Z7627 u108 108),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1975 u98 98),Z6358,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u126 Z3195 126),(R Z7047 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R Z4737 u78 78),(R Z7803 u98 98),(R Z4737 u78 78),(R Z4737 u78 78)⟩⟩,⟨⟨Z1107,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1107,Z1107⟩,⟨Z2325,(R (R Z6538 u28 28) u98 98),Z2325,Z2325⟩,⟨Z3425,(R Z7185 u75 75),Z3425,Z3425⟩,(R (R Z4920 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5059 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1557,Z5956,Z1557,Z1557⟩,⟨Z2634,(R (R Z6783 u16 16) u28 28),Z2634,Z2634⟩,⟨Z3689,(R Z7491 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5297,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1830,Z6164,Z1830,Z1830⟩,⟨(R u57 Z2939 57),Z6895,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3879,Z7676,Z3879,Z3879⟩⟩,⟨⟨(R Z915 u90 90),Z5525,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2055 u56 56),(R Z6420 u98 98),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3229,(R Z7076 u16 16),Z3229,Z3229⟩,Z4771⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5699 u56 56) u120 120),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u62 (R u42 Z2367 42) 62),(R Z6588 u108 108),(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,⟨Z3455,(R (R (R Z7249 u28 28) u75 75) u98 98),Z3455,Z3455⟩,(R (R Z4947 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4987 u78 78) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1235,(R (R Z5750 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2454,Z6656,Z2454,Z2454⟩,⟨Z3531,(R Z7328 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5113 u84 84),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1649,Z6006,Z1649,Z1649⟩,⟨Z2681,(R Z6821 u98 98),Z2681,Z2681⟩,⟨Z3763,(R Z7545 u98 98),Z3763,Z3763⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5341 u90 90),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1888,Z6252,Z1888,Z1888⟩,⟨(R (R u121 Z2964 121) u123 123),(R (R Z6942 u16 16) u108 108),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,⟨(R (R (R Z4179 u56 56) u84 84) u120 120),Z7721,(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨Z989,(R Z5577 u117 117),Z989,Z989⟩,⟨(R u42 Z2151 42),Z6472,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3321,Z7116,Z3321,Z3321⟩,Z4843⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R Z5835 u56 56) u120 120),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2507,Z6715,Z2507,Z2507⟩,⟨Z3594,(R Z7392 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u42 Z1714 42),Z6050,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2729,Z6850,Z2729,Z2729⟩,⟨Z3806,(R Z7592 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u79 79),(R Z5372 u90 90),(R (R (R Z808 u72 72) u78 78) u79 79),(R (R (R Z808 u72 72) u78 78) u79 79)⟩,⟨Z1934,(R Z6324 u16 16),Z1934,Z1934⟩,⟨Z3124,(R (R Z6993 u28 28) u98 98),Z3124,Z3124⟩,⟨(R (R Z4639 u56 56) u120 120),(R (R Z7759 u28 28) u108 108),(R (R Z4639 u56 56) u120 120),(R (R Z4639 u56 56) u120 120)⟩⟩,⟨⟨Z1079,Z5625,Z1079,Z1079⟩,⟨(R u42 Z2258 42),Z6510,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3375,Z7158,Z3375,Z3375⟩,(R (R Z4901 u56 56) u120 120)⟩⟩,⟨⟨⟨Z162,(R (R Z5043 u78 78) u117 117),Z162,Z162⟩,⟨Z1487,(R (R Z5860 u56 56) u120 120),Z1487,Z1487⟩,⟨(R Z2585 u58 58),(R Z6744 u108 108),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3639,(R (R Z7457 u16 16) u108 108),Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z5241,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u107 Z1799 107),Z6118,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2816 126),Z6883,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3861,(R Z7633 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z864,(R Z5410 u90 90),Z864,Z864⟩,⟨(R u7 Z1986 7),(R Z6370 u98 98),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3200 126),(R Z7053 u16 16),(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨(R Z4744 u78 78),(R (R Z7814 u98 98) u108 108),(R Z4744 u78 78),(R Z4744 u78 78)⟩⟩,⟨⟨Z1114,Z5656,Z1114,Z1114⟩,⟨Z2344,(R (R Z6554 u28 28) u108 108),Z2344,Z2344⟩,⟨Z3433,(R (R Z7196 u16 16) u75 75),Z3433,Z3433⟩,(R Z4930 u78 78)⟩⟩,⟨⟨⟨Z267,(R (R Z5069 u84 84) u117 117),Z267,Z267⟩,⟨(R u91 Z1580 91),Z5968,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2645,Z6793,Z2645,Z2645⟩,⟨Z3708,Z7500,Z3708,Z3708⟩⟩,⟨⟨Z589,Z5306,Z589,Z589⟩,⟨Z1836,(R Z6178 u75 75),Z1836,Z1836⟩,⟨(R u57 Z2943 57),Z6899,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3883,(R Z7683 u108 108),Z3883,Z3883⟩⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R Z5538 u117 117),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6428,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z3234 u64 64),(R Z7081 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4783⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5707,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u126 Z2388 126),(R Z6602 u98 98),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,(R (R Z7261 u75 75) u108 108),Z3498,Z3498⟩,(R (R Z4951 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4973 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1177 87),Z5731,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2411,(R (R Z6616 u98 98) u108 108),Z2411,Z2411⟩,⟨Z3506,(R (R Z7279 u75 75) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z292,(R (R Z5075 u84 84) u90 90),Z292,Z292⟩,⟨(R u91 Z1592 91),Z5980,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2660 u123 123),(R Z6802 u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3735,Z7516,Z3735,Z3735⟩⟩,⟨⟨Z599,Z5312,Z599,Z599⟩,⟨Z1851,(R Z6200 u75 75),Z1851,Z1851⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z6913 u75 75) u108 108),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R (R Z4039 u56 56) u120 120),(R (R Z7693 u28 28) u108 108),(R (R Z4039 u56 56) u120 120),(R (R Z4039 u56 56) u120 120)⟩⟩,⟨⟨(R u91 Z958 91),Z5561,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6440,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R Z3260 u123 123),Z7090,(R Z3260 u123 123),(R Z3260 u123 123)⟩,(R (R (R Z4796 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4995 u78 78),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5819 u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6674 u108 108),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3550,(R Z7349 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z341 7),(R Z5141 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1658,(R Z6016 u108 108),Z1658,Z1658⟩,⟨Z2694,(R Z6829 u28 28),Z2694,Z2694⟩,⟨Z3780,Z7566,Z3780,Z3780⟩⟩,⟨⟨(R Z677 u30 30),(R Z5351 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1902,Z6272,Z1902,Z1902⟩,⟨(R u57 Z3029 57),(R Z6961 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R (R Z4301 u56 56) u90 90) u120 120),(R Z7729 u108 108),(R (R (R Z4301 u56 56) u90 90) u120 120),(R (R (R Z4301 u56 56) u90 90) u120 120)⟩⟩,⟨⟨Z1032,(R Z5582 u117 117),Z1032,Z1032⟩,⟨(R u107 Z2226 107),Z6486,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3333,Z7126,Z3333,Z3333⟩,(R Z4879 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5032 u78 78) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1427 91),Z5842,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2541 121),Z6725,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R Z7417 u16 16),Z3611,Z3611⟩⟩,⟨⟨(R u42 Z453 42),(R (R Z5189 u84 84) u117 117),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u42 Z1732 42),Z6060,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2744,(R (R Z6859 u98 98) u108 108),Z2744,Z2744⟩,⟨Z3821,Z7599,Z3821,Z3821⟩⟩,⟨⟨(R u1 Z817 1),(R Z5395 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1953,(R (R Z6336 u16 16) u108 108),Z1953,Z1953⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7022,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z7783 u108 108),(R (R (R Z4711 u56 56) u117 117) u120 120),(R (R (R Z4711 u56 56) u117 117) u120 120)⟩⟩,⟨⟨Z1095,Z5633,Z1095,Z1095⟩,⟨Z2304,(R Z6520 u108 108),Z2304,Z2304⟩,⟨Z3384,(R Z7167 u108 108),Z3384,Z3384⟩,(R (R Z4908 u78 78) u84 84)⟩⟩,⟨⟨⟨Z182,(R Z5050 u78 78),Z182,Z182⟩,⟨Z1498,Z5868,Z1498,Z1498⟩,⟨(R Z2611 u98 98),(R (R Z6760 u75 75) u108 108),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3649,(R (R Z7470 u16 16) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5265 u56 56) u120 120),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1820,(R Z6132 u28 28),Z1820,Z1820⟩,⟨Z2842,Z6888,Z2842,Z2842⟩,⟨Z3868,Z7654,Z3868,Z3868⟩⟩,⟨⟨Z884,(R (R (R Z5416 u56 56) u90 90) u120 120),Z884,Z884⟩,⟨(R u7 Z1995 7),Z6400,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3205 126),(R Z7069 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R Z4750 u78 78),(R Z7844 u108 108),(R Z4750 u78 78),(R Z4750 u78 78)⟩⟩,⟨⟨Z1123,Z5686,Z1123,Z1123⟩,⟨(R u62 (R u42 Z2354 42) 62),(R Z6568 u28 28),(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨Z3443,(R Z7221 u75 75),Z3443,Z3443⟩,(R (R Z4938 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4978 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1199,Z5736,Z1199,Z1199⟩,⟨(R Z2426 u43 43),(R Z6628 u98 98),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3517,(R Z7301 u16 16),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R (R Z5086 u84 84) u90 90),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5990 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2666,(R Z6808 u28 28),Z2666,Z2666⟩,⟨Z3753,Z7521,Z3753,Z3753⟩⟩,⟨⟨Z620,(R Z5332 u90 90),Z620,Z620⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z6224 u75 75),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u121 Z2953 121),Z6920,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4091 u78 78),(R Z7701 u108 108),(R Z4091 u78 78),(R Z4091 u78 78)⟩⟩,⟨⟨Z974,Z5565,Z974,Z974⟩,⟨(R u121 Z2126 121),Z6452,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3294 126),Z7101,(R u126 Z3294 126),(R u126 Z3294 126)⟩,Z4815⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5825 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2495,(R Z6694 u108 108),Z2495,Z2495⟩,⟨Z3566,(R Z7366 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z392 1),(R Z5165 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),Z6028,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6837,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3786,(R Z7578 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6292,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6967 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨Z4371,(R (R Z7743 u28 28) u98 98),Z4371,Z4371⟩⟩,⟨⟨(R Z1047 u23 23),Z5586,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R Z6496 u28 28),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨Z3352,(R Z7135 u28 28),Z3352,Z3352⟩,(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5036 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1447,(R Z5849 u117 117),Z1447,Z1447⟩,⟨Z2560,(R Z6731 u75 75),Z2560,Z2560⟩,⟨Z3616,(R Z7438 u16 16),Z3616,Z3616⟩⟩,⟨⟨(R u42 Z460 42),(R Z5202 u90 90),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨Z1768,Z6092,Z1768,Z1768⟩,⟨(R u62 Z2780 62),Z6869,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,(R (R Z7608 u98 98) u108 108),Z3830,Z3830⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1972 u98 98),Z6350,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u62 Z3182 62),(R Z7033 u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩,⟨(R (R Z4733 u78 78) u84 84),(R Z7793 u108 108),(R (R Z4733 u78 78) u84 84),(R (R Z4733 u78 78) u84 84)⟩⟩,⟨⟨Z1103,(R (R Z5640 u56 56) u120 120),Z1103,Z1103⟩,⟨Z2318,Z6530,Z2318,Z2318⟩,⟨Z3413,(R Z7179 u75 75),Z3413,Z3413⟩,(R (R (R Z4917 u78 78) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R (R Z5055 u56 56) u78 78) u120 120),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5872 u56 56) u120 120),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2620,(R Z6775 u108 108),Z2620,Z2620⟩,⟨Z3663,(R (R Z7485 u16 16) u108 108),Z3663,Z3663⟩⟩,⟨⟨Z555,Z5290,Z555,Z555⟩,⟨Z1825,(R Z6154 u108 108),Z1825,Z1825⟩,⟨(R u87 Z2869 87),Z6892,(R u87 Z2869 87),(R u87 Z2869 87)⟩,⟨Z3876,Z7667,Z3876,Z3876⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5518 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2041,(R Z6412 u28 28),Z2041,Z2041⟩,⟨(R u126 Z3209 126),(R Z7073 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4762 u84 84)⟩,⟨⟨Z1127,Z5691,Z1127,Z1127⟩,⟨(R u62 Z2362 62),Z6580,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,(R (R Z7234 u75 75) u108 108),Z3451,Z3451⟩,(R (R Z4944 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4984 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1207 u23 23) u56 56),Z5746,(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u107 Z2433 107),(R Z6640 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3524,(R Z7316 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z306 7),(R Z5110 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1638,(R Z6000 u98 98),Z1638,Z1638⟩,⟨Z2675,Z6816,Z2675,Z2675⟩,⟨Z3759,(R (R Z7527 u28 28) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R Z5338 u90 90),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1871,Z6240,Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R Z6935 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4121 u84 84),Z7712,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩,⟨⟨Z982,(R Z5573 u117 117),Z982,Z982⟩,⟨(R u42 Z2143 42),Z6466,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3315 u120 120),Z7112,(R Z3315 u120 120),(R Z3315 u120 120)⟩,Z4825⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5006 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1368 91),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2503 u108 108),Z6708,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3589,(R Z7384 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z422 65),(R Z5171 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1703 65),(R Z6044 u16 16),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2720,(R Z6843 u28 28),Z2720,Z2720⟩,⟨Z3801,(R (R Z7589 u28 28) u98 98),Z3801,Z3801⟩⟩,⟨⟨Z803,(R Z5367 u90 90),Z803,Z803⟩,⟨Z1928,(R Z6306 u16 16),Z1928,Z1928⟩,⟨(R (R Z3118 u108 108) u123 123),Z6986,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩,⟨(R (R Z4459 u56 56) u120 120),(R Z7754 u28 28),(R (R Z4459 u56 56) u120 120),(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5600,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u42 Z2255 42),(R Z6504 u98 98),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3359,(R Z7147 u98 98),Z3359,Z3359⟩,Z4893⟩⟩,⟨⟨⟨Z158,(R Z5040 u78 78),Z158,Z158⟩,⟨(R Z1470 u30 30),(R (R Z5854 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2581 u58 58),(R Z6740 u98 98),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3620,(R (R Z7447 u16 16) u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z5207 u90 90),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R Z1790 u43 43),(R Z6111 u16 16),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2792 62),(R Z6878 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3858,(R Z7628 u108 108),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z847 65),(R Z5406 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1976 u98 98),Z6359,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u126 Z3197 126),(R Z7048 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4738 u78 78),(R (R Z7804 u98 98) u108 108),(R Z4738 u78 78),(R Z4738 u78 78)⟩⟩,⟨⟨Z1108,(R Z5648 u117 117),Z1108,Z1108⟩,⟨Z2332,(R Z6542 u28 28),Z2332,Z2332⟩,⟨Z3427,(R (R Z7188 u16 16) u75 75),Z3427,Z3427⟩,(R (R Z4921 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5065 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1563,Z5958,Z1563,Z1563⟩,⟨Z2635,(R Z6787 u16 16),Z2635,Z2635⟩,⟨Z3690,Z7495,Z3690,Z3690⟩⟩,⟨⟨Z583,(R (R Z5300 u56 56) u120 120),Z583,Z583⟩,⟨Z1831,Z6168,Z1831,Z1831⟩,⟨(R u57 Z2940 57),Z6896,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3880,Z7677,Z3880,Z3880⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5529 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2056 u56 56),Z6422,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3231,(R Z7077 u16 16),Z3231,Z3231⟩,Z4777⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u62 Z2368 62),Z6592,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3456,(R (R Z7251 u28 28) u75 75),Z3456,Z3456⟩,(R (R (R Z4948 u78 78) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1242 57),(R (R Z5751 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2459,(R Z6660 u108 108),Z2459,Z2459⟩,⟨Z3533,Z7337,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z335 7),(R Z5114 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1650,Z6008,Z1650,Z1650⟩,⟨Z2682,Z6823,Z2682,Z2682⟩,⟨Z3764,Z7552,Z3764,Z3764⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5344 u90 90),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1893,(R Z6256 u28 28),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6945 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4243 u56 56) u120 120),Z7722,(R (R Z4243 u56 56) u120 120),(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨(R Z992 u28 28),(R (R Z5578 u56 56) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R u42 Z2157 42) u58 58),Z6476,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨Z3322,(R Z7118 u28 28),Z3322,Z3322⟩,(R Z4845 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5010 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R Z5836 u56 56) u120 120),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R u57 Z2509 57),Z6718,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R Z7393 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z440,(R Z5181 u84 84),Z440,Z440⟩,⟨(R u42 Z1720 42),Z6052,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2732,(R Z6852 u108 108),Z2732,Z2732⟩,⟨Z3808,(R (R Z7593 u28 28) u108 108),Z3808,Z3808⟩⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R Z5390 u90 90),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨Z1936,(R Z6326 u16 16),Z1936,Z1936⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨Z4647,(R Z7762 u28 28),Z4647,Z4647⟩⟩,⟨⟨Z1082,(R (R Z5629 u56 56) u120 120),Z1082,Z1082⟩,⟨Z2259,Z6512,Z2259,Z2259⟩,⟨Z3376,(R Z7159 u108 108),Z3376,Z3376⟩,(R (R Z4902 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5044 u56 56) u78 78) u120 120),Z163,Z163⟩,⟨Z1490,(R (R Z5861 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2590,Z6746,Z2590,Z2590⟩,⟨Z3642,(R (R Z7462 u16 16) u98 98),Z3642,Z3642⟩⟩,⟨⟨(R Z514 u27 27),Z5245,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u107 Z1805 107),Z6124,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2818 126),(R Z6884 u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3862,Z7637,Z3862,Z3862⟩⟩,⟨⟨Z875,(R Z5411 u90 90),Z875,Z875⟩,⟨(R u7 Z1987 7),Z6374,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3201 126),Z7062,(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R Z4745 u78 78),(R Z7823 u108 108),(R Z4745 u78 78),(R Z4745 u78 78)⟩⟩,⟨⟨Z1116,(R (R Z5660 u56 56) u120 120),Z1116,Z1116⟩,⟨Z2345,(R Z6560 u28 28),Z2345,Z2345⟩,⟨Z3434,(R (R (R Z7198 u16 16) u75 75) u108 108),Z3434,Z3434⟩,(R Z4931 u78 78)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5070 u56 56) u84 84) u120 120),Z268,Z268⟩,⟨Z1583,(R Z5972 u16 16),Z1583,Z1583⟩,⟨Z2646,Z6795,Z2646,Z2646⟩,⟨Z3710,(R Z7504 u98 98),Z3710,Z3710⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1837,(R Z6184 u75 75),Z1837,Z1837⟩,⟨(R u57 Z2944 57),Z6900,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3886,(R Z7684 u108 108),Z3886,Z3886⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5539 u56 56) u120 120),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6430,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z3235 u64 64),Z7083,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4785 u90 90)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5725,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2401,(R Z6604 u98 98),Z2401,Z2401⟩,⟨Z3500,(R Z7262 u75 75),Z3500,Z3500⟩,(R Z4966 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4975 u78 78) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1182,Z5732,Z1182,Z1182⟩,⟨Z2415,(R Z6620 u98 98),Z2415,Z2415⟩,⟨Z3508,(R (R Z7287 u75 75) u108 108),Z3508,Z3508⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R Z5080 u84 84) u90 90),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R u87 Z1594 87),Z5984,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R Z2661 u123 123),Z6804,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3737,Z7517,Z3737,Z3737⟩⟩,⟨⟨Z606,(R Z5327 u90 90),Z606,Z606⟩,⟨Z1854,(R Z6212 u75 75),Z1854,Z1854⟩,⟨(R u121 Z2950 121),(R Z6915 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4059 u78 78) u90 90),(R Z7695 u28 28),(R (R Z4059 u78 78) u90 90),(R (R Z4059 u78 78) u90 90)⟩⟩,⟨⟨(R u91 (R u87 Z961 87) 91),(R Z5562 u117 117),(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6442,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3263 u123 123),(R Z7091 u108 108),(R Z3263 u123 123),(R Z3263 u123 123)⟩,(R Z4797 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4996 u78 78),Z35,Z35⟩,⟨(R u121 Z1279 121),(R (R Z5820 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2484,Z6680,Z2484,Z2484⟩,⟨Z3551,(R Z7356 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1659,Z6020,Z1659,Z1659⟩,⟨Z2695,(R Z6831 u98 98),Z2695,Z2695⟩,⟨Z3782,(R Z7568 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5355 u90 90),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6276,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z3071,(R Z6963 u98 98),Z3071,Z3071⟩,⟨(R (R (R Z4303 u56 56) u90 90) u120 120),Z7732,(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨Z1041,(R Z5583 u117 117),Z1041,Z1041⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6488,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3337,(R Z7131 u28 28),Z3337,Z3337⟩,(R (R Z4880 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1430 91),(R (R Z5844 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2542 121),Z6726,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R (R Z7419 u16 16) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u42 Z456 42),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1735,Z6068,Z1735,Z1735⟩,⟨Z2745,(R Z6862 u98 98),Z2745,Z2745⟩,⟨Z3823,(R Z7601 u108 108),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z821 1),(R Z5396 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1954,(R Z6342 u16 16),Z1954,Z1954⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7023 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R (R Z4721 u56 56) u120 120),(R Z7787 u108 108),(R (R Z4721 u56 56) u120 120),(R (R Z4721 u56 56) u120 120)⟩⟩,⟨⟨(R Z1097 u30 30),(R (R Z5635 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2310,Z6524,Z2310,Z2310⟩,⟨Z3385,(R Z7168 u108 108),Z3385,Z3385⟩,(R (R Z4910 u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u126 Z1530 126),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2612 u98 98),(R Z6764 u16 16),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3651,(R Z7474 u16 16),Z3651,Z3651⟩⟩,⟨⟨Z546,Z5287,Z546,Z546⟩,⟨Z1822,Z6136,Z1822,Z1822⟩,⟨(R (R Z2847 u23 23) u56 56),Z6889,(R (R Z2847 u23 23) u56 56),(R (R Z2847 u23 23) u56 56)⟩,⟨Z3873,(R Z7661 u98 98),Z3873,Z3873⟩⟩,⟨⟨Z887,(R Z5417 u90 90),Z887,Z887⟩,⟨(R u7 Z1996 7),Z6404,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3206 126),(R Z7070 u16 16),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R Z4751 u84 84),(R Z7845 u108 108),(R Z4751 u84 84),(R Z4751 u84 84)⟩⟩,⟨⟨Z1124,Z5687,Z1124,Z1124⟩,⟨(R u62 Z2356 62),(R Z6572 u98 98),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3445,(R Z7227 u75 75),Z3445,Z3445⟩,(R (R Z4939 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4979 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1203 u23 23),Z5737,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R Z2427 u43 43),Z6632,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3519,(R (R Z7303 u16 16) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z5087 u84 84) u90 90),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5992 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2668,(R Z6810 u98 98),Z2668,Z2668⟩,⟨Z3754,(R (R Z7523 u28 28) u98 98),Z3754,Z3754⟩⟩,⟨⟨Z621,(R Z5333 u90 90),Z621,Z621⟩,⟨(R Z1867 u98 98),(R Z6226 u75 75),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u121 Z2958 121),Z6926,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4097 u78 78),(R Z7706 u98 98),(R Z4097 u78 78),(R Z4097 u78 78)⟩⟩,⟨⟨Z976,(R (R Z5569 u56 56) u120 120),Z976,Z976⟩,⟨(R u121 Z2128 121),(R Z6456 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3302 126),Z7102,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4820⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5001 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5828 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2500,(R Z6698 u108 108),Z2500,Z2500⟩,⟨Z3568,Z7367,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z398 1),(R Z5167 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1698 65),Z6030,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6838,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3789,Z7582,Z3789,Z3789⟩⟩,⟨⟨(R u7 Z722 7),(R Z5361 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,(R Z6296 u16 16),Z1924,Z1924⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6969,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨Z4391,(R (R (R Z7744 u28 28) u98 98) u108 108),Z4391,Z4391⟩⟩,⟨⟨(R Z1049 u23 23),Z5591,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z6498,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨Z3353,Z7139,Z3353,Z3353⟩,(R (R Z4886 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5037 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1461,(R (R Z5850 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2567,(R Z6733 u16 16),Z2567,Z2567⟩,⟨Z3617,(R Z7439 u16 16),Z3617,Z3617⟩⟩,⟨⟨Z461,(R (R Z5204 u90 90) u117 117),Z461,Z461⟩,⟨(R Z1787 u43 43),Z6094,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2781 62),(R Z6870 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,Z7618,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z840 65),(R Z5401 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1973 u98 98),Z6354,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u62 Z3191 62),(R (R Z7038 u16 16) u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R Z4734 u78 78),(R Z7798 u98 98),(R Z4734 u78 78),(R Z4734 u78 78)⟩⟩,⟨⟨Z1104,(R (R Z5644 u56 56) u120 120),Z1104,Z1104⟩,⟨Z2319,Z6532,Z2319,Z2319⟩,⟨Z3422,(R Z7182 u75 75),Z3422,Z3422⟩,(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R Z5056 u78 78),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨Z1553,(R Z5923 u98 98),Z1553,Z1553⟩,⟨Z2623,(R Z6779 u16 16),Z2623,Z2623⟩,⟨Z3665,(R Z7488 u16 16),Z3665,Z3665⟩⟩,⟨⟨Z561,Z5292,Z561,Z561⟩,⟨Z1827,Z6160,Z1827,Z1827⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),(R Z6893 u98 98),(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩,⟨Z3877,Z7673,Z3877,Z3877⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5519,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2052,Z6416,Z2052,Z2052⟩,⟨(R u126 Z3210 126),(R (R Z7074 u16 16) u98 98),(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R (R (R Z4765 u56 56) u84 84) u120 120)⟩,⟨⟨Z1128,Z5692,Z1128,Z1128⟩,⟨(R u62 Z2364 62),Z6584,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,(R Z7242 u75 75),Z3452,Z3452⟩,(R (R Z4945 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4985 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1210 87),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u107 Z2439 107),Z6644,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3525,(R Z7322 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5111 u84 84) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1640,Z6002,Z1640,Z1640⟩,⟨Z2676,Z6817,Z2676,Z2676⟩,⟨Z3760,(R Z7529 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R Z5339 u90 90),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1879,Z6244,Z1879,Z1879⟩,⟨(R u121 Z2962 121),(R Z6937 u16 16),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4123 u84 84),Z7718,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨Z983,(R (R Z5574 u56 56) u120 120),Z983,Z983⟩,⟨(R u42 Z2147 42),Z6468,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3318,Z7113,Z3318,Z3318⟩,(R (R Z4835 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5007 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1369 91),(R Z5833 u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2505 u108 108),Z6710,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3591,Z7386,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z430 65),(R Z5172 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1704 65),Z6046,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2722,(R (R Z6844 u28 28) u108 108),Z2722,Z2722⟩,⟨Z3803,(R Z7590 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u79 79),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R (R Z805 u72 72) u78 78) u79 79),(R (R (R Z805 u72 72) u78 78) u79 79)⟩,⟨Z1930,(R Z6308 u16 16),Z1930,Z1930⟩,⟨(R (R Z3120 u108 108) u123 123),Z6990,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩,⟨(R (R Z4543 u56 56) u120 120),(R (R Z7755 u28 28) u108 108),(R (R Z4543 u56 56) u120 120),(R (R Z4543 u56 56) u120 120)⟩⟩,⟨⟨Z1076,Z5601,Z1076,Z1076⟩,⟨(R u42 Z2256 42),Z6506,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3372,(R (R Z7148 u98 98) u108 108),Z3372,Z3372⟩,(R (R Z4895 u56 56) u120 120)⟩⟩,⟨⟨⟨Z160,(R Z5041 u78 78),Z160,Z160⟩,⟨(R Z1471 u30 30),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2582 u58 58),Z6742,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3633,(R (R (R Z7449 u16 16) u28 28) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5231 u117 117),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1791 u43 43),(R Z6112 u16 16),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2795 u56 56),(R Z6879 u108 108),(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3859,(R Z7629 u108 108),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z853 65),(R Z5407 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),(R Z6364 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3198 126),(R (R Z7049 u75 75) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4740 u78 78),(R (R Z7808 u98 98) u108 108),(R Z4740 u78 78),(R Z4740 u78 78)⟩⟩,⟨⟨Z1110,(R (R Z5650 u56 56) u120 120),Z1110,Z1110⟩,⟨Z2336,(R Z6546 u28 28),Z2336,Z2336⟩,⟨Z3428,(R (R (R Z7192 u16 16) u28 28) u75 75),Z3428,Z3428⟩,(R Z4923 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5066 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1574 u23 23) u27 27),Z5960,(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨Z2637,(R (R Z6789 u16 16) u108 108),Z2637,Z2637⟩,⟨Z3691,(R Z7497 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z584,Z5301,Z584,Z584⟩,⟨Z1833,(R Z6172 u75 75),Z1833,Z1833⟩,⟨(R u57 Z2941 57),(R Z6897 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3881,(R Z7678 u108 108),Z3881,Z3881⟩⟩,⟨⟨Z917,Z5535,Z917,Z917⟩,⟨Z2067,Z6424,Z2067,Z2067⟩,⟨(R Z3232 u64 64),(R (R Z7078 u16 16) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4778⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5705 u56 56) u120 120),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u126 Z2377 126),Z6594,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3458,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3458,Z3458⟩,(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4989 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1245 57),Z5752,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2475 u64 64),Z6664,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3545,(R Z7339 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z337 7),(R Z5120 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1654,Z6010,Z1654,Z1654⟩,⟨Z2686,Z6824,Z2686,Z2686⟩,⟨Z3775,(R Z7553 u108 108),Z3775,Z3775⟩⟩,⟨⟨Z657,(R Z5345 u90 90),Z657,Z657⟩,⟨Z1894,Z6260,Z1894,Z1894⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6953,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4259 u90 90),(R Z7723 u108 108),(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩,⟨⟨(R Z994 u28 28),Z5579,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R u42 Z2159 42) u58 58),(R Z6478 u108 108),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨Z3323,Z7122,Z3323,Z3323⟩,(R (R Z4846 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5011 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),Z5837,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨(R u57 Z2512 57),Z6719,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3608,(R Z7405 u16 16),Z3608,Z3608⟩⟩,⟨⟨Z446,(R (R Z5183 u84 84) u117 117),Z446,Z446⟩,⟨(R u42 Z1723 42),Z6054,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2735,(R Z6856 u98 98),Z2735,Z2735⟩,⟨Z3813,(R Z7594 u28 28),Z3813,Z3813⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R Z5392 u90 90),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1937,(R Z6328 u16 16),Z1937,Z1937⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R (R Z4663 u56 56) u120 120),(R (R Z7763 u28 28) u108 108),(R (R Z4663 u56 56) u120 120),(R (R Z4663 u56 56) u120 120)⟩⟩,⟨⟨Z1088,Z5630,Z1088,Z1088⟩,⟨Z2260,Z6514,Z2260,Z2260⟩,⟨Z3378,Z7161,Z3378,Z3378⟩,(R (R Z4904 u78 78) u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5045 u78 78),Z164,Z164⟩,⟨Z1495,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1495,Z1495⟩,⟨(R Z2607 u98 98),(R (R Z6749 u16 16) u75 75),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3644,(R (R (R Z7464 u16 16) u98 98) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5255 u56 56) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6126,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2825,Z6885,Z2825,Z2825⟩,⟨Z3863,Z7638,Z3863,Z3863⟩⟩,⟨⟨Z877,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z877,Z877⟩,⟨(R u7 Z1990 7),Z6378,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3202 126),(R Z7064 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨(R (R Z4747 u78 78) u117 117),(R Z7829 u108 108),(R (R Z4747 u78 78) u117 117),(R (R Z4747 u78 78) u117 117)⟩⟩,⟨⟨Z1118,Z5680,Z1118,Z1118⟩,⟨Z2346,(R Z6562 u28 28),Z2346,Z2346⟩,⟨Z3437,(R Z7209 u75 75),Z3437,Z3437⟩,(R (R (R Z4934 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z269,(R Z5071 u84 84),Z269,Z269⟩,⟨(R u91 Z1586 91),Z5974,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,(R Z6796 u28 28),Z2649,Z2649⟩,⟨Z3713,Z7506,Z3713,Z3713⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z5309 u117 117),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1838,(R Z6188 u75 75),Z1838,Z1838⟩,⟨(R u57 Z2945 57),(R (R Z6902 u16 16) u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3975 u78 78),(R Z7688 u28 28),(R Z3975 u78 78),(R Z3975 u78 78)⟩⟩,⟨⟨(R (R Z942 u23 23) u27 27),Z5540,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6432,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3257,Z7084,Z3257,Z3257⟩,(R Z4791 u90 90)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5727,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2403,(R Z6608 u98 98),Z2403,Z2403⟩,⟨Z3501,(R (R Z7266 u75 75) u98 98),Z3501,Z3501⟩,(R Z4968 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1193,(R Z5734 u117 117),Z1193,Z1193⟩,⟨Z2417,(R Z6622 u98 98),Z2417,Z2417⟩,⟨Z3509,(R (R Z7288 u75 75) u108 108),Z3509,Z3509⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R (R Z5081 u84 84) u90 90),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R u91 (R u87 Z1597 87) 91),Z5986,(R u91 (R u87 Z1597 87) 91),(R u91 (R u87 Z1597 87) 91)⟩,⟨(R Z2663 u123 123),Z6805,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3739,(R Z7518 u108 108),Z3739,Z3739⟩⟩,⟨⟨Z609,(R Z5328 u90 90),Z609,Z609⟩,⟨Z1863,(R Z6216 u75 75),Z1863,Z1863⟩,⟨(R u121 Z2951 121),(R Z6916 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4067 u78 78),(R Z7696 u28 28),(R Z4067 u78 78),(R Z4067 u78 78)⟩⟩,⟨⟨Z971,(R (R Z5563 u56 56) u120 120),Z971,Z971⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6448,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3291 126),Z7096,(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4798 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4997 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1280 121),Z5821,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2489,Z6682,Z2489,Z2489⟩,⟨Z3563,(R (R Z7358 u28 28) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z387,(R Z5146 u84 84),Z387,Z387⟩,⟨(R u1 Z1663 1),Z6022,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2700,Z6833,Z2700,Z2700⟩,⟨Z3783,Z7572,Z3783,Z3783⟩⟩,⟨⟨(R u7 Z716 7),(R Z5356 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6280 u108 108),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z3079,Z6965,Z3079,Z3079⟩,⟨(R Z4309 u90 90),(R Z7735 u28 28),(R Z4309 u90 90),(R Z4309 u90 90)⟩⟩,⟨⟨(R Z1044 u23 23),(R (R Z5584 u56 56) u120 120),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z6492,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨Z3341,(R Z7132 u28 28),Z3341,Z3341⟩,Z4882⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z5034 u78 78),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1439,Z5846,Z1439,Z1439⟩,⟨(R u121 Z2547 121),(R Z6727 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,(R Z7428 u16 16),Z3614,Z3614⟩⟩,⟨⟨(R u42 Z458 42),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u42 Z458 42),(R u42 Z458 42)⟩,⟨Z1765,Z6076,Z1765,Z1765⟩,⟨Z2772,Z6864,Z2772,Z2772⟩,⟨Z3824,(R Z7606 u98 98),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z823 1),(R Z5397 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1966,(R Z6344 u16 16),Z1966,Z1966⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7025,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R (R Z4723 u56 56) u120 120),(R Z7791 u108 108),(R (R Z4723 u56 56) u120 120),(R (R Z4723 u56 56) u120 120)⟩⟩,⟨⟨(R Z1098 u30 30),Z5636,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2313,Z6526,Z2313,Z2313⟩,⟨Z3386,(R Z7169 u108 108),Z3386,Z3386⟩,(R (R Z4914 u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z5053 u78 78) u117 117),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u126 Z1535 126),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2613,Z6773,Z2613,Z2613⟩,⟨Z3653,(R (R Z7475 u16 16) u108 108),Z3653,Z3653⟩⟩,⟨⟨Z548,(R Z5288 u117 117),Z548,Z548⟩,⟨Z1823,(R Z6138 u98 98),Z1823,Z1823⟩,⟨(R (R Z2848 u23 23) u56 56),Z6890,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3874,(R Z7662 u98 98),Z3874,Z3874⟩⟩,⟨⟨Z897,Z5509,Z897,Z897⟩,⟨(R u7 Z1997 7),Z6406,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3207 126),(R Z7071 u16 16),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R (R Z4752 u84 84) u90 90),(R Z7850 u108 108),(R (R Z4752 u84 84) u90 90),(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨Z1125,(R Z5689 u117 117),Z1125,Z1125⟩,⟨(R u62 Z2358 62),Z6576,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3446,(R Z7232 u75 75),Z3446,Z3446⟩,(R (R Z4940 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4980 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R Z5740 u56 56) u120 120),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u107 Z2428 107),Z6636,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3521,(R Z7306 u16 16),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z302 7),(R Z5107 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5996,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2670,Z6812,Z2670,Z2670⟩,⟨Z3756,(R Z7525 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z625,(R (R Z5336 u90 90) u117 117),Z625,Z625⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6232 u75 75),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2959 121),(R Z6928 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4111 u56 56) u78 78) u120 120),(R Z7707 u98 98),(R (R (R Z4111 u56 56) u78 78) u120 120),(R (R (R Z4111 u56 56) u78 78) u120 120)⟩⟩,⟨⟨Z977,Z5570,Z977,Z977⟩,⟨(R u42 Z2138 42),Z6460,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u126 Z3303 126),Z7105,(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4822 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5004 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5829 u56 56) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2501 u108 108),(R Z6700 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3569,Z7377,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5168 u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1700 65),Z6031,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6840 u28 28) u98 98),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3799,(R Z7584 u108 108),Z3799,Z3799⟩⟩,⟨⟨(R u7 Z723 7),(R Z5362 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1925,(R Z6300 u16 16),Z1925,Z1925⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6976,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4411 u56 56) u120 120),(R (R Z7747 u28 28) u98 98),(R (R Z4411 u56 56) u120 120),(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨(R u87 Z1051 87),(R (R Z5595 u56 56) u120 120),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u42 Z2253 42),Z6500,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3355,(R Z7141 u108 108),Z3355,Z3355⟩,Z4887⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5038 u78 78) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1464,(R (R Z5851 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2576,Z6735,Z2576,Z2576⟩,⟨Z3618,(R (R Z7440 u16 16) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1788,Z6100,Z1788,Z1788⟩,⟨(R u62 Z2789 62),Z6873,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3835,(R Z7619 u108 108),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z843 65),(R Z5402 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1974,Z6356,Z1974,Z1974⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z7043 u28 28) u75 75),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨(R (R Z4735 u78 78) u90 90),(R (R Z7799 u98 98) u108 108),(R (R Z4735 u78 78) u90 90),(R (R Z4735 u78 78) u90 90)⟩⟩,⟨⟨Z1105,Z5645,Z1105,Z1105⟩,⟨Z2320,(R Z6536 u28 28),Z2320,Z2320⟩,⟨Z3424,(R (R Z7184 u75 75) u108 108),Z3424,Z3424⟩,(R (R Z4919 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5057 u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1556,Z5954,Z1556,Z1556⟩,⟨Z2632,(R Z6781 u16 16),Z2632,Z2632⟩,⟨Z3668,Z7490,Z3668,Z3668⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5295 u56 56) u120 120),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1829,Z6162,Z1829,Z1829⟩,⟨(R u57 Z2938 57),Z6894,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3878,(R Z7674 u108 108),Z3878,Z3878⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5524,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2053 u56 56),(R Z6418 u98 98),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3211,(R Z7075 u16 16),Z3211,Z3211⟩,(R Z4768 u90 90)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5695 u56 56) u120 120),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u62 (R u42 Z2365 42) 62),(R Z6586 u108 108),(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,⟨Z3454,(R (R Z7244 u75 75) u108 108),Z3454,Z3454⟩,(R (R Z4946 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4986 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5749 u117 117),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6652,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3530,Z7326,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1643,Z6004,Z1643,Z1643⟩,⟨Z2680,Z6818,Z2680,Z2680⟩,⟨Z3762,Z7533,Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R Z5340 u90 90),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1885,Z6248,Z1885,Z1885⟩,⟨(R u121 Z2963 121),(R Z6940 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4171 u84 84),(R Z7719 u108 108),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩,⟨⟨Z986,Z5576,Z986,Z986⟩,⟨(R u42 Z2149 42),Z6470,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3319,(R Z7114 u108 108),Z3319,Z3319⟩,Z4842⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5008 u78 78) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1372 91),(R Z5834 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2506 u108 108),Z6713,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3593,(R Z7388 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1706 u98 98),Z6048,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2723,(R Z6846 u28 28),Z2723,Z2723⟩,⟨Z3805,(R Z7591 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u79 79),(R Z5371 u90 90),(R (R (R Z806 u72 72) u78 78) u79 79),(R (R (R Z806 u72 72) u78 78) u79 79)⟩,⟨Z1931,(R Z6316 u16 16),Z1931,Z1931⟩,⟨(R (R Z3121 u108 108) u123 123),Z6991,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩,⟨Z4623,(R Z7757 u28 28),Z4623,Z4623⟩⟩,⟨⟨Z1077,Z5606,Z1077,Z1077⟩,⟨(R u42 Z2257 42),Z6508,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3373,Z7153,Z3373,Z3373⟩,(R (R (R Z4898 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨Z161,(R Z5042 u78 78),Z161,Z161⟩,⟨(R Z1472 u30 30),(R Z5859 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2584 u58 58),Z6743,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3635,(R Z7455 u16 16),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z5233,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u107 Z1793 107),Z6114,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 Z2815 126),(R Z6880 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3860,Z7632,Z3860,Z3860⟩⟩,⟨⟨Z859,(R (R (R Z5409 u56 56) u90 90) u120 120),Z859,Z859⟩,⟨(R u7 Z1984 7),Z6368,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3199 126),(R Z7051 u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4743 u78 78),(R Z7811 u98 98),(R Z4743 u78 78),(R Z4743 u78 78)⟩⟩,⟨⟨Z1113,(R (R Z5651 u56 56) u120 120),Z1113,Z1113⟩,⟨Z2342,(R Z6550 u28 28),Z2342,Z2342⟩,⟨Z3430,(R (R (R Z7194 u16 16) u75 75) u98 98),Z3430,Z3430⟩,(R Z4926 u78 78)⟩⟩,⟨⟨⟨Z247,(R Z5068 u84 84),Z247,Z247⟩,⟨(R (R Z1579 u23 23) u27 27),(R Z5964 u75 75),(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨Z2642,(R Z6792 u16 16),Z2642,Z2642⟩,⟨Z3696,Z7499,Z3696,Z3696⟩⟩,⟨⟨Z586,(R (R Z5304 u56 56) u120 120),Z586,Z586⟩,⟨Z1834,(R (R Z6176 u16 16) u75 75),Z1834,Z1834⟩,⟨(R u57 Z2942 57),Z6898,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3882,(R Z7682 u108 108),Z3882,Z3882⟩⟩,⟨⟨Z921,Z5537,Z921,Z921⟩,⟨(R (R Z2077 u103 103) u120 120),Z6426,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z3233 u64 64),(R Z7080 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4781 u56 56) u120 120)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5706 u56 56) u120 120),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u126 Z2382 126),Z6600,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3491,(R Z7259 u75 75),Z3491,Z3491⟩,(R (R Z4950 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4990 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5817,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6666,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3546,(R Z7343 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1655,Z6012,Z1655,Z1655⟩,⟨(R Z2689 u56 56),(R Z6825 u108 108),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3776,(R Z7561 u108 108),Z3776,Z3776⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1895,(R Z6264 u98 98),Z1895,Z1895⟩,⟨(R u57 Z3019 57),Z6954,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4263 u90 90),(R Z7727 u108 108),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩,⟨⟨(R Z996 u28 28),Z5580,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R u42 Z2161 42) u58 58),(R Z6480 u108 108),(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨Z3325,Z7123,Z3325,Z3325⟩,Z4847⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5029 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z5839 u117 117),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨(R u57 Z2518 57),Z6720,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,(R (R Z7407 u16 16) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u42 Z450 42),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u42 Z1726 42),Z6056,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2740,(R Z6857 u98 98),Z2740,Z2740⟩,⟨Z3816,(R Z7595 u28 28),Z3816,Z3816⟩⟩,⟨⟨Z811,(R (R Z5393 u90 90) u117 117),Z811,Z811⟩,⟨Z1940,(R Z6332 u16 16),Z1940,Z1940⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6997 u28 28) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R (R Z4683 u56 56) u120 120),(R (R Z7765 u28 28) u108 108),(R (R Z4683 u56 56) u120 120),(R (R Z4683 u56 56) u120 120)⟩⟩,⟨⟨Z1089,Z5631,Z1089,Z1089⟩,⟨Z2261,Z6516,Z2261,Z2261⟩,⟨Z3380,(R Z7163 u108 108),Z3380,Z3380⟩,(R (R (R Z4905 u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨Z165,(R Z5046 u78 78),Z165,Z165⟩,⟨Z1496,(R (R Z5866 u56 56) u120 120),Z1496,Z1496⟩,⟨Z2608,(R Z6752 u75 75),Z2608,Z2608⟩,⟨Z3645,(R (R Z7467 u16 16) u98 98),Z3645,Z3645⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z5257,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1818,Z6127,Z1818,Z1818⟩,⟨Z2836,(R Z6886 u16 16),Z2836,Z2836⟩,⟨Z3864,(R Z7639 u108 108),Z3864,Z3864⟩⟩,⟨⟨Z879,(R (R Z5414 u90 90) u117 117),Z879,Z879⟩,⟨(R u7 Z1992 7),(R Z6386 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3203 126),Z7066,(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R (R (R Z4748 u56 56) u78 78) u120 120),(R Z7837 u108 108),(R (R (R Z4748 u56 56) u78 78) u120 120),(R (R (R Z4748 u56 56) u78 78) u120 120)⟩⟩,⟨⟨Z1119,(R Z5683 u117 117),Z1119,Z1119⟩,⟨Z2348,(R Z6564 u28 28),Z2348,Z2348⟩,⟨Z3439,(R (R Z7211 u75 75) u108 108),Z3439,Z3439⟩,(R Z4935 u78 78)⟩⟩,⟨⟨⟨Z270,(R Z5072 u84 84),Z270,Z270⟩,⟨(R u87 Z1588 87),Z5976,(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2655,(R Z6798 u98 98),Z2655,Z2655⟩,⟨Z3715,(R Z7512 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z5310 u56 56) u120 120),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1844,(R Z6190 u75 75),Z1844,Z1844⟩,⟨(R u57 Z2946 57),(R Z6904 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3995,(R (R Z7689 u28 28) u98 98),Z3995,Z3995⟩⟩,⟨⟨(R (R Z943 u23 23) u27 27),Z5541,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨Z2083,(R Z6434 u108 108),Z2083,Z2083⟩,⟨(R Z3258 u123 123),(R Z7085 u28 28),(R Z3258 u123 123),(R Z3258 u123 123)⟩,(R Z4793 u90 90)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5729 u56 56) u120 120),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2404,(R Z6612 u98 98),Z2404,Z2404⟩,⟨Z3503,(R Z7272 u75 75),Z3503,Z3503⟩,(R Z4971 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28551 ok28551)
