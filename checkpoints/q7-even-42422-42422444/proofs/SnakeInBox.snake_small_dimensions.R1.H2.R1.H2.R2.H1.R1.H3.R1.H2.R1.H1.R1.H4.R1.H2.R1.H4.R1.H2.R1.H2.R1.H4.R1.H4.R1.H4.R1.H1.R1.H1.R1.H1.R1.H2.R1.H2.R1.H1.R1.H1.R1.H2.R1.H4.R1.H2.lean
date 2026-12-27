import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s36893 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 127555697704992) (lf 57349)) (node (lf 6509830173) (lf 136347495333928) (lf 6509830173) (lf 6509830173)) (node (lf 5033746499) (lf 134701180977188) (lf 5033746499) (lf 5033746499)) (node (lf 6510338079) (lf 7453232280287582666764) (lf 6510338079) (lf 6510338079))) (node (node (lf 900799099506311300) (lf 126453166161960) (lf 828755801064947750) (lf 900799099506311300)) (node (lf 10994520702000933650442) (lf 9150449846254446313516) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57730333745221) (lf 828739306377019400) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076843046387410583718) (lf 81369766297620) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 1116994970222805003) (lf 1044939579503476798) (lf 5435957261)) (node (lf 35737416605737) (lf 8043645207327418089526) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854109071898132620) (lf 828752500516749320) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 64877763379250) (lf 882787994900365334) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 32437539397651) (lf 7822194192156302082076) (lf 1044957166320730200) (lf 32437539397651)) (node (lf 34088820293674) (lf 1103463281693196296) (lf 34088820293674) (lf 34088820293674)) (node (lf 117112149942421) (lf 8781559980984648679432) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 7453232287984164061210) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1138823) (lf 3219847) (lf 111056580591648) (lf 1138823)) (node (lf 12013854883) (lf 1035930175722176552) (lf 12013854883) (lf 12013854883)) (node (lf 5704851525) (lf 1103492970789290026) (lf 5704851525) (lf 5704851525)) (node (lf 53332622835744) (lf 909828289194442764) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 42334217805837) (lf 981879282806915083) (lf 1071957877524906022) (lf 42334217805837)) (node (lf 216197523944275980) (lf 900819985864507444) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 128107132035269) (lf 7010429355525432049672) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032745) (lf 828753600833699860) (lf 8121032745) (lf 8121032745))) (node (node (lf 1812127763) (lf 1008916274136809483) (lf 127555697705048) (lf 1812127763)) (node (lf 3959857203) (lf 7822284280641524072506) (lf 3959857203) (lf 3959857203)) (node (lf 14966989007) (lf 7674593206973476683784) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 7453232285785140805654) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 7822239228152575868956) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107357) (lf 1103463281961631756) (lf 12685107357) (lf 12685107357)) (node (lf 135254830104726) (lf 828743704692031500) (lf 135254830104726) (lf 135254830104726)) (node (lf 3244303) (lf 8560172040397571784730) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 954848891969896476) (lf 747687704002871332) (lf 1409392645)) (node (lf 11544076420) (lf 981896874993221672) (lf 11544076420) (lf 11544076420)) (node (lf 1630279) (lf 134705745166440) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 675621310113693716) (lf 1859747) (lf 1859747))) (node (node (lf 7526974222789667537028) (lf 116557292929076) (lf 909828291207708714) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 954868679756480564) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175256455500754599946) (lf 7305586267904576503816) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15235375275) (lf 909828289731313684) (lf 15235375275) (lf 15235375275))) (node (node (lf 5704687637) (lf 1035944471588290644) (lf 8191291221909447508030) (lf 5704687637)) (node (lf 531458844581576742) (lf 8486511182484352008250) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 114912858317001) (lf 792708307113869320) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303956299961) (lf 855766398478565398) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 86322065875085) (lf 7822338307344378200092) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 134702523645972) (lf 106115691372719) (lf 106115691372719)) (node (lf 52232909840411) (lf 6125012663782550487052) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 936838887815544864) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 9328558120) (lf 882806693040783396) (lf 1105927)) (node (lf 22542605918217) (lf 864785690750517292) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 1103509465611436106) (lf 15503843527) (lf 15503843527)) (node (lf 135805726957799) (lf 7231817312605183361044) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433745) (lf 981884780365135883) (lf 7674728336952530599984) (lf 1433745)) (node (lf 4228243495) (lf 1035944469373550644) (lf 4228243495) (lf 4228243495)) (node (lf 43985633099788) (lf 738665108095631368) (lf 43985633099788) (lf 43985633099788)) (node (lf 16040911023) (lf 8191264177221939052564) (lf 16040911023) (lf 16040911023))) (node (node (lf 819742003734659206) (lf 1117019159478976523) (lf 909835982286176326) (lf 819742003734659206)) (node (lf 135801968320663) (lf 9150539933640156676168) (lf 135801968320663) (lf 135801968320663)) (node (lf 1745107) (lf 8560145008904202862600) (lf 1745107) (lf 1745107)) (node (lf 1810621) (lf 738675003700281370) (lf 1810621) (lf 1810621))) (node (node (lf 6375612447) (lf 900814488306286632) (lf 6375612447) (lf 6375612447)) (node (lf 4362469408) (lf 1103509462390210586) (lf 4362469408) (lf 4362469408)) (node (lf 999920078253801626) (lf 855760899175350284) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309873) (lf 909820588183601184) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548869) (lf 3211601) (lf 104459510726688) (lf 548869)) (node (lf 53330676293649) (lf 918834384642424872) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235326147) (lf 1103478676869480486) (lf 15235326147) (lf 15235326147)) (node (lf 15101321423) (lf 7010528436916257636364) (lf 15101321423) (lf 15101321423))) (node (node (lf 1138699) (lf 136348770959400) (lf 7453277330577507614758) (lf 1138699)) (node (lf 11611234467) (lf 9150503889449974857772) (lf 11611234467) (lf 11611234467)) (node (lf 48933703852041) (lf 7453115184498247565320) (lf 48933703852041) (lf 48933703852041)) (node (lf 860263) (lf 6125057704176870785044) (lf 860263) (lf 860263))) (node (node (lf 3288604689) (lf 918839882200645643) (lf 936856486981271620) (lf 3288604689)) (node (lf 4362477585) (lf 8265042165009354391606) (lf 4362477585) (lf 4362477585)) (node (lf 5436465227) (lf 7453223270889304653832) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 82469277925398) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707987) (lf 819740897712701468) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399648923) (lf 1103473177297993736) (lf 103916399648923) (lf 103916399648923)) (node (lf 1098995421161226388) (lf 8781587002582412951560) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211529) (lf 7674611231267590848538) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 85771235426332) (lf 114355115524128) (lf 1204363)) (node (lf 8338730055520019054755) (lf 954868679756480552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853827) (lf 1103489672657010736) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214564942032) (lf 7231979437793722482700) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81000834017453136398098442) (lf 1035922479140667403) (lf 891803991590617126) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 1035927976698888244) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747652) (lf 7674512142180183867400) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16644907238) (lf 7453232284685629177876) (lf 16644907238) (lf 16644907238))) (node (node (lf 14161191059) (lf 981896874993221643) (lf 7305793463174249873470) (lf 14161191059)) (node (lf 12550856883) (lf 9150449853951027707962) (lf 12550856883) (lf 12550856883)) (node (lf 16040714443) (lf 8781397851398063046664) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 7305703369191469744150) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618171440365453450) (lf 9150404801462079504412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864795044787617948) (lf 134702523580428) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332287332425) (lf 7453151215494289850380) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 909811793030365210) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630814725) (lf 981870490002604060) (lf 828755800930730020) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 981901273039798312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027628456416746422278) (lf 1103509464806129726) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 6577225764) (lf 828744804740546580) (lf 6577225764) (lf 6577225764))) (node (node (lf 139275) (lf 123154631229492) (lf 7453340383171314171946) (lf 139275)) (node (lf 8707655931444491223180) (lf 1116998268757737524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980291) (lf 8191029983444245594120) (lf 13758980291) (lf 13758980291)) (node (lf 129757540335786) (lf 1044936278552674324) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 85771907383428) (lf 1117009265149542484) (lf 891820484265033796) (lf 85771907383428)) (node (lf 101717107957911) (lf 9150485886046581620800) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912724066449) (lf 891813890416492552) (lf 114912724066449) (lf 114912724066449)) (node (lf 9445854497302812360888) (lf 8560172038198548529174) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386137229) (lf 8265096193911231774748) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084410014100092207262) (lf 1103492969312894996) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 51683154018330) (lf 7231817308207136849932) (lf 51683154018330) (lf 51683154018330)) (node (lf 3260711) (lf 1071946878649925664) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 109955994943495) (lf 999900283352629284) (lf 581639)) (node (lf 57727112241161) (lf 1008900880973856812) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 134705744511064) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805324288167) (lf 693635712381304852) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695883) (lf 1035927978913873974) (lf 8191246178216592326704) (lf 1695883)) (node (lf 11879702695) (lf 1117012562409111604) (lf 11879702695) (lf 11879702695)) (node (lf 121510062301387) (lf 855758700152094728) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449747505) (lf 8191291198819703324692) (lf 7449747505) (lf 7449747505))) (node (node (lf 2214780937) (lf 819740897712603164) (lf 999907975236354118) (lf 2214780937)) (node (lf 9076626847213796245654) (lf 9150539935839179931724) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794259) (lf 882780299661443080) (lf 1794259) (lf 1794259)) (node (lf 7919747134) (lf 855768595756744730) (lf 7919747134) (lf 7919747134))) (node (node (lf 4228112407) (lf 1008900880973791272) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744825) (lf 16443179040) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832853205) (lf 936825693675978764) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 909823886718533664) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 909834881834975264) (lf 286739)) (node (lf 2885984291) (lf 1035927976698888232) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 1103492970520854566) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708908190) (lf 8191120057635816423436) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 614411) (lf 819749699509993516) (lf 855785095410728998) (lf 614411)) (node (lf 6862972516324592599178) (lf 9150539918246993887276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 3837283095438648967176) (lf 5534689829625983565832) (lf 3837283095438648967176) (lf 3837283095438648967176)) (node (lf 8121032807) (lf 7010501419716539875348) (lf 8121032807) (lf 8121032807))) (node (node (lf 11879456909) (lf 1008911876090232843) (lf 108863999901766) (lf 11879456909)) (node (lf 864788446912544912) (lf 8265096208204882935862) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5302214727) (lf 8560027915313891016712) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 6493992586751244533782) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897410068490) (lf 918820090991247388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 1103486371437723656) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967005335) (lf 8560289124092278980616) (lf 14967005335) (lf 14967005335)) (node (lf 3178765) (lf 7674638252865355120666) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 85770967089180) (lf 127550328864800) (lf 1597587)) (node (lf 3557105701) (lf 1116998268757737512) (lf 3557105701) (lf 3557105701)) (node (lf 117111478853765) (lf 134701986283568) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589652176) (lf 882782498684698636) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 95118293082253) (lf 1116987274916986924) (lf 999890383050309670) (lf 95118293082253)) (node (lf 103915460059301) (lf 918836583665713204) (lf 103915460059301) (lf 103915460059301)) (node (lf 1044949476249747592) (lf 5682272789415183171592) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960227) (lf 7453250299084138692628) (lf 16040960227) (lf 16040960227))) (node (node (lf 12013756563) (lf 1035940071326973963) (lf 8560172060188781084734) (lf 12013756563)) (node (lf 12550824083) (lf 9150485882748046737466) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 7453250292487068925960) (lf 1712209) (lf 1712209)) (node (lf 2023655) (lf 855785094336987158) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236557) (lf 8264979100320919928860) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592311) (lf 134699570364428) (lf 4362592311) (lf 4362592311)) (node (lf 5973385289) (lf 8559955859918876213260) (lf 5973385289) (lf 5973385289)) (node (lf 3244315) (lf 8560226083593100328986) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 1116978478555529244) (lf 828759099465662500) (lf 13221568645)) (node (lf 127005875298467) (lf 1008926169741606952) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736546106338197510) (lf 1103509465208782916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616103) (lf 8191029990041315360788) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385035) (lf 136347495333895) (lf 882806693846089776) (lf 385035)) (node (lf 1433647) (lf 1008916274136809524) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 6125012661583527231496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 7453367392674450538516) (lf 15906480301) (lf 15906480301))) (node (node (lf 954848892909928580) (lf 1117012563415990362) (lf 909834882774548548) (lf 954848892909928580)) (node (lf 101717107859607) (lf 9150539929242110165056) (lf 101717107859607) (lf 101717107859607)) (node (lf 8265082710607389065360) (lf 999900281473581064) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105581) (lf 909809594007109654) (lf 2105581) (lf 2105581))) (node (node (lf 990895282651873428) (lf 9150566931048665137180) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864796144030826654) (lf 1103512760522489876) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 121510733439131) (lf 693631314334793740) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195179) (lf 891803990382395424) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1630343) (lf 116557292929064) (lf 7674728330355460833316) (lf 1630343)) (node (lf 57727649128457) (lf 8043600165833586163756) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874311) (lf 5460866824533992112136) (lf 57729796874311) (lf 57729796874311)) (node (lf 127008828350631) (lf 765693303332274196) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433759) (lf 864793392365174842) (lf 936845485422542896) (lf 1433759)) (node (lf 12819226795) (lf 7084387493895012302902) (lf 12819226795) (lf 12819226795)) (node (lf 112713566560397) (lf 936823494652723208) (lf 112713566560397) (lf 112713566560397)) (node (lf 7382630448) (lf 6272586621870053474326) (lf 7382630448) (lf 7382630448))) (node (node (lf 5972959253) (lf 918820090991149084) (lf 999910174259609674) (lf 5972959253)) (node (lf 12886417590) (lf 9150566961834990714964) (lf 12886417590) (lf 12886417590)) (node (lf 14698569875) (lf 7674737322161552801800) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 936833390257373210) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819095707) (lf 102258474123304) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305118384) (lf 134705744511008) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305037) (lf 828752500785184780) (lf 15101305037) (lf 15101305037)) (node (lf 3342661) (lf 1071953475719790624) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 909835981346619424) (lf 1138821)) (node (lf 11476967587) (lf 918836583665713192) (lf 11476967587) (lf 11476967587)) (node (lf 42336097181763) (lf 1103512761730449446) (lf 42336097181763) (lf 42336097181763)) (node (lf 53332689952801) (lf 7674638245168773726220) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1663115) (lf 900814492802809900) (lf 936849888703545382) (lf 1663115)) (node (lf 24741897609229) (lf 9150593961442522431532) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 6124985639985762959368) (lf 110514274869385) (lf 110514274869385)) (node (lf 860201) (lf 7674584206371291693076) (lf 860201) (lf 860201))) (node (node (lf 14027202705) (lf 1116998269764829248) (lf 111063023157322) (lf 14027202705)) (node (lf 105564995960976) (lf 8486511180285328752694) (lf 105564995960976) (lf 105564995960976)) (node (lf 7449731143) (lf 7010510420318724866056) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 738672808166719510) (lf 2040053) (lf 2040053))) (node (node (lf 102814874558611) (lf 1035913683047710748) (lf 102814874558611) (lf 102814874558611)) (node (lf 846779546229620890) (lf 1103496267042521096) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16577716375) (lf 6051198665889813790732) (lf 16577716375) (lf 16577716375)) (node (lf 3293453) (lf 101165405241370) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 837755301926486044) (lf 828753601907441700) (lf 872488965)) (node (lf 11544076450) (lf 1008916274136809512) (lf 11544076450) (lf 11544076450)) (node (lf 918844288368394372) (lf 134703329247300) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 8191264172823892541452) (lf 1892579) (lf 1892579))) (node (node (lf 112710479093893) (lf 105557411659787) (lf 828759099868315690) (lf 112710479093893)) (node (lf 130303739125901) (lf 1035930175722176564) (lf 130303739125901) (lf 130303739125901)) (node (lf 50032947060803) (lf 6493929528659879837704) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906463915) (lf 7674638249566820237332) (lf 15906463915) (lf 15906463915))) (node (node (lf 1946329107) (lf 981901276059746388) (lf 909831584239665214) (lf 1946329107)) (node (lf 29140413874196) (lf 8486457139288823463994) (lf 29140413874196) (lf 29140413874196)) (node (lf 5436448841) (lf 7231916385199915925512) (lf 5436448841) (lf 5436448841)) (node (lf 8121139304) (lf 101165136805910) (lf 8121139304) (lf 8121139304))) (node (node (lf 17594132414484) (lf 8265006121918684200988) (lf 17594132414484) (lf 17594132414484)) (node (lf 96111964126363120197550110) (lf 1103472078591655956) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8120967257) (lf 6493929530858903093260) (lf 8120967257) (lf 8120967257)) (node (lf 3178785) (lf 101166075904032) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074183301) (lf 94560953106443) (lf 7674638258362913259556) (lf 11074183301)) (node (lf 1035927981061849222) (lf 1117015860944044072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 1103509465343000646) (lf 13893181639) (lf 13893181639)) (node (lf 4353927054535982596134) (lf 6125012668180596998164) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 81605370723245044590002182) (lf 837769595577647158) (lf 1044936280431722544) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1035940071326974004) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 7453178234893030866952) (lf 42336231399437) (lf 42336231399437)) (node (lf 909391) (lf 7674737328758622568468) (lf 909391) (lf 909391))) (node (node (lf 10256632915856606773254) (lf 1117015861950873696) (lf 8560226106682844512324) (lf 10256632915856606773254)) (node (lf 105015642841239) (lf 9150593972437638709312) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229187940496) (lf 7305766411889671651336) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007261) (lf 936831191771381782) (lf 2007261) (lf 2007261))) (node (node (lf 1302559) (lf 94561490010152) (lf 1302559) (lf 1302559)) (node (lf 4362584112) (lf 1103478675795738646) (lf 4362584112) (lf 4362584112)) (node (lf 122610245001371) (lf 747674506507845644) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178801) (lf 999890383049900064) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605864921497911300) (lf 123154362794024) (lf 999889283538681892) (lf 79791760605864921497911300)) (node (lf 32438613270563) (lf 7527136367765052981292) (lf 32438613270563) (lf 32438613270563)) (node (lf 57729259986953) (lf 6051162634893771505672) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805189808295) (lf 882786895388737556) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187857) (lf 981886979388424203) (lf 891817192172601406) (lf 1187857)) (node (lf 16040583343) (lf 8486340043499488362550) (lf 16040583343) (lf 16040583343)) (node (lf 114912724033677) (lf 1071931485487104008) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 738672804677025814) (lf 974899) (lf 974899))) (node (node (lf 48380659269640) (lf 1035913683047612444) (lf 999913472794493008) (lf 48380659269640)) (node (lf 136352328261814) (lf 8486511200076538052698) (lf 136352328261814) (lf 136352328261814)) (node (lf 48384216547396) (lf 7674755336560062316552) (lf 48384216547396) (lf 48384216547396)) (node (lf 3187075) (lf 7453223280784909303834) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 116553870114856) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620096901296) (lf 1103489671851704356) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 14832738461) (lf 8560027917512914272268) (lf 14832738461) (lf 14832738461)) (node (lf 3260743) (lf 111063023042592) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 130854232637472) (lf 90117)) (node (lf 53330676293661) (lf 837769590141796392) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 1103509463061299236) (lf 13356277955) (lf 13356277955)) (node (lf 6376087631) (lf 747674509863337996) (lf 6376087631) (lf 6376087631))) (node (node (lf 109960357789828) (lf 136347495235591) (lf 7453250308979743342630) (lf 109960357789828)) (node (lf 102816082665643) (lf 7822320301741961707564) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166948361) (lf 7010393326728413020168) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 999880487445200916) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731785) (lf 1116994971498381370) (lf 1071961177267748926) (lf 2214731785)) (node (lf 3288703017) (lf 8265006136212335362102) (lf 3288703017) (lf 3288703017)) (node (lf 8707854107422429315212) (lf 7010501413119470108680) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 891795194289324054) (lf 2023669) (lf 2023669))) (node (node (lf 50029725442067) (lf 8043555121041219354652) (lf 1071984262045827160) (lf 50029725442067)) (node (lf 34088820293658) (lf 1103464381204840456) (lf 34088820293658) (lf 34088820293658)) (node (lf 121510330671253) (lf 936823495189987336) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 747682206444732442) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 94567060045835) (lf 999910174259494944) (lf 1204359)) (node (lf 15235080355) (lf 1116994970222805032) (lf 15235080355) (lf 15235080355)) (node (lf 5704884293) (lf 1103509463463952426) (lf 5704884293) (lf 5704884293)) (node (lf 53332220182560) (lf 936849886958714892) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 80999653353768227677749252) (lf 981879286095626284) (lf 7453340380972290916390) (lf 80999653353768227677749252)) (node (lf 26391299309580) (lf 954863182198259764) (lf 26391299309580) (lf 26391299309580)) (node (lf 114912455598217) (lf 7231790284410349322248) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047028777) (lf 7010510426915794632724) (lf 7047028777) (lf 7047028777))) (node (node (lf 10134659219) (lf 1035937872303685643) (lf 130854232637528) (lf 10134659219)) (node (lf 3557187619) (lf 8043645209526441345082) (lf 3557187619) (lf 3557187619)) (node (lf 16040730831) (lf 747672310840082440) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 747680007421476886) (lf 8121147447) (lf 8121147447))) (node (node (lf 6862900449933387776138) (lf 8043600157037493141532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559213) (lf 1103472078054785036) (lf 12953559213) (lf 12953559213)) (node (lf 135254024700054) (lf 7010429357724455305228) (lf 135254024700054) (lf 135254024700054)) (node (lf 3260687) (lf 7453376403172240179226) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 954848888546885643) (lf 8191102056431446442020) (lf 2483134469)) (node (lf 56628540153895) (lf 1008918473160097832) (lf 56628540153895) (lf 56628540153895)) (node (lf 43435608825923) (lf 1103490773108179006) (lf 43435608825923) (lf 43435608825923)) (node (lf 7046996005) (lf 6051207677487115059220) (lf 7046996005) (lf 7046996005))) (node (node (lf 7527046280383705464964) (lf 116557561364532) (lf 936849888971980842) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 981890277923356724) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410416455883) (lf 7453160220494521352200) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857723248842) (lf 936849887495585812) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 46732801187861) (lf 1035944469373550603) (lf 999903577189843006) (lf 46732801187861)) (node (lf 531458844581576726) (lf 9150593969139103825978) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 123709085573325) (lf 8560081958509419560968) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775456441) (lf 7305793441184017317910) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386186389) (lf 8486421093999130017820) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691372703) (lf 1103486372243030036) (lf 106115691372703) (lf 106115691372703)) (node (lf 50033349713947) (lf 6272586616372495335436) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 90165859352608) (lf 3162407) (lf 3162407)))) (node (node (node (lf 73735) (lf 102263909990440) (lf 909828290805055524) (lf 73735)) (node (lf 57727112241189) (lf 900814488306352172) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 1103512764146368586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 7305604288900155785236) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695889) (lf 981884783653765174) (lf 882802289893998640) (lf 1695889)) (node (lf 7449468967) (lf 1117009263874179124) (lf 7449468967) (lf 7449468967)) (node (lf 42336164282380) (lf 747672307484590088) (lf 42336164282380) (lf 42336164282380)) (node (lf 131407076245678) (lf 8560199058696801173524) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214780949) (lf 1117019160754192486) (lf 936857580050448454) (lf 2214780949)) (node (lf 7010591510958326464662) (lf 9150566955237920948296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698586323) (lf 7305793433487435923464) (lf 14698586323) (lf 14698586323)) (node (lf 1153055660864929980) (lf 747682203089240090) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 2080595991) (lf 918828887084204072) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421881) (lf 134701180551200) (lf 106115691421881) (lf 106115691421881)) (node (lf 990912328639266970) (lf 882782497342226444) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211583) (lf 101166881308704) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 999903577189629984) (lf 155659)) (node (lf 87046201075363972919820304) (lf 954863182198259752) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624729795) (lf 134702523793446) (lf 13624729795) (lf 13624729795)) (node (lf 15101321375) (lf 7453250294686092181516) (lf 15101321375) (lf 15101321375))) (node (node (lf 106507) (lf 94567060111404) (lf 7674638259462424887334) (lf 106507)) (node (lf 12550774955) (lf 8043735273822407524396) (lf 12550774955) (lf 12550774955)) (node (lf 57729796874249) (lf 7674476113383164837896) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032807) (lf 6272631656766815633428) (lf 8121032807) (lf 8121032807))) (node (node (lf 5436088337) (lf 954868679756480523) (lf 107764488273988) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 9150485880549023481910) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436465223) (lf 7674584199774221926408) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 999881586956828694) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 837755296490618908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 1103475376321282056) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003002017000365523092) (lf 999873890375893000) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 765696604954247194) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 774704906874748956) (lf 1044949469739221024) (lf 1335435)) (node (lf 1351717) (lf 981890277923356712) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 1103490772168654896) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709958095056) (lf 7453340366678639755276) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 86321394720901) (lf 1035922481624170540) (lf 909818390100131878) (lf 86321394720901)) (node (lf 103915728511147) (lf 1116992771199516724) (lf 103915728511147) (lf 103915728511147)) (node (lf 936859236700815496) (lf 666607517547266056) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638249672) (lf 7674593213570546450452) (lf 15638249672) (lf 15638249672))) (node (node (lf 10403111059) (lf 981896878281670732) (lf 7453367415764194721854) (lf 10403111059)) (node (lf 12282388643) (lf 7527172404258653405242) (lf 12282388643) (lf 12282388643)) (node (lf 14966972615) (lf 6494019600652427411464) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 7453277321781414592534) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618172539877081226) (lf 7084387479601361141788) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 1103490769752735756) (lf 1564735) (lf 1564735)) (node (lf 66526963769429) (lf 7674512144379207122956) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 8560199061995336056858) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 1008892084880637963) (lf 7010528450110397169700) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 1008922871206674472) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217785703672605851654) (lf 1103490773510832196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6979878948) (lf 7305586274501646270484) (lf 6979878948) (lf 6979878948))) (node (node (lf 647185) (lf 126452897726516) (lf 909820589123387434) (lf 647185)) (node (lf 8707709976289488486540) (lf 918844280247222324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698520779) (lf 8559964864919107715080) (lf 14698520779) (lf 14698520779)) (node (lf 130857051963562) (lf 1071957876316946452) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 954848892909928580) (lf 1008926169741606923) (lf 8191246189211708604484) (lf 954848892909928580)) (node (lf 105015777091751) (lf 9150503900445091135552) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556881) (lf 909828288926007304) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315284664) (lf 7674737329858134196246) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572181645) (lf 8486457122796149047324) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144299327662) (lf 1103496267847827476) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 50033282596890) (lf 7305604284502109274124) (lf 50033282596890) (lf 50033282596890)) (node (lf 3309863) (lf 792724797103849504) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122439) (lf 109960223064104) (lf 1044936279626416164) (lf 1122439)) (node (lf 26940786647049) (lf 1035922479140732972) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 134706147213400) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608413863) (lf 8781343814799604269076) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302663) (lf 1116992772206690358) (lf 8781541988576371720240) (lf 1302663)) (node (lf 12819243183) (lf 1035951066443415604) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323595) (lf 882780298318970888) (lf 130306155323595) (lf 130306155323595)) (node (lf 7047094321) (lf 8560226080294565445652) (lf 7047094321) (lf 7047094321))) (node (node (lf 5972959255) (lf 837755296490520604) (lf 1044943972181147718) (lf 5972959255)) (node (lf 9076653869361651826838) (lf 8265123241897275113548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728707) (lf 8191237149027105013768) (lf 1728707) (lf 1728707)) (node (lf 7919616062) (lf 882790193923620890) (lf 7919616062) (lf 7919616062))) (node (node (lf 6375596055) (lf 1035922479140667432) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744817) (lf 134703462531104) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832853197) (lf 76971719786508) (lf 14832853197) (lf 14832853197)) (node (lf 3178821) (lf 936845484885409824) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3162463) (lf 936856480001851424) (lf 548899)) (node (lf 2886000675) (lf 1116992771199516712) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 1103496269055787046) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 828759097855049740) (lf 1843297) (lf 1843297))) (node (node (lf 1155211) (lf 837764092583575563) (lf 882806693175001126) (lf 1155211)) (node (lf 1417261) (lf 8265123224305089069100) (lf 1417261) (lf 1417261)) (node (lf 3837319128084159954952) (lf 5682263782215928414216) (lf 3837319128084159954952) (lf 3837319128084159954952)) (node (lf 7047274537) (lf 7231862348601457147924) (lf 7047274537) (lf 7047274537))) (node (node (lf 14026940557) (lf 1035933476472012864) (lf 1044943977549987910) (lf 14026940557)) (node (lf 105564995961004) (lf 9150539923744552026166) (lf 105564995961004) (lf 105564995961004)) (node (lf 6375989323) (lf 6272640657369000624136) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 828752501456273430) (lf 1859763) (lf 1859763))) (node (node (lf 87421711769747) (lf 954848888547082268) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844221098) (lf 1103489669972656136) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14161600663) (lf 5534689831825006821388) (lf 14161600663) (lf 14161600663)) (node (lf 3195149) (lf 792718202718519322) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 85771235524636) (lf 130849266401312) (lf 1597603)) (node (lf 3557138469) (lf 918844280247222312) (lf 3557138469) (lf 3557138469)) (node (lf 117111747289221) (lf 1103509463866605616) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 7453376395475658784780) (lf 1859683) (lf 1859683))) (node (node (lf 112710479126669) (lf 100064618266676) (lf 1044926379995103270) (lf 112710479126669)) (node (lf 95119232770189) (lf 954865381221548084) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476249731208) (lf 675614713043927048) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960171) (lf 7674611227969055965204) (lf 16040960171) (lf 16040960171))) (node (node (lf 14161240211) (lf 1035940073810214988) (lf 7453376422963449479230) (lf 14161240211)) (node (lf 837769598262853778) (lf 8265060181606887161914) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 44535523156041) (lf 7674611221371986198536) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577781943) (lf 891813891356016662) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 9150422815860589019164) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592303) (lf 1103509461450686476) (lf 4362592303) (lf 4362592303)) (node (lf 8120901717) (lf 8781316788803793485836) (lf 8120901717) (lf 8120901717)) (node (lf 3277083) (lf 8781587012478017601562) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 1116978477548142603) (lf 7010555471708161441828) (lf 10000375941)) (node (lf 127005875364007) (lf 1035947767908483112) (lf 127005875364007) (lf 127005875364007)) (node (lf 113812943986883) (lf 1103512763743715396) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731273252903) (lf 8559964871516177481748) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647179) (lf 136348502523956) (lf 891813893100847152) (lf 647179)) (node (lf 3288719403) (lf 1117002666804314164) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 828747002958528520) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 7674728321559367811092) (lf 1957999) (lf 1957999))) (node (node (lf 116558702747780) (lf 1117012562409111563) (lf 8560199085085080240196) (lf 116558702747780)) (node (lf 135802102669479) (lf 8486484164185122619456) (lf 135802102669479) (lf 135802102669479)) (node (lf 941365585509941392) (lf 1044936277747367944) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105565) (lf 8191264178321450680342) (lf 2105565) (lf 2105565))) (node (node (lf 990895282651873420) (lf 8486511165991677591580) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 860289795624386718) (lf 134700240994326) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 121510733373595) (lf 8191048000041778364428) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244331) (lf 909818389160312864) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 116553870016523) (lf 882795692824231972) (lf 1122313)) (node (lf 468400752277356552) (lf 9150404810258172526636) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 44535120453641) (lf 5534653800828964536328) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941383) (lf 792714901499150356) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695903) (lf 900822189384204346) (lf 8560226095687728234544) (lf 1695903)) (node (lf 16040452267) (lf 7379535399074901999670) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849485) (lf 74772696530952) (lf 121509793849485) (lf 121509793849485)) (node (lf 6979977264) (lf 828747003898052630) (lf 6979977264) (lf 6979977264))) (node (node (lf 5972860937) (lf 954848888546983964) (lf 1044946171204403274) (lf 5972860937)) (node (lf 136352328261814) (lf 8486511196778003169364) (lf 136352328261814) (lf 136352328261814)) (node (lf 1744981) (lf 891787498916200456) (lf 1744981) (lf 1744981)) (node (lf 17248821441) (lf 84668301180954) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579355) (lf 105557411659816) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231151800) (lf 1103473179177041956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101304989) (lf 7010501415318493364236) (lf 15101304989) (lf 15101304989)) (node (lf 3162439) (lf 104465953177632) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 936857579513495584) (lf 1204357)) (node (lf 12013838499) (lf 954865381221548072) (lf 12013838499) (lf 12013838499)) (node (lf 5167947843) (lf 1103478677137915946) (lf 5167947843) (lf 5167947843)) (node (lf 53332287299617) (lf 792710506137124876) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1155085) (lf 918828887084204043) (lf 101166210547750) (lf 1155085)) (node (lf 26941055082509) (lf 9150620983040286703660) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 6272559592575707807752) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032777) (lf 738671708655091732) (lf 8121032777) (lf 8121032777))) (node (node (lf 936845489248239752) (lf 1116998268757737483) (lf 114361558040656) (lf 936845489248239752)) (node (lf 105564995944592) (lf 9150593966940080570422) (lf 105564995944592) (lf 105564995944592)) (node (lf 7449862223) (lf 7231871349203642138632) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 8560027923010472411158) (lf 2007253) (lf 2007253))) (node (node (lf 120407060603027) (lf 1116978477548339228) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 134699301928968) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577519767) (lf 6124985642184786214924) (lf 16577519767) (lf 16577519767)) (node (lf 3326221) (lf 7453340374375221149722) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 864776894657298443) (lf 7305658340891777351716) (lf 1409359877)) (node (lf 94569074278532) (lf 1035937872303685672) (lf 94569074278532) (lf 94569074278532)) (node (lf 954873085387358340) (lf 134703463465030) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504007363) (lf 8781559983183671934988) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552835717) (lf 105562444922932) (lf 7010555475006696325162) (lf 112711552835717)) (node (lf 97318390243469) (lf 1116994970222805044) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 828744803935240200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878283) (lf 792714904183635988) (lf 16040878283) (lf 16040878283))) (node (node (lf 29139004465171) (lf 981901273039798283) (lf 8191264200311683235902) (lf 29139004465171)) (node (lf 3557064724) (lf 9150539925943575281722) (lf 3557064724) (lf 3557064724)) (node (lf 6510223437) (lf 7305703361494888349704) (lf 6510223437) (lf 6510223437)) (node (lf 8121139288) (lf 1044936278686892054) (lf 8121139288) (lf 8121139288))) (node (node (lf 17594132414476) (lf 9150449837458353291292) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115691405495) (lf 1103473178103300116) (lf 106115691405495) (lf 106115691405495)) (node (lf 8120901705) (lf 7453160222693544607756) (lf 8120901705) (lf 8120901705)) (node (lf 3211553) (lf 855774093314916384) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221666949) (lf 94567328481320) (lf 792723700276658212) (lf 13221666949)) (node (lf 1035927981531652230) (lf 1117019159478976552) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503794375) (lf 1103512763877933126) (lf 15503794375) (lf 15503794375)) (node (lf 131407277777123) (lf 6272586620770541846548) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187979) (lf 918834388870463542) (lf 1071957878195994672) (lf 1187979)) (node (lf 3154468903) (lf 1117004865827602484) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 7674539163777948139528) (lf 44535388872717) (lf 44535388872717)) (node (lf 909359) (lf 891794095985967124) (lf 909359) (lf 909359))) (node (node (lf 10671546515) (lf 1117015860944044043) (lf 999906875724726340) (lf 10671546515)) (node (lf 100617327796375) (lf 9150620994035402981440) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728595) (lf 7453340364479616499720) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 8781587010278994346006) (lf 2007229) (lf 2007229))) (node (node (lf 2214846491) (lf 819749693805658152) (lf 2214846491) (lf 2214846491)) (node (lf 4362584096) (lf 134702523662358) (lf 4362584096) (lf 4362584096)) (node (lf 120410684874907) (lf 765688905285763084) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211569) (lf 1044926379994693664) (lf 3211569) (lf 3211569)))) (node (node (node (lf 110510650499205) (lf 123151745089547) (lf 1044925280483475492) (lf 110510650499205)) (node (lf 90067113590792198824411146) (lf 8043645201829859950636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852101) (lf 6124949611188743929864) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266394310) (lf 891794094777696276) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1140957193) (lf 1008908580441292858) (lf 909831590682116158) (lf 1140957193)) (node (lf 1450033) (lf 9150422830154240180278) (lf 1450033) (lf 1450033)) (node (lf 121510062301325) (lf 6125057697579801018376) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 747680004065984534) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 1116978477548240924) (lf 1044949469739286608) (lf 1269787)) (node (lf 16644571321) (lf 9150621008329054142554) (lf 16644571321) (lf 16644571321)) (node (lf 48384216547348) (lf 909801897425715208) (lf 48384216547348) (lf 48384216547348)) (node (lf 3195139) (lf 738675007189975066) (lf 3195139) (lf 3195139))) (node (node (lf 999903581552459926) (lf 119852807651368) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1597507) (lf 1103490771363348516) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 6272640659568023879692) (lf 1826911) (lf 1826911)) (node (lf 3293511) (lf 114361557975072) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 909831583300042784) (lf 155653)) (node (lf 4362346513) (lf 864791188308672552) (lf 4362346513) (lf 4362346513)) (node (lf 13624713411) (lf 1103512761596231716) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 8560036924712169029644) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 109960827576454) (lf 136348502523944) (lf 828759099599880230) (lf 109960827576454)) (node (lf 11745468587) (lf 8265042159511796252716) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 7231754255613330292744) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870067985174806694) (lf 1044916484389994516) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473609) (lf 900825487650652224) (lf 891820490707484740) (lf 3288473609)) (node (lf 4362477613) (lf 8486367065097252634678) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898083468) (lf 7231862342004387381256) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 909809593067241494) (lf 2007267) (lf 2007267))) (node (node (lf 50031738724379) (lf 8264916049926136627228) (lf 50031738724379) (lf 50031738724379)) (node (lf 34088820228122) (lf 134699301470216) (lf 34088820228122) (lf 34088820228122)) (node (lf 1098999269653364932) (lf 8191291192222633558024) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3350935) (lf 828755800259641370) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 136348770959367) (lf 1044946171204288544) (lf 1335431)) (node (lf 12013887651) (lf 900825483422728232) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 134702523875376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212113) (lf 101164465717260) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 81000833945388945089052676) (lf 1008900880973791243) (lf 7674728331454972461094) (lf 81000833945388945089052676)) (node (lf 24741830492172) (lf 981884780365135924) (lf 24741830492172) (lf 24741830492172)) (node (lf 128106595131529) (lf 7305577260705321746440) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 7231871355800711905300) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403094675) (lf 1117002668079775816) (lf 1044957171689521246) (lf 10403094675)) (node (lf 3557187603) (lf 8265006138411358617658) (lf 3557187603) (lf 3557187603)) (node (lf 13893198023) (lf 8191102041038283653128) (lf 13893198023) (lf 13893198023)) (node (lf 974951) (lf 7453250300183650320406) (lf 974951) (lf 974951))) (node (node (lf 8043492070650799079562) (lf 8264961085922410414108) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 1103473177566429196) (lf 12953559197) (lf 12953559197)) (node (lf 135254830006422) (lf 7231790286609372577804) (lf 135254830006422) (lf 135254830006422)) (node (lf 3293455) (lf 891797394520850458) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 954848892238331932) (lf 8560036937906308562980) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 1035940071326973992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56629748359235) (lf 1103496270666399806) (lf 56629748359235) (lf 56629748359235)) (node (lf 6980124740) (lf 6124994653782087483412) (lf 6980124740) (lf 6980124740))) (node (node (lf 7527046286980976582794) (lf 119855827861556) (lf 101166478983210) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 1008911876090232884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893214411) (lf 7674521149379438624776) (lf 13893214411) (lf 13893214411)) (node (lf 130857723248810) (lf 101165002588180) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 117108525670547) (lf 1117009264881107028) (lf 1044939574134636606) (lf 117108525670547)) (node (lf 105015777091763) (lf 9150620990736868098106) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573321) (lf 855785093397463048) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956185273) (lf 7453367393773962166294) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572230805) (lf 9150503880653881835548) (lf 121506572230805) (lf 121506572230805)) (node (lf 105015911309487) (lf 1103489670777962516) (lf 105015911309487) (lf 105015911309487)) (node (lf 51683154083914) (lf 828747003226963980) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211559) (lf 999889283538255904) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 105562176487464) (lf 936849888569327652) (lf 188423)) (node (lf 26940786663433) (lf 954857684640104492) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 1103509466014089296) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 7453178241490100633620) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302667) (lf 1008906378532012043) (lf 7674737344151785357360) (lf 1302667)) (node (lf 7449600047) (lf 1008926169741606964) (lf 7449600047) (lf 7449600047)) (node (lf 43985633050636) (lf 792708304429383688) (lf 43985633050636) (lf 43985633050636)) (node (lf 7449944145) (lf 8781559987581718446100) (lf 7449944145) (lf 7449944145))) (node (node (lf 1543675913) (lf 774704900767809564) (lf 8191291226307494019142) (lf 1543675913)) (node (lf 9076653869361651925158) (lf 9150593976835685220424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916739) (lf 7453367386077380771848) (lf 14295916739) (lf 14295916739)) (node (lf 7449862207) (lf 765696601867157530) (lf 7449862207) (lf 7449862207))) (node (node (lf 4228112411) (lf 954857684640038952) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421873) (lf 134701314785312) (lf 106115691421873) (lf 106115691421873)) (node (lf 999919527894007962) (lf 891789696731185164) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244351) (lf 882802288551657504) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286731) (lf 3260753) (lf 1044939574134423584) (lf 286731)) (node (lf 1335331) (lf 981884780365135912) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1103489671985922086) (lf 14161600707) (lf 14161600707)) (node (lf 14967070927) (lf 7674611223571009454092) (lf 14967070927) (lf 14967070927))) (node (node (lf 221195) (lf 94561490010123) (lf 792724799788285990) (lf 221195)) (node (lf 12550791339) (lf 8265096202707324796972) (lf 12550791339) (lf 12550791339)) (node (lf 57730333745161) (lf 630578720528236552) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274569) (lf 6493992585651732906004) (lf 7047274569) (lf 7047274569))) (node (node (lf 5436219409) (lf 981890277923356683) (lf 909835988728627270) (lf 5436219409)) (node (lf 106114751783085) (lf 8265060179407863906358) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376005711) (lf 738665111585325064) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 1044917583901622294) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 864776894657495068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 1103478674856214536) (lf 105015911276699) (lf 105015911276699)) (node (lf 1098999269653250196) (lf 1044909887320686600) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293449) (lf 8191120065332397817882) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 774704900767711243) (lf 1071971067906097184) (lf 1597579)) (node (lf 29140078370853) (lf 1008911876090232872) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747322053) (lf 1103492971191943216) (lf 117111747322053) (lf 117111747322053)) (node (lf 140752589668572) (lf 855760900920426508) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 95117487743109) (lf 1116987274648551468) (lf 936839987864404006) (lf 95117487743109)) (node (lf 97318390292621) (lf 864793387331960884) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 8191020976244990836744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136355080093896) (lf 747678907909849108) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 12013723795) (lf 1008918473160097803) (lf 7674728344649111994430) (lf 12013723795)) (node (lf 12282388627) (lf 7822320309438543102010) (lf 12282388627) (lf 12282388627)) (node (lf 16040714439) (lf 7010528434717234380808) (lf 16040714439) (lf 16040714439)) (node (lf 2040055) (lf 7674638250666331865110) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 7822257242551085383708) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 1103492968776024076) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288981) (lf 666609716570521612) (lf 6510288981) (lf 6510288981)) (node (lf 3162395) (lf 8781559990880253329434) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 1008892087766876188) (lf 7453250307880231714852) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1035944469373550632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 1103496271069052996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 7453160227091591118868) (lf 1892455) (lf 1892455))) (node (node (lf 90119) (lf 126450682724363) (lf 936842186887659562) (lf 90119)) (node (lf 8707709974640019669132) (lf 954873077803057204) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698537163) (lf 693629111553441800) (lf 14698537163) (lf 14698537163)) (node (lf 1941709) (lf 855765298966937620) (lf 1941709) (lf 1941709))) (node (node (lf 116558702747794) (lf 1008926172627337306) (lf 8560181070686570725444) (lf 116558702747794)) (node (lf 105015777091735) (lf 8043735284817523802176) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085524113) (lf 936849886690279432) (lf 123709085524113) (lf 123709085524113)) (node (lf 1121531563521933496) (lf 891795195497594902) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 846763051944411276) (lf 9150539909450900865052) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864796144299327646) (lf 1103503964429336596) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122610379350219) (lf 7453178237092054122508) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326247) (lf 101166210138144) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 109955994943499) (lf 1071957877390688292) (lf 1237127)) (node (lf 57727649128485) (lf 1116987273641361452) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 1103509466953613406) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526599) (lf 738671705165398036) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433735) (lf 1116992772475125814) (lf 909823887658270768) (lf 1433735)) (node (lf 16040468655) (lf 1117015860944044084) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 891787497707929608) (lf 114912724082829) (lf 114912724082829)) (node (lf 7382827088) (lf 1044916484390453268) (lf 7382827088) (lf 7382827088))) (node (node (lf 5972877321) (lf 864776894657396764) (lf 936859779073704010) (lf 5972877321)) (node (lf 9076653868811560468630) (lf 9150593979034708475980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728659) (lf 8560172030501967134728) (lf 1728659) (lf 1728659)) (node (lf 7382745150) (lf 891797393312579610) (lf 7382745150) (lf 7382745150))) (node (node (lf 6375858207) (lf 1116987273641295912) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171377) (lf 134703730999328) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832853149) (lf 6125057699778824273932) (lf 14832853149) (lf 14832853149)) (node (lf 3195205) (lf 96762929217568) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 107758045659168) (lf 77978150488493595035746308)) (node (lf 3422904355) (lf 864793387331960872) (lf 3422904355) (lf 3422904355)) (node (lf 8338874188302428700867) (lf 134701315194918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 7010555458514021908492) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1269899) (lf 864785690750451723) (lf 891813892429758502) (lf 1269899)) (node (lf 26941055131685) (lf 8486484153190006341676) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 666607513789169672) (lf 114912455614661) (lf 114912455614661)) (node (lf 991337) (lf 7305649324896429572116) (lf 991337) (lf 991337))) (node (node (lf 11879456905) (lf 1035933474257109003) (lf 1071965575314260038) (lf 11879456905)) (node (lf 97318457409680) (lf 8265123229802647207990) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449731147) (lf 6494001586253917896712) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7453223278585886048278) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 981870486713958428) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 1103490769484300296) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16577716423) (lf 5682263784414951669772) (lf 16577716423) (lf 16577716423)) (node (lf 3244301) (lf 909828290133966874) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 819740903416971292) (lf 1071984262045827104) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 954873077803057192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954875284611965122) (lf 1103512762401538096) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 843875) (lf 7674755338759085572108) (lf 843875) (lf 843875))) (node (node (lf 112711552868493) (lf 100064886702132) (lf 1071947978161979430) (lf 112711552868493)) (node (lf 130303739125925) (lf 981886979388424244) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 6051207670890045292552) (lf 1663051) (lf 1663051)) (node (lf 15906660555) (lf 765693306419363860) (lf 15906660555) (lf 15906660555))) (node (node (lf 7748434236364146507923) (lf 1117004865827602443) (lf 891817185730150462) (lf 7748434236364146507923)) (node (lf 3557179428) (lf 9150503897146556252218) (lf 3557179428) (lf 3557179428)) (node (lf 5436465225) (lf 828759097586614280) (lf 5436465225) (lf 5436465225)) (node (lf 2023607) (lf 909828289865531414) (lf 2023607) (lf 2023607))) (node (node (lf 18143888187405) (lf 7822284264148849655836) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592287) (lf 1103512759985618956) (lf 4362592287) (lf 4362592287)) (node (lf 66526963769417) (lf 5682272791614206427148) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293467) (lf 747687700647411744) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074117765) (lf 1116978478823964700) (lf 7305703376888051138596) (lf 11074117765)) (node (lf 819750800901554310) (lf 1117012562409111592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512067) (lf 1103496271203270726) (lf 13490512067) (lf 13490512067)) (node (lf 61029808136231) (lf 693635708623208468) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 136347495333899) (lf 909828291610361904) (lf 385055)) (node (lf 3288719399) (lf 954875276826345524) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 7231817306008113594376) (lf 44535388921925) (lf 44535388921925)) (node (lf 909415) (lf 882786896731209748) (lf 909415) (lf 909415))) (node (node (lf 1237015) (lf 1117012563684425818) (lf 936856480538820676) (lf 1237015)) (node (lf 135802102669463) (lf 9150566950839874437184) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008921229322190992) (lf 1071957875511640072) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105533) (lf 8560199059796312801302) (lf 2105533) (lf 2105533))) (node (node (lf 8117414155484147122316) (lf 9150593952646429409308) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 1103472078725873686) (lf 1581121) (lf 1581121)) (node (lf 122610245066955) (lf 8781343810401557757964) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 936839987327189024) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2751602697) (lf 119852807553035) (lf 936838888352776228) (lf 2751602697)) (node (lf 1400875) (lf 8043618180232095678508) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 5682227753418909384712) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941351) (lf 101165002129428) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695919) (lf 918836583665713163) (lf 999895880608448560) (lf 1695919)) (node (lf 12819226791) (lf 7822257256844736544822) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301381) (lf 999873890375434248) (lf 121510062301381) (lf 121510062301381)) (node (lf 974947) (lf 7453178242589612261398) (lf 974947) (lf 974947))) (node (node (lf 5972959241) (lf 981870486713860124) (lf 1071967769371279434) (lf 5972959241)) (node (lf 136352328261814) (lf 9150593983432754987092) (lf 136352328261814) (lf 136352328261814)) (node (lf 46734814781461) (lf 8191246156226359771144) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303889002688) (lf 6493992588950267789338) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12819095703) (lf 109955995041832) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231151792) (lf 1103478676735262756) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 14832804045) (lf 7453223273088327909388) (lf 14832804045) (lf 14832804045)) (node (lf 3211591) (lf 107764488110112) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 108857557303328) (lf 1335429)) (node (lf 15235063971) (lf 981886979388424232) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 1103489672254357546) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332622901328) (lf 8560081960708442816524) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 42334217707533) (lf 918828891312324652) (lf 999900283486847014) (lf 42334217707533)) (node (lf 216197523944275980) (lf 837769590141796404) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 114912455614601) (lf 6493920521460625080328) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121032745) (lf 8560027921910960783380) (lf 8121032745) (lf 8121032745))) (node (node (lf 1204243) (lf 954873077803057163) (lf 1044949475108126800) (lf 1204243)) (node (lf 1466419) (lf 9150620988537844842550) (lf 1466419) (lf 1466419)) (node (lf 14027448523) (lf 7305658325498614562824) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 6494001593950499291158) (lf 2023543) (lf 2023543))) (node (node (lf 120409073885339) (lf 6863008536317934354460) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559227) (lf 1103509461182251016) (lf 12953559227) (lf 12953559227)) (node (lf 135254830104774) (lf 6272559594774731063308) (lf 135254830104774) (lf 135254830104774)) (node (lf 3162383) (lf 7674701303260138422298) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 864776899690758172) (lf 7453232293481722200100) (lf 2483101701)) (node (lf 11074289796) (lf 1117002666804314152) (lf 11074289796) (lf 11074289796)) (node (lf 954875284410613892) (lf 134704134553680) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007331) (lf 936825694213242892) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552966797) (lf 109960223064116) (lf 7453277332776530870314) (lf 112711552966797)) (node (lf 103915728511117) (lf 900825483422728244) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175202411205714526218) (lf 7010438362724686807048) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878251) (lf 855785094202769428) (lf 16040878251) (lf 16040878251))) (node (node (lf 3557007381) (lf 981901276328181844) (lf 8560199081786545356862) (lf 3557007381)) (node (lf 1499191) (lf 8265123232001670463546) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 7453277314084833198088) (lf 6510223433) (lf 6510223433)) (node (lf 8121024600) (lf 1071957876451164182) (lf 8121024600) (lf 8121024600))) (node (node (lf 15944663597068) (lf 7822320292945868685340) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691405487) (lf 1103475377126588436) (lf 106115691405487) (lf 106115691405487)) (node (lf 12691900407449987481672) (lf 675616915825278988) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3277089) (lf 882795691481792544) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 9060122664) (lf 8560081973902582349860) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 819749693805723692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893165251) (lf 1103496271471706186) (lf 13893165251) (lf 13893165251)) (node (lf 128108608643271) (lf 828747003763834900) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187975) (lf 954863185621057590) (lf 7453340386469849055280) (lf 1187975)) (node (lf 4228243499) (lf 981901273039798324) (lf 4228243499) (lf 4228243499)) (node (lf 43985633099844) (lf 693629115311538184) (lf 43985633099844) (lf 43985633099844)) (node (lf 7449927759) (lf 7674755343157132083220) (lf 7449927759) (lf 7449927759))) (node (node (lf 12282159251) (lf 1117015862219309152) (lf 1044942872669519940) (lf 12282159251)) (node (lf 105015642742935) (lf 9150503904843137646664) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107603027) (lf 7674701293364533772296) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 999881586957287446) (lf 1941725) (lf 1941725))) (node (node (lf 2214846487) (lf 837764092583575592) (lf 2214846487) (lf 2214846487)) (node (lf 35738289045536) (lf 1103496267982045206) (lf 35738289045536) (lf 35738289045536)) (node (lf 999920078253867210) (lf 792710503452639244) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244337) (lf 1071947978161569824) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79174032212100) (lf 126452897726504) (lf 1071946878650351652) (lf 79174032212100)) (node (lf 10994466657705893576714) (lf 8265006130714777223212) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729796874309) (lf 6272523563778688778248) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266394278) (lf 909808493555613716) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 1035930175722176523) (lf 936853188446388286) (lf 2214731789)) (node (lf 35737416622125) (lf 7379562420672666271798) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 6272631650169745866760) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 101165136347158) (lf 811059) (lf 811059))) (node (node (lf 32437673631771) (lf 774704901304713244) (lf 1071971067906162768) (lf 32437673631771)) (node (lf 1531963) (lf 9150621011627589025888) (lf 1531963) (lf 1531963)) (node (lf 46734747664404) (lf 8191264170624869285896) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227907) (lf 8560027925209495666714) (lf 3227907) (lf 3227907))) (node (node (lf 2214846493) (lf 123151745187880) (lf 2214846493) (lf 2214846493)) (node (lf 4765294659) (lf 1103492970386636836) (lf 4765294659) (lf 4765294659)) (node (lf 6510338139) (lf 6494001588452941152268) (lf 6510338139) (lf 6510338139)) (node (lf 3342663) (lf 12348751904) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 936853181466918944) (lf 286725)) (node (lf 6510092321) (lf 900819985864507432) (lf 6510092321) (lf 6510092321)) (node (lf 14161584323) (lf 1103475378334548006) (lf 14161584323) (lf 14161584323)) (node (lf 15101321435) (lf 828755799320117260) (lf 15101321435) (lf 15101321435))) (node (node (lf 109960827576452) (lf 136347495235595) (lf 7305703377987562766374) (lf 109960827576452)) (node (lf 102815948431523) (lf 9150485875051465343020) (lf 102815948431523) (lf 102815948431523)) (node (lf 57730333810761) (lf 7305541231908302716936) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 1071938082556870676) (lf 1908841) (lf 1908841))) (node (node (lf 5435957257) (lf 900825483422728203) (lf 909834889216999492) (lf 5435957257)) (node (lf 4362477609) (lf 9150449851752004452406) (lf 4362477609) (lf 4362477609)) (node (lf 1695823) (lf 7305649318299359805448) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 936831191234117654) (lf 2007251) (lf 2007251))) (node (node (lf 50031738740763) (lf 9150359765465805717532) (lf 50031738740763) (lf 50031738740763)) (node (lf 32438948806682) (lf 1103472077786349576) (lf 32438948806682) (lf 32438948806682)) (node (lf 1098999269653364884) (lf 8560226073697495678984) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3178761) (lf 7453250302382673575962) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 85770966990876) (lf 1071967769371164704) (lf 1597575)) (node (lf 15235113123) (lf 918839882200645672) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342723) (lf 1103486374122078256) (lf 112713432342723) (lf 112713432342723)) (node (lf 141302345490641) (lf 999900281742016524) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000834017446539126980612) (lf 1008900883859898412) (lf 882796792335859750) (lf 81000834017446539126980612)) (node (lf 26391299260428) (lf 1008906378532012084) (lf 26391299260428) (lf 26391299260428)) (node (lf 128107132035209) (lf 7453151213295266594824) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355080093896) (lf 7305658332095684329492) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 12013707411) (lf 954875280517398604) (lf 1071984267011932264) (lf 12013707411)) (node (lf 3959873587) (lf 8486367067296275890234) (lf 3959873587) (lf 3959873587)) (node (lf 14966972619) (lf 8560036922513145774088) (lf 14966972619) (lf 14966972619)) (node (lf 974903) (lf 7231916392896497319958) (lf 974903) (lf 974903))) (node (node (lf 8043618172539944263818) (lf 8486322014807327686684) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12684992669) (lf 1103478675124649996) (lf 12684992669) (lf 12684992669)) (node (lf 1108007568218308758) (lf 7305577262904345001996) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326223) (lf 7674755346455666966554) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483200005) (lf 981870486713761803) (lf 6494019616045590200356) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1117004865827602472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151028807) (lf 134702925807678) (lf 56630151028807) (lf 56630151028807)) (node (lf 6980124708) (lf 6493929535256949604372) (lf 6980124708) (lf 6980124708))) (node (node (lf 7527046286980775231620) (lf 119856096297012) (lf 999900283755282474) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 1035933474257109044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120410282221763) (lf 675614716802023432) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857723052202) (lf 999900282278887444) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 117108525670533) (lf 1117009263874179083) (lf 7674737355146901635140) (lf 117108525670533)) (node (lf 101717107957927) (lf 8043681241621995257920) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556937) (lf 882806691161735176) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315284712) (lf 882787996242837526) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572230797) (lf 8043735265026314502172) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911309471) (lf 1103490770289606676) (lf 105015911309471) (lf 105015911309471)) (node (lf 51683154083866) (lf 7010456379322219577356) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227943) (lf 1044925280483049504) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 105562444922920) (lf 101166076330020) (lf 319495)) (node (lf 57727649128487) (lf 981879282806980652) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120453701) (lf 1103512764549021776) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805324288199) (lf 7674539170375017906196) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433739) (lf 1008906381418037302) (lf 891809489148756016) (lf 1433739)) (node (lf 11879702699) (lf 1035947767908483124) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082885) (lf 101164196823048) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944113) (lf 936830092259754004) (lf 7449944113) (lf 7449944113))) (node (node (lf 5972877333) (lf 85765396955164) (lf 8560226107782356140102) (lf 5972877333)) (node (lf 9076653869361651925142) (lf 9150620998433449492552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916691) (lf 7674728314962298044424) (lf 14295916691) (lf 14295916691)) (node (lf 7919747166) (lf 101165404782618) (lf 7919747166) (lf 7919747166))) (node (node (lf 6375596059) (lf 981879282806915112) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 134701985955872) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305051) (lf 909804095509102604) (lf 15101305051) (lf 15101305051)) (node (lf 3277119) (lf 891809487940616224) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 891820483057057824) (lf 548875)) (node (lf 2617548835) (lf 1008906378532012072) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1103490771497566246) (lf 15235342531) (lf 15235342531)) (node (lf 14967070879) (lf 765688908372852748) (lf 14967070879) (lf 14967070879))) (node (node (lf 352267) (lf 94567328546860) (lf 8560081975002093977638) (lf 352267)) (node (lf 12550758563) (lf 8486457131592242069548) (lf 12550758563) (lf 12550758563)) (node (lf 3837319128084159971396) (lf 8559919828922833928200) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 7047274537) (lf 828752501322055700) (lf 7047274537) (lf 7047274537))) (node (node (lf 9731940489) (lf 981890281211904064) (lf 936857586492899398) (lf 9731940489)) (node (lf 106114751766673) (lf 9150503894947532996662) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449747535) (lf 8191093033839028895752) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 1071939182068498454) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897477251082) (lf 900805692213329948) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911211163) (lf 134702523547656) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967005383) (lf 1071931485487562760) (lf 14967005383) (lf 14967005383)) (node (lf 3326217) (lf 7453277323980437848090) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 774704907143184412) (lf 122052099637280) (lf 1335443)) (node (lf 3020234789) (lf 1035933474257109032) (lf 3020234789) (lf 3020234789)) (node (lf 112713432342661) (lf 1103496269726875696) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589668560) (lf 7674728317161321299980) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 112709673787525) (lf 1116987273641295883) (lf 8560226090190170095654) (lf 112709673787525)) (node (lf 130304007577771) (lf 900822184887795764) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044945627757707400) (lf 8559955857719852957704) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16644907208) (lf 828755799856988180) (lf 16644907208) (lf 16644907208))) (node (node (lf 14161207443) (lf 1008918476045942860) (lf 882809986475393086) (lf 14161207443)) (node (lf 12550824099) (lf 8265042167208377647162) (lf 12550824099) (lf 12550824099)) (node (lf 16040845519) (lf 7305676339897124077576) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 792716003695263766) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 8043618171436002656284) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592315) (lf 1103496267310956556) (lf 4362592315) (lf 4362592315)) (node (lf 66526426865737) (lf 8191020978444014092300) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 936833390794637338) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 1035913683047514123) (lf 765702102512386084) (lf 11074084997)) (node (lf 100617059360931) (lf 1117009263874179112) (lf 100617059360931) (lf 100617059360931)) (node (lf 12027736546106405347334) (lf 134703328460868) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616135) (lf 675621313871790100) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 253963) (lf 126453166161972) (lf 855785096081817648) (lf 253963)) (node (lf 8707709976289488437388) (lf 981894675969933364) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698504387) (lf 6051225685288554807304) (lf 14698504387) (lf 14698504387)) (node (lf 1941677) (lf 8560145015501272629268) (lf 1941677) (lf 1941677))) (node (node (lf 116558232961156) (lf 1035947767908483083) (lf 7674755369545411149892) (lf 116558232961156)) (node (lf 135802505339063) (lf 8265096213702441074752) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008921229322191048) (lf 101164197281800) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105589) (lf 8191246163922941165590) (lf 2105589) (lf 2105589))) (node (node (lf 990878240020267148) (lf 8486484144393913319452) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864796144299262110) (lf 1103509461987557396) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610379350171) (lf 7674539165976971395084) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162411) (lf 882796790993436704) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1368199) (lf 109960491499560) (lf 7453340379872779288612) (lf 1368199)) (node (lf 57727112224777) (lf 7822239236948668891180) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852103) (lf 1103512766159634536) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526567) (lf 747678904554356756) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695879) (lf 864793387331960843) (lf 8560199074089963962416) (lf 1695879)) (node (lf 11745452199) (lf 1117019159478976564) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849541) (lf 909801896485847048) (lf 121509793849541) (lf 121509793849541)) (node (lf 7382827056) (lf 1071938082557329428) (lf 7382827056) (lf 7382827056))) (node (node (lf 2214764553) (lf 900805692213231644) (lf 8560226109981379395658) (lf 2214764553)) (node (lf 136902151184567) (lf 9150621000632472748108) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698569923) (lf 7453376393276635529224) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 909811792090497050) (lf 17249018081) (lf 17249018081))) (node (node (lf 10671579287) (lf 100059182432296) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695665) (lf 16442392608) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305045) (lf 6493992581253686394892) (lf 15101305045) (lf 15101305045)) (node (lf 3227973) (lf 1044931877552914464) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1044942872669356064) (lf 1106053)) (node (lf 11208532131) (lf 900822184887795752) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1103509463195516966) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 7453277316283856453644) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1400971) (lf 900814488306286603) (lf 909828290939273254) (lf 1400971)) (node (lf 26941055131661) (lf 9150566939844758159404) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 6051198663690790535176) (lf 128106595147973) (lf 128106595147973)) (node (lf 860233) (lf 7453223277486374420500) (lf 860233) (lf 860233))) (node (node (lf 14026940553) (lf 1035933476740448320) (lf 936859785516154954) (lf 14026940553)) (node (lf 864788446912544912) (lf 9150566945342316298294) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989319) (lf 828753600028393480) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 7674584207470803320854) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120407194837147) (lf 1008892084880834588) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844155546) (lf 1103492968507588616) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14966907031) (lf 666609712812425228) (lf 14966907031) (lf 14966907031)) (node (lf 3260685) (lf 936849887898239002) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 837755296490422283) (lf 6494001601647080685604) (lf 1089541)) (node (lf 94569074278532) (lf 981894675969933352) (lf 94569074278532) (lf 94569074278532)) (node (lf 7822338331541218279556) (lf 134702926594110) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 811075) (lf 909804096448970764) (lf 811075) (lf 811075))) (node (node (lf 95118293049477) (lf 102263909990452) (lf 8560289140584953397286) (lf 95118293049477)) (node (lf 103915460059277) (lf 1008908577555300404) (lf 103915460059277) (lf 103915460059277)) (node (lf 50033081294923) (lf 6124994647185017716744) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906660523) (lf 7453277320681902964756) (lf 15906660523) (lf 15906660523))) (node (node (lf 1220629) (lf 1117004867103031372) (lf 7674755366246876266558) (lf 1220629)) (node (lf 3557179412) (lf 8265096210403906191418) (lf 3557179412) (lf 3557179412)) (node (lf 53331750395977) (lf 7010555456314998652936) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 936849887629803542) (lf 2039929) (lf 2039929))) (node (node (lf 144131132739452940) (lf 8043645193033766928412) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 4228341815) (lf 1103464382010146836) (lf 4228341815) (lf 4228341815)) (node (lf 6510288969) (lf 6272568601973985820684) (lf 6510288969) (lf 6510288969)) (node (lf 3326235) (lf 792723697592205344) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221601413) (lf 94567060045864) (lf 7453277329477995986980) (lf 13221601413)) (node (lf 1035923583015338118) (lf 1035951066443415592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007083520195) (lf 134703462678598) (lf 127007083520195) (lf 127007083520195)) (node (lf 4353927054535982596166) (lf 6051225691885624573972) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 647215) (lf 136348770959412) (lf 101166881636400) (lf 647215)) (node (lf 4228259887) (lf 1008918473160097844) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 7305604282303086018568) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927759) (lf 8560172037099036901396) (lf 7449927759) (lf 7449927759))) (node (node (lf 3691241495) (lf 1035951066443415563) (lf 8191291225207982391364) (lf 3691241495)) (node (lf 105015642841255) (lf 8486511185782886891584) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229322158224) (lf 7231979435594699227144) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007277) (lf 8781559988681230073878) (lf 2007277) (lf 2007277))) (node (node (lf 990895282651824268) (lf 9150620974244193681436) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 35738356162593) (lf 1103473178237517846) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245066907) (lf 738667307118886924) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 91265370996768) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899282953) (lf 123151745089543) (lf 8560226089090658467876) (lf 4899282953)) (node (lf 32438747504683) (lf 9150422824656682041388) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166964745) (lf 630578716770140168) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 855765297221861396) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842271574581133446) (lf 954865381221548043) (lf 1044931877553242160) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 8264979114614571089974) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323589) (lf 1044909887320227848) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 693636811892932630) (lf 974931) (lf 974931))) (node (node (lf 48380659286036) (lf 1008892084880736284) (lf 8781650089261079969866) (lf 48380659286036)) (node (lf 16644513974) (lf 9150621005030519259220) (lf 16644513974) (lf 16644513974)) (node (lf 48933972254741) (lf 8560181037701221892104) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 828752501724708890) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 112155286732840) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231119024) (lf 134702523777060) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832803997) (lf 738667310608580620) (lf 14832803997) (lf 14832803997)) (node (lf 3227975) (lf 108863999754272) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 936859778536783904) (lf 1597573)) (node (lf 11476983971) (lf 1008908577555300392) (lf 11476983971) (lf 11476983971)) (node (lf 5167980613) (lf 1103490771766001706) (lf 5167980613) (lf 5167980613)) (node (lf 53332622901280) (lf 882806691430170636) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 42334217674757) (lf 954857688331354156) (lf 1044936279760633894) (lf 42334217674757)) (node (lf 26391299309604) (lf 864791188308672564) (lf 26391299309604) (lf 26391299309604)) (node (lf 128106595147913) (lf 828743704423596040) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047028777) (lf 6494001592850987663380) (lf 7047028777) (lf 7047028777))) (node (node (lf 1812111379) (lf 1008916274136809479) (lf 122058139484248) (lf 1812111379)) (node (lf 3691421747) (lf 7379562422871689527354) (lf 3691421747) (lf 3691421747)) (node (lf 14027448519) (lf 7453232278088559411208) (lf 14027448519) (lf 14027448519)) (node (lf 991351) (lf 828753600967917590) (lf 991351) (lf 991351))) (node (node (lf 120409073901723) (lf 7084369465202851627036) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107373) (lf 1103512759717183496) (lf 12685107373) (lf 12685107373)) (node (lf 122059885166742) (lf 6493920523659648335884) (lf 122059885166742) (lf 122059885166742)) (node (lf 3211535) (lf 7674728324857902694426) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 918820090991050763) (lf 7674593222366639472676) (lf 4630585349)) (node (lf 94569074278532) (lf 954875276826345512) (lf 94569074278532) (lf 94569074278532)) (node (lf 954875284611965060) (lf 16443179096) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1859779) (lf 999876089399148556) (lf 1859779) (lf 1859779))) (node (node (lf 6346382602072256233604) (lf 109960491499572) (lf 792726998811541546) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 918839882200645684) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175256455500821782538) (lf 7231799291609604079624) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040681643) (lf 891813891221798932) (lf 16040681643) (lf 16040681643))) (node (node (lf 5704491029) (lf 1008922874092453972) (lf 936853182003937342) (lf 5704491029)) (node (lf 34638307581975) (lf 9150566947541339553850) (lf 34638307581975) (lf 34638307581975)) (node (lf 101553310987325458780586000) (lf 7674638242969750470664) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303956300009) (lf 7453340372176197894166) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 17594132365324) (lf 9150485866255372320796) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691405471) (lf 1103478675661520916) (lf 106115691405471) (lf 106115691405471)) (node (lf 1794139) (lf 6051225687487578062860) (lf 1794139) (lf 1794139)) (node (lf 3326241) (lf 909817289648668704) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7231862348606289805445) (lf 3489988619) (lf 855785095276511268) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 837764092583641132) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503777987) (lf 134703731114058) (lf 15503777987) (lf 15503777987)) (node (lf 128108608643239) (lf 7010456383720266088468) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302673) (lf 954863185889493046) (lf 7305793455477668479024) (lf 1302673)) (node (lf 7449468971) (lf 1008922871206674484) (lf 7449468971) (lf 7449468971)) (node (lf 360330306353922060) (lf 8559982879317617229832) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 16040911055) (lf 909808494495481876) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282224791) (lf 1117019160485757030) (lf 8560289157077627813956) (lf 12282224791)) (node (lf 135802505322647) (lf 8265096218100487585864) (lf 135802505322647) (lf 135802505322647)) (node (lf 5704933395) (lf 855758701897170952) (lf 5704933395) (lf 5704933395)) (node (lf 1941693) (lf 1044917583902081046) (lf 1941693) (lf 1941693))) (node (node (lf 4228128799) (lf 864785690750451752) (lf 4228128799) (lf 4228128799)) (node (lf 35738289045536) (lf 1103509462121775126) (lf 35738289045536) (lf 35738289045536)) (node (lf 999920078253867162) (lf 101164465258508) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260721) (lf 101166478606368) (lf 3260721) (lf 3260721)))) (node (node (node (lf 900799099506311300) (lf 126450682626059) (lf 8560289139485441769508) (lf 900799099506311300)) (node (lf 10994520702001000833034) (lf 8486367059599694495788) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535120437257) (lf 6493884492663606050824) (lf 44535120437257) (lf 44535120437257)) (node (lf 8781695141208057757862) (lf 936830091722489876) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473613) (lf 1035930178205564986) (lf 104465953390654) (lf 3288473613)) (node (lf 4362477615) (lf 7822284278442500816950) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132676) (lf 6493992579054663139336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 679987) (lf 855766396733489174) (lf 679987) (lf 679987))) (node (node (lf 50029859676187) (lf 7084324429206577840156) (lf 8560289163674697580624) (lf 50029859676187)) (node (lf 34638576050203) (lf 1103458883646619656) (lf 34638576050203) (lf 34638576050203)) (node (lf 48384216432660) (lf 8560199052099731406856) (lf 48384216432660) (lf 48384216432660)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619))) (node (node (lf 4362346525) (lf 126450682724392) (lf 4362346525) (lf 4362346525)) (node (lf 5033730115) (lf 1103496268921569316) (lf 5033730115) (lf 5033730115)) (node (lf 6510338127) (lf 828753600296828940) (lf 6510338127) (lf 6510338127)) (node (lf 3162443) (lf 122058139484192) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p36893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb54046821304ca04140f1812100720a5c13e925b0fa61f443eb864d103a208440b877d0f161e7c3cc801500f203640538419088614d48959133233a44da92ccf8119b23e3c6e68f8700ce0b84132808b052e496297fc19125fb1ecc14052fb82d23f8297cc611251715a42f147b3a5161eca97bc08d05c20cfc7958cc31e4a36ec132810506fe084c01c829705021f443eb8821102e1f6c3cc830b014607fc78247e585c2019c0f292ad24321f1c40e87e487ef43541328d4a87e30fdc3aa83f0900b1fa440247ad903e1eb23e5c08b01fe0a6c02180a28f0300543c087caa5eb0b34979c11106314bc6018843ca5df02540f992daa5db116c2d147a381b21e8c40d88150c09499e9338280a3bf013c8ef52eb80d6013c04052e98a561a12973c10d0a1a0362972c7a301b14b8e025806b24514b8608a8025003a4b7e24f8080a5bb046428f80f6a5b7046429080f68f0b1e14053408780a2021a96cc2ed06314b5e08881d6a5ab1fcc3c352d385260c2a968c401098148ee91d80d8a59f0b6c90c52cd82324b22965c7f51003208440052c9812e0b9c07b479d80c603643ce881f0f0e01e40038240a58f0444962c06f05d203da961c0e301ea0c52960c039014d4afe0718318a57b49843e952b98a12018c20092b8a577018c95cc47308951e863d080d8a443488406c47a18f42498403c47a78f4e036295bc29306294ad606f80f106294aae06f80e525551dfe031877ea5671e7406c42418482091a958c3af14054abe02c8148a55b0dfc1dc52ab89f2030291dd23b04951f9e40d87e6a553037c07883188f63490c3d8522b802a0364915877aa54f205c3eb47ef903a1fba952c21905954a8e091921a8ffb1fa43fe52a187ce0c623c2c78501b14a7e02a82b3043208da94ec79f01b11ebe1bf80d90f5e062a94dc11106214a661f3836ca52f085c91c5295a4c21e5213dc37f04f5484e0379212a5270bac1e75291811e09ea947c1f106d94a361d783d8a517206c3ea528980b208f2918c059246149de0359276a50f203c3f4879aa50b028c941c7d7102e1e62940c2e9063149760498111057649723c0c8170f0149fe06f80eb2489484e1749212a4fb00bc00d823ca4f70c1c1ec47a58f4a036293cc321066d49de08a9244a3a7180c91f47cf8f9e474c18552598426496490c527586420cd2939c1f107a549c619383b7070549be29180f6a4db14bc308521781be039490b521b80da07d490d526b811e1b64934c27d24cf036491587d0a4cb207c3e75263903a1f1a930c81d0f15497e309820aa47f019491f479390421e4a92ec055017d496e04780670426493492cc27d24af1f14920c8210fa148ee92087c68f87019c92647858f3a207c3c847838ffa03643c287a68ef31f0c3e587790f061e1c3fd923a8fef1e8406c477f81b21e743d087790efe1e1c3fb923ba47601e292ac3fd24a7036422587a124a320743fb524f8f96205c3fd524d8426091a925c04f235d4926051830b0f26491e41087daa48b013403e5243903a1ea2920c81d0f4148fe06c87a1247b1dfc3d481588fc31e0c3f0523b8012112a11dc217047548e617a806f0696095291bc81b0f6548d624a8438a44b48943e1523380aa48c610b823ca45f207c3e147f3903e1fca916c0d90f5f1ebc915c8210f3d488691087a4834f02540d35229821e01f2913c12302c1489640f8786a44706c44175221848a487e3c187caa43b012c03e521b869a0582120c7cb01b21e0c3d242398472007412041ab812a06aa90cc213048906ae09581aa8fb30c2c06c87d9103e1e7290bc053017d485606f80e107a5484e10b8254a42301ac041520f803e00cc11b520d80a201fa905c09503550f3638f873887970f3407883caa4131c6c21692078bea1612902c71b0e95480e11082230e2d480638c86a50e8d47fe0598504a3fb06140dc51fb8e3e1daa8fcc2fb07b147de39787190ee20dbc3a551f5a38200d211dc055047547ce393876aa3e3081c1ed51ef88be10528f6c059047547ae1d28762a3d30bc414851e7861208141f04777884a00543f5881f0eed156636685eb099613fa2a7c54f01c615628f2c72707620d028f1c21b04320e628f0c5970b1e04d28efc06b022a01f28eec1270291468e20591a2a3b7048c0a451d98cba1c5a5b7c6890d2a2dba8ebd1d71b0611c46b951d7a392361c23a8d70a3ab0524017823ca3a7207c3ec51d1873e0e628e7c0df01c618428e6c72d0e99472e1d18762a393121c2378d76a38f01c439884628f57206c3d551c588c6199e32e86670e2d470e07480ef0069470610d821d0e2d167e398859f00e2149423151bf8e5a1d1a8dec52f01ed46ee2f88500a3731c2c38885a0a36f1cac3a651b580d601f2409c81f102546ce2f88504a3632a041cf8b28a35f01ac2538080a35b1b443b151ab8a42155a8d4c06b022a02028d3c06b094a02028d2c2ed0dc5468e04c852509a116962d2870d0b3d468631386250ec5467e2d0859f0e6246728cbc099080a465a8cec51f00e212542018462a3371484308519980d6147c24e846280ff01ac08b84a300fd465e273851d09a1465639185b90e75464e3688707232317e41d38762a31f17e43b1518d825204cc0e845458a8a153407b518b826606922b3c5650ace00d28c4c3050de5461e10f82ef04b9461629c853d16d9) (ReplayFast.packedGroup 6 0x1bc12a425d80de097212cc06f04b1095e037825684b701bc12d4291812e0a423a3c7190e8d161e38d858688c701c4231416180da0582042c06b0109030604980c0817f024c05f40c5812603122c6c71b0b19162638d85888b0b1c6c2c2458b8e36162a040c06b01011d2638c87488e9b1c643a6474b8e321d2a3cfc0952315069604a81a4834702540d141a9812a06a21fbc04f2351036608b924a80ff01bc8c3407d87ee01f485190dd1f36432403382d5011a084c80281db02121eec7158297036209f43e887d71042205c3cf879901b2028c01b8039008a01fc6ad47bba00a3cfc0e78d5a8a671f3c13e41cf82ea44e203ec3f700fa073c92682d70a663e0466c8dcd1f0e3dbc132808b052e084c13e8f15245114ce3dd8533240d1e2e8e0823e8a67019c0f2808d05ae01b41bf8213248e0a040b087d30fa21f5c06f80f3103a208440b878b0f3e1e6492c810501b214cc94292d28a6709940828067011a4b4c01c8297036201e4960846509a614cc2a9901ea5a7379c955c1751c6d496616b8cef24b23222942c29700091eee04682d72106347c7e98e0106fe04140d88039052e1eea92fc293046d489e0369226839f01f40e7924d9a7a3fa40ba90eca42f023408f81af0315073e03e81cf240f34c43e38fe0a19718fc01a47c782ea432a0e7c07d07ee3d5c0e7877d99b211167b781751f51073e1098067011e0b5c03681e506fe0a043e987d10fae207441088170f161f1c3cf87db0f6a11140e7812302c207dc3be810504ca0364926864d240e0f5c81192e70a2e407c80c919d2042404401f848300f1481e32680f301e2079416b830b0dba0a4c90b86e3035a45dc301818e8efb07dc06f812300a6079416b8093172e33bc6be810925ce03646bc85170c0635bc0c78593035a052c06092ab240d111616b808f04260dfc14087d110421e7c3e9881d0f8e1e2c3be81e500ce047c89981af19de0414132803b01b2493400a80790a0e19341fd844508ca118c80c41cf85ae023c109837f05021f44410879f0fa620743e381e500ce01b46538e7d020a09941eb80d9249a141c32686d71dca1b8c07080f1039e05827abcd1f1fa605d485541cf823a006c1bf808f05ae024c14091330fa206b441080bf0fb64b4a03ec3f700da01f47c79089217a02340f2837f05c2084c14087d7102e1ed479f8e17039e3fa40d89133023e497c75b41cf811a0474091818b03663ada03ec3f71eae01f494241cd839e1d840e652ad806e013c826825f05364922942c06d1ea6048c92fd27f02c13d4e7588fe1010705c4865407d80ce0b5c036808f04263cfc7a98dcd1ede03fc14b81df04fa1f44410879f0fb60364914825f04ce3de47d5804f00fa020c92dc117093e3e9c2858fa2a4b303fc14b81b100093d4e16b8213248e01b47a9825f02c2037c93f807d247a013c899811f1d2d491e08e8123226648f691e81b1035e36a291ecde7036639f27a9c2d7011e084c1bf82810fa220843cf87d3103a1f1c0f2806700da091c326923d052e0a546f38df50212013c06c86d500fa141c7a98e3aa47b0b5c047837f05021f4441087db2452379c07f8005036648f40268e7c800b023c1bf82810fae205c3cc9133000a028a914c2d7245148f60d68de70366476c73e522982120f5c1855133811e07941bf92fd03153d5e16b90831f02023c0f2837f1fa6042479f8e01052e06c413f87d7102e1e643da8f569e7f012c03692289e2b491c3e847bba50a09fa1fbc3f70f76428c86e8f9b21923cfc03382d5011a078c109900502124b8c7158297036209f43e887d71042205c3cf879901b2028c01b804500ff44ac035808300fe126489b850b22651eee3dd8f8f211242f4795808d03ca0dfc090806705c2084c19f923c8f774b8c3dd8f151e4a3f8490cc16b21953c5616b808f04263c5477a8dbb03ca0dfc07f829705021f5c40b87990f6a3c140d88f57814600140c54f158426023c03382d703d20cfc78a8dcd1ede03fc14b827d0fa61f4440e88210f8e1e7c0b1824d01b2399432685070dba01347d691b51ea703843714f15867e07a4109808f05ae0dfc14087d110421f8c95683d507ae39361b88ff88f770b5c8418f811e42380404781e506fe048414b827f0fae205c3da925903150fde1fb8d5b0f533cfc0b490048a6b023497f43f787ee347c790841982d23f4a1fbc4190126019c17083f7067e3bd47958cc31e4a02340f28265020a0dfc10982810fa61f443eb881d1042205c3e3879f0f761f6c3da824701b2193428385350b7e1ea47a98f0507ae0c2c36c8293052a3d5c78a86e300aa038407880bf0c2206b492f47a9820a180c06c4535811a06440c7811d023e06b4726844380a605221fbc3f719b23bd40b48f6e87ef0b84033808d03ca110c1bf821305021f4c3e8881d10421f1c3f19219255a0fdc1ea83708833106429a87a92112420c68f8f811c020b5c047837f020a00e414b827f0fae205c3cc80a324b306c47e947a9867e4bdc77a45358832496420c808d03ca14d484490831a3e3c8470082d706fe018c09082970f5209fa29ac1e5011a019c1708535217a3cac1bf8213024248f614087a9a47a1f4a29ac2e100ce0794046844306fe084c14087d3103a1ea43e3921904ca330c090815888873c9497d8d308833428c86e8f9b2192356c79f8e2b00ce)) (q (ReplayFast.packedGroup 6 0x4240da804125f53ac67688f4502de05a475892a31e493d5619083809e8b0b541098f4500724c027a2c16f1b524a8c0b48dba9da33b4490c8f252546020e0418eb09dc7136c0524ed1a61200dc8b99303261606c40208045209a099c9088ed125463d542528f449da33b8c2528ed0a2e74c240b58d7b02d600dc71b81b1008a4134133921122e612948a8504d82120a5c10982d504fa1f4c931904d255b461c1ea92aca613084c16a930126124c2e6dd92a31b5205c471b530985aa084c980816b1c6d46be08b91aea60f129490853058bea161a981cc89198601049518ca6a60304240d892fb852e3d4a812cf6f20223f82698c07d25c634c469e90251fd14b9e019823ca04b05bc0b48eb725463caa726c51f0aa134c6971807d1c9a34c48128eb125464bec792502582de3f82726d2e300fa43bc726826519b24044973902485870b0c160876289f7044c0e584fb01814bf61f48762a27b00cc21c4e4da5c601f4726913d19b205bc73292a302d23bd289ece4d00fa44f497e92a31ea305d40b48f50a5ff002422452458d9a491297ec16f25ef05d476f52498f9a1ff4226513da02201f4924913d021e4b9e95192e6a27b01f48089249254644f4973ccc302d635ea96fc2f90dc544f602991b49dcb165c6614ee18a0e3b74286850f1dc23b940fc913ca4934b8c812cca702e235ea808d0ef04260b4c726825f04ca099c9248de719de3efc812829701fe013c13e92a70f320b248ea9211035a12940518045202149261329248a5bb009411b52d386fa0f3a726cff900fa39349678e7d25464b46782816d20414b3e0b990208f67062c3d98280a58301e49129186a57b14b495dc40308c53936877821305a6023c9248de7052e03fc72652b3809e46d2957c50b2031207640e87d2a55b0cf41b8528587fa112a92cc4fd0185493636782c69c9b09f429987d307aa498c122833d1c99492e0fa92268593379c91e8e7d0082028a162c2c90ebe0b12924d2e319dd491611b821d0d9148ee17c83cea43b1b343b1513d85f203da877c07d21de3f4a895c497238943be84b90ef1d524a8c790816b215543be0b890aaa1bb044c27c80c2a193100c21d50bd805e08fa826c29705a6023c90e80070a653eb636782ca9f47010c1088f5381464a0c13e477da57a01e21aac409080e1c5a13fc2f907a101f603e833d04fe019c3be835521ba3e3c85e8e1705ba0dfc0f2808d04260a043e987d52482498c91b824d0e4a3fa40d880fd031e4a7430186dd0ecd308614982388fc701348da47c783660daa1aac77d04fe01f43f190c921823f841aa87c71a610d567058fe107ae3e1c0d88fad209a03fc0468c2105aa4ab490c8f2506aa3e8c7a94fad85aa097c7cd4fa3824605240a785f70ac2074c8e083a723d93e6e07f8043053648723f1c27f05aa1df4033807d067a023c10987e30fa64a9c9318245049a097c13282670c9a43bc7cd8f6f1b9a3de466c8fab01fa077c06c87a51f4e1b64283850b1f5a1b8c7d180e1093e4baa877c27f00fa0cf410982d50efa1f8c3e99263048a099c132825f254e1e643ea87e721de49646ad50efa1de03fc14b923b200a41bc89e81b1009e028c9088045094a44aa91dc0ff052e462c00283d7035a48f48ea8fbea1df379c71583d723151f8e13e87e3052e37323d5c7c90f560562844c123255d207693191868fc70a0413e837f052e38aa3bec27f00fa0cf4971877d21ba3e3c85e8c2d1a7a0b741bf821305021f4c3ea9263246e1f9c122918b04c209a486a83d520ae43bc02a8fe9103a3adc0b48f2b0246053c0a4837b0bee07243a28763058608e23bed2e3240e09fc971807d0efa356c0e7c1cf20091df610982d5067a1df41328cef19b20f5c1bf918b050249043f1477d84260b5419e91870f8a4904140837f0ef9420e39a836486d7047c899436386c61c3c1b54419a49e112a13fc07d067a3e04851908321120dfc16e84191c020a5c13f87d50fce462c1eb8fd2a41f04840ac44199f02428c0f2908305ba0dfc844807d067a024c9718d1f08323c840368fd307ae0ee40b787e31d5249040298123050209fc1068211052600d4907903ca3a707b48e9453385a614ca002c2dd0009487604592488f0b022c3c2424180ce090290bc0672475471603891c48ef301a43bc459f8b3e1682899c2dd226509ee047827aa40b024496851cd8e3247328ebc68723ad475602c91d4a3d301c496f51c9822a48728dfc07125b946de28592baa353022c96048218912472203cc06300f1062e046818a848b019c12240a78116029a13ec08f04f90636046818c832302340c8444d80d21132225c0690895028e04580a2897b024425e444980d21122228c06908a1113e034844e831f02340c7424980ce0922126c0670499091e03382468497019c125415980ca056225dc091097512fe04884be814b022c05240a9811602a240fc53b09b90a06047828089830244260427f811e09fa40dc719237d20660369244902b207c95947ff903e1ffa3f4c7e91031203e3f4880e8fe31fa43f847ed903620523dec81b0f79005641080148f8320843f6477b90421f0200ac77b0029462e1bf81e505ba0ee28c3c067259d20760ed9216902f1cac90047d78e5a48123e8c09723d11f3e38c91b68f7701648ee44d181321342063c093018d030e04980c284ab) (q (ReplayFast.packedGroup 6 0xdfc14087d324c6110c8c381c9067a1d8c0b083ef1b01073e0e7932f2009073e16d821306fe0cfc40e418fa59e39f20acc00500fa4ca40028ea900fa05640c781cf1a96001407c87e2839f03e416d821324ee33bc07e82051912014c92c81cf19864a8c0918d5b06fe0a043ea87e723160cf40b080f101e607dc6be876525f5073e93b87c7265e356a0c7c2db04260dac760806b01f2472491e917326450566002807d1c6a0564698810b1af105666778d311c6900160028445000a3aa403e86dd039e056475b82eb266205a49968f3482b301f47548005039e1b740ac818f01e203cc0fd87a902ea44e40e786dd031e03c407981fb0f5205d4956821300ce0dfc790811922e21ecc299851722c2164c2f282c88f534ab41098067200a408c1bf8f210a2e3fe480c85930bca408c28d902702320b2616483188a6b00f403c42c987de0fb41cb85ff0c06413459e875d0c59063e956821300ce14d40918161067a0b240ba818f1e4244e20c7c50722720b6c109837f05021f4c3ea92630fce09348c5864d031d0b26956811905b6084c033900520463c84164851b1dc914d695687a91ea20dfc16d8213011e3c1429a902282b34ab403e8ea9000a073c77081f702b140f632090ca9dc34ab416d821300ce3b842cb903d02ea44e48b08f21059214648ba82ed263940f6956811905b6084c033900520323c8416485191dcb4b6481341cf839e1b747708eb7a5461ece75b8ff8839f1b7416d821300ce023c95681cf01e2037c77281f70f6644dc89d850d0f4a4a9c98447b38426019c79087b302ea45b428691709dcb4ab40acc7a91ea20562336c66d0ce61c5a0acc21305b60dfc14087d32486056478241cfa55a084c0338ee10246058419e8ee5039e0b6c109806706fe3c8414085070fa61f5493187e7049a462c32687b3031f07fc8d2818e9dcb4ab42cb8ee51e42073a772d2af02ea45b428591609dc33d449684d8181e24c7236ec6dd02de4b3a3d9d01f0a1a408a36ed2f71cf90b261ea806d06fe3c8414085070faa1f9c8c5833d02c200a400d811d248e44cc08881ad01ee0c3405f418f85b6084c033837f03ca3c8414087d30faa498c91b824d031e180c36e917682b3048419f8158800b3aa416d821300fa0b2466c8cef06d6352c66c87b3023200148b98d5a800b1ecc08c82db1dc2076c109806706fe3c843e3828119861f4c09192631b023b9464481b1256e00127abc5f70ec53b9610982db0246360403685070232024c92c93009b0303c417681611b020cf4653c6dd04991ece6a58d79194e356c17582db03b6084c1f392a3198604848b980df022232240d892d30f653b86029805919123ac46844ca783b6084c0338f210a1a142c6be8d6f1dca1f1e10982db06fe0a043ea87e702420cfc89981ff23150dae67781db194e4c840b1930b06d50b2675482db00fa0b243e3927720791f1e08a87e323be0b6c10987c71dc13b067608ff902e244623e3d1df022a01ac8e491b5010a48f400c849d0f8e3d5c98790ed0b490b2603e8ea924ee0b22758c1b11d610b2616d82c9207b477c7b78e651ef234c46e681b51d610b268ef82db0426019c1648ee1a5c648f481e42c9a3be0454035808f239246d491e8019006e1f1c7ab82eb07ce4c3c1889303052609f492092a7253a1e6477082c90146058c6dd453582420cfc8e98534a07b388475890629eaf38ac758906e8f8f44cc3e3811f1d6236a2754cea91ead1036207840d0e2d1ebe04782dd0f5d3aa603e92771d513c8604782dd06fe499a754c07d23be40f410881151f023aa408f8fd302c606bc84b8f2122664c3c8515333a44a091a998cff9265f0bac996c3e726394cae28f8462a65333646988dcd01fa3dba993c14f0bee074a992c5610b09496615f92589c6b4c9407e810b1c694c966f38101203d4c8e991811f226638ac07e9004a64739f407e8da886d7356c1b58ca6903b20741405321994e06bc677531fa44a0912792cf2504914c7608c8318a637125c23153198a1a205298bc06d03ea03da74bc02f029137d61f687628f8f37d43e38e96a62b07dc0b0531380ba10f2988c6cd0d914c2e6618d4b25464c2c653837d023e1eca987d21b261b006c8da52afa55e407a985c1f505d60f9c1a683c8a6134adc13e530383b6078c78251bd879e0f441d091bca60303dc0fb8d7d0a364bee8268d80a55b07940ed9004a4b717d43b1521987a246f61948398a2e70f9c886c2eb063143be1df80f6a1db0bac0fc92da9e5707e4795504d8dc6409631c86c8a02315849044fe98c3614fa7d5c3fd089134c603591c880fb01f486a807d1a6243027d1c35508753d4e29792de9e8b0d7c1ac87169e570be48de4f25a49e113a768c6390d0134c603e8f9521de084c16a8ed1052e09f495380ff011e019c03e901103b606c498087a51a6200dc0228d4b220e483488b850b221a12649084ed180fa3e5403e8e21202201f49718d4b1d6f05d488c4533a2ea146c8b8407d80fa14cc7f48eb725463cac0b590ec9d6f3fa475b817121d93ac614c8fa29a6300e407d8f528a6734c403e90ef00ce0b5481281091d623e1c6e6808f04260a5c13e92411da239949518ef503ba4a74299816919b114ce16a8f871b9a084c7688e65052e09f43e99263011e04240268f25255a14ca792c267236a484492d8faa9da3) (ReplayFast.packedGroup 6 0x4d8601480e502c14d7e396874a9b9f06d40d78dcea6bb0bec378535b9c4a06c47fe4e5f9cbe06d46e35359835e06c46d15357836637aa9aac2ef043e095a9a9c2e926914d4602b80c2a69f28fc20f8a34a69b08941138716a697023c16987a4a693085c12b53478232155298dc40326354d1628a84010caa11429a1c655089d4d0607f810918ed4cfe3928768a67b0b9c18a533ba19a0b9c87845958aba171a207c56b0b2a103c38b532980da4ca27d1c05d1f454ce626b84d51b494cde18283d8a66b1b2c36684d0a6631dbc996c72d06e21d2a994c0710b491f5628584730faa113a941c297250537ee16982d51bf54c8e02c814ea507028c94192908317078c090818aa6434a54051530b812e0bc407b53038d9a1b128e4c2eb07a14466098920aa1db017411e50cb80ba00d2813c21105324a42811c63b0e661c5a78ac2d306163c549484f2185a6084414a827c9d8303d40718257003a020243fc52510fd25861c787d086370444061431386360384189495787760ca41c9494f8bf202f40eb49438d2a1a645004915922a0fe2498c6d50d261bba48ad0ed0c6123f631a8646919b05bc6af48a98ee21d8a427c5ef0b09054e09281a2829b054c00d814c887f409c4b0843f0ede213c4ab443f8122022c21f884f12ae408c31885310a8e1384498484f811a022c454884f037a04dc04888cd0b92250c95b894e919b22a4760884e915323344ab85f3087e22a44a7808d0122022c75b89430ac248242c28931082e138a466c091011a4c0c454d02712c217b488c8719119a1d8c3b88915011a023c454838511f922a681389610bda446438c88cd0ec61dc448a808b011e432c0ce902712c217b488c8719119a1d8c3b7895711520234045808f1e4245b61458dc2a1470bc41e848cd8d9e2332491c5630b0922a62f6902712c21c6449187631152075a491c09101161b3449884e308464adc4a148a9a04e25843b78957214622a405e8922a147409c4b08771122a3e1e045808f21453c862f681c1011a0244047892309961b342f185e11f0e1c4436182f30a5e1b8a491c09101163c1449844df8226155221fd02712c2137c3b78957087e250c8b689230b52462c4a7853d23921dc448a87530116188c30e82030bf6213c2ef85dd03821cb471e859d0a3a21fe2058462887f137c3a9843f2649137e491808d012221fc4ab8f2109be250c2f493038b92253a790c43f204e258479089430b0a1c347b7c6ab0e8d3c8643f89571e4222a47b7843f1246409c4b087190b521d8c36889310a9e107c29c915490ff21fc466cf21115121fe49188cd10fe409c4b08719226f1b3c3b148cd8bde137c4a1487fa2da04dc43f88cd24f20cec47e822d226d10fe8b6902712c21c6421f8f2111521b4498589430b064c8421f930b128645b42c18f2111521b4481389610e324c0c4ab843f1e4222a420b8923204e25843aa8771122a1a5c29e86d10c9608ac77286f3109e0bec05e82cea61710fc79088a90da2248c99189570b52462c98584cb129d4c8e26f902712c21c64990c76f26073dbc3b152fb8116023c968c233054910fe20b808b0122138c4984435886a007c21f516da642248c968894325f6255c2d4808b22da4c0c29e8e3d09ce153a8b6d32112464b444a192fb12ae16a4048930b126214dc2a7916ca643248c96889430842248c968894325f6255c2d4809101164544718853d22aa13b42a7530b8122022c71b84f90a7a45b2984c11301854c0e02b84f1080a10da790c08b011e3c82980c31f06694bee49192d11286137c048808d1d6e253c813896125ef1dbc96cc6070c59137e26f902312ad137e046809101163adc4a785eb126214dc20e84dea5a3023404892b7129e48f42f785c912ad4b3e2fe861ea56f17a42b18586a55f1bf432252ad8ac6162a1c2c3af07093b06046808b1d8206f2939c7350b4d499e39a8366a48f15842c450278e3e409c39c4343863e0ec41a152438bde48f62b08586a443132c0c75207851647428e9c5eb099617728e4d18b0ad2253a8d3c6e50ecd17262fe85c8a31702340488eb6a2ef1c7c39d517585e20f3a8b9c57b0dee1cea8b8c1470b1545860ce913b8ad2177a7b7c08d011e0e7c7b75139873e1d8a89bc39f11514466045808f074a0e9c48a90cb9152428e18282a2a0df050c0de50278d4221fa811c08d0122179c2f7894f1d6e250a80cc28b0d893f8614583929edf23f44668f5186420e1a79ac09101163c12790c2a5045e21fa782c53b09c13b96046808b1dc3080c0dd4ec18286233275bc55d0b953aa6178838f24e538d603387fb24a2487c3fb800d048d38ce04981d29c3317ac2f14d8180ae03026bec7930fe9356e08380fb020a3862698c271167b100423c881d88961f5696a80788fa706d405147c785ae0f5c1dc47b3807e0414138848500f11ea631c86c28dbb17cc0eb462f9c761954719462b80960302299c60d0ad2177227dc1ef0256068a222c6d10a05110e2eb879e86d718bc3a9862a85930bac18a4205822a07ee02891a6839f07bc0b0418f8ad2179c30385dc8107040402284db014d01f60d181a702661772002c07d000a481c7f0927701050566046806705c20794910400580fa3aa400280f902b201d4081810701f6407c6f38ff917da3dbc16d8213031e014c92c84fb039e3c149518123200a)))) (q (q (ReplayFast.packedGroup 6 0x7412a53ad8d7e1b0433d47c783be1f1a9d5c2d504811de63bc8246a7530ca49d3c39f07294e962f681d6a7470ff42348448a7430b8c123526181f6144c2e083ff09b212ec401880524c21e6c03c822f014d4e7e0a78149273b17dc2c253998896035c1235397809640923f7c50909aa12ec21287ef10054e468e18462a71714b423153778132025c36986d511fe18e4365533389e24bc620284d08baf175c905518f8742463a957c5c103214a0e1699282a41f078c90744138ad6104c38b524581ba036c202805b0069472e16d824ca0c7016c2588438898717ac2618532a04b043c0404f85874e074c36e8f7d824a482a4abc39d12ad2306460883102822102460c13f027a23027bbc39d0ec53bce2b08e5f8e6a1c5a72ec773239538a602692109b6b1cbc7b743398dfa0ce2669c231067115d637d85750c9124fe0e981d100a6030a49ec4cb0a0524be39a859c924f4abc19b48ed8bfa1712473c3a70da202f416548db80364bc246cc3b107b5211602b80c69067026404b9024904b1b4c377427984f200141d188250126025c36782cb05f61bba412c099012e1b4c36786c684f34e143438279104a062441989630d262222412c279104a20ce35086911101209613c88250e5a2222412c6870d26258c380c771103509e613c872b0d2a09da25bc45b0d0109e634a93850d0e062413bc699111106263b88748830f03ec01c8784800b001472f890311b21c8c9c8409fa66601e2002d385013e1dcc9af809f270220cc0029385116221540c385f1031225549b8884483134e0442a8185116202640498019012e00ac04a86cd23761b242a38639124a258c353868d11ae08fc1198f7c830f024c04a89370142061c4738954830f24dc07380e5012600b400c9371129210f41e98423076e38a204fc0051cbe4e1438088db126e4dc44aa88b1104a026404980890032025c015809511ae08fc1198f771be2418c82481870312027c04e827704f212da473c1851b89236e07480db0132024c2fa86cd19a51c060028e5f10660c9c4a488db11ce026404b86cd0d9218cc31c87010e52258a473c099012a156c2ae8e1912a9236e07480db0aaa236a471c29b1c0d236e9c280051cbe257449b8949005a006429d843d08464422464c099012e1b1c07480e70132025c82648c78a721bb245ac4012455224607388498056095241ac3330e2d20ce002938511da20be3b8935e800b4e149b08099105e224445a8005106a239c4199377012602540c2884911b602846da81bd02c606ea424c5f1108920ce9b888e3030a02640498019012e02547c28dc501420a6446d92451eed00169b09385105e224445a8005106621249b888c7271649e2424c0e7005602540c283271de60e0c19f82551efd00164178891000a397446445c38a8e18c2002c82f11224e1445a85c310662114002875f0ee64e1407380e507a60fca002c099012e025436487110bc60012422c099012600b400c86cd2731170e4178891270a22d449785f10bce1d741938723000a026404b8845272e2122002c3270e46039c04c8093012e00ac04a86c90c6618e412e8005124e02843808dc50b8624f434a892b88461912493c9270e021574495492f8eba0c9c3918099012e24fc49785eb129a4e5e2ae86c90c661c02497d385109a24bc050893f012600b400c843d0846387a45ac8b5270224fc2d993970bf217b4497894d273715742118578a72f0e947ccc0930052006404a814f03a922d69c083a5012602542fb81d5026e49e446448919122465445a4e5d846649d2669c503272e140246fc5f90a0122d641a83a5116922469c28891232a237c9b888e3030a02549ce48a78dc61b2a44fc6d30ed1224609f9172905f2244417889e913b39d472e81b11b4120be448938526c24dc44518099012602549cd882f030a37147ca8ef30ac2229c4278f990b7605b444c8cd32412128c44e84d71f2d229e4178095114e4e761008f66a7374e048ca88a6913f223c193937d113d4e6628185010a8e10ea9cbc42d0aad4e560498019012e00ac9b653938126025c9ac82c4a7234e0c431538f863e4e3609e8336a7030e94049809527014bb62b0912b8e624bb245ac8b5225649e29c5c8c326e204f446344b99cda06c46cc44b7896e12e49154e1585320a5470a5389a09a1b1a6f9cdf3052e414a419c82910664e1e1169274a70b397c1bb4e5b812e396c9c281b1036639c29c2ce5b0126025c6ce81af1bb54e0e3508738a70317cc0e951738b5645ca72fce5f074a4c9a9bfc6990c8d4df60a08336a6f716b49bcc55d0af544ae0498095026e05040ea85f711bd397e015802906661dc49b08e5f005200640a480e9005a1c642b0872d248e168c8958746a6e3026404a85e926e1397e4618e5f11b249e445a5377831e238a461d377027e04f44615377906605044224e5f9cbe20e44198327066d397e72f88b726eb0c7c19b4e5f805200640a480e701ca0f4c1db8e5ea6e716b41008e80a64f024c0148019012a4c9c0e653718ac6178a9b7c3190589196e32d8716a6db08f41664e5b8126025c04a8dc31eca06d472d536b81ce036c18c4b3d8a222cf29acc019005608f272fc093012a37866f08e5e9ed313642be4de1a6b239dc0d98de09cbf397c7b453698aae14029b3c5fd0b8d4d9604c809525154d8e3ae875f03a5) (ReplayFast.packedGroup 6 0x1840128039014e1e54931816925123f0c107941102ae09127a5c46508da11dc7a786271e9a3d2a7a7d40b189d3d3623280ef01ba1d8c36685529e9711dc23c846d08e611948bd940d22a913d64af879909ea01c4651846528091f0e16d87c289eb1e64036807109ea3d3c7a64f4381de03742a94e3f81de0374a0444f58f32120c03884f51c7e403a1f6c3ed235a0c5271fc07100da05a47a144f581ba119407785530d06257c3cc84f50c4a189c012940b251213dc3b18e3f27563d2c7ae83a710ae219618288649ebb257c011801702913d2e17d8265210d38fe3b18023002e501c038806d278a05b479444f58c4e11940389169090612248a5916509ea18b2313c0ed00e21dcc71f8f4b1eba189c98e90e89ebb01c49e290e50912439a7a5c77301da11cc23b8f4b0c4e4f148784f4ba1ea45e271fc46501de0374037806d00c200940828f4b08e611b423b90b104ca505c8ad91791eba4a242a99079205e134c27c803d03ba504471f541780da189c814941382d23d62858d0b10c4e42b27a5cf4b00e205b47a7c16920393d2e038806d1e9a3d3c24486271e951e664af846500e201ac3cc91d7282650146bb541380e201ac8eb8465282650146c6541380e201ac8eb846508de361ca02d40519e94f4601380170b0617c421b4799a7a2119407780dd0f32154a3edc77b0fb54d066bb84691ad937ee26c84ba8f331a0c4af93290f324d046fd541185aa083c14d94109bcb037400b8de4a8231e1405384470f2a498c123540f879235629a0c07100d62e6c5ca8469172537ee9d986270c4a37ec90e806b1a1a01bc69180ed0046005c9a08d4104be4eac432830510ae4fae1d38148a757008c00b94069bf701c4036806b1bf633040b58ceca6830fb498e4dfb80da01ac2348cbf02d633aa6a1c25f2755208e2b0884e8f3350444af86832652134c27384f909ee1194a05879927d64f7c1bd47998c4e18947bb88230f3218940128e5d23d9208e038806b23420fb46a18d3b08ea35023ccc3d505f61e641d182ce8f33503c035934101da01b40128291104637eca098799282b32d4686816b19c11e66037806d00d6010c05387990fc20c2c12f8d2319c605ac65b541380de01ac16a82d31a2537ee035934100e201bc0368061190e31dc63c8c8918f631cc6fd81dd04be14443ec540f81da01ac01282930522503c63c829518f95046232940ca81f0a5c14d8cfca81b4faca02d40527be1a9aa05c027002e1c6c21d44f5804e005c27a8583086d502627b8552a763008c00b871b029d392e6bc84d9191532960ce869b86520e52341c68327ae256434d868327ae0f344ac4ca399461224245916a9947458c246916692bf257c0358071194a01b472581691cf5257e4af868308ca328c9d8847328124ecc74c540980de3aac1308878994711944af846d08ee490c9f58ed492bf01ac4af93d7195611a4a048ca292bf1a0c035895f08d2328ca0485bb12b15026232924327d5257e0358caa8d07184c341853d08ca03bc06e807100d6257c2ab8d70a80f0e940a4540388d6359a4afc68308ca03bc06e855712bd4f2e388870b0b45349e9e58d2692bf14f49eb80ef01da01bc0358d211b0616d4a03895f0caa1b8c6c453ff8bb21842341d3ff0d0e500c23b873d280611dc341853d08ca4f5c07780dd00de00942ab90ad251241d41308884a8074f5ca0185b50b5225149ed88d30e6a4dd447554038a7a1194a0154078b6a16a44a294058e624f6aa01c0ef01ba01c4a0253ff8a7a119407780dd00e24ffca01848d280b155c8b1540388ca03bc06e80710aae459a9ffc47708f214f423280ef01ba155c8bd46838a7a119407780dd27fe1a0c23c85571dd54b2e96584508d0714f423280ef01ba01c4a01467f8d061c2c33f54038aae3b62a00c5f524794ffe23293d70d5d4ff623b91129edb11b48844de5839202fa6e5cdcb1eda06cc6f24dcb836a06bc6e54f0380e201b478181651cf54fee1c68332a7f31c7c3b353f789961b0a9fac6d1017a1412965d2cb09754fce1d791faa7e3100425d53ef915a08cc4694c7598ea325463893d38362324a63acc7518ee06cc6664c75836a06bc63a481da7da3522003c013000e20729e4c3a127912376036806b27a521c646e8870a7db11cc23f91049afb35f405253eb804e005c21d41898e5e0dbc0c453e982c633da9f3c72d0e914f960a0857ea7c70c1c1f0508780e201bc0358d1d207740ec1359086a7c3097c1308d40a7b303bc075807100da4f629efc72d27b54f76037806d00d6348c79181691fad3916037806d00d64f7465b81731c894f76037806b02da059c64c53db80e201b44a0c5610b4523764a0824311b94f662d185690c2143d698e90f4a7af4ca407780eb00e201b4308872d0ad2168a9e8d3d100da01ac65dcd4f02d632ea9e9ce4927a6327c036806b27ab058c65d53d380da39249e8c06b19cd39269e8816902de39229e8ce7502ca3bf23d5c7ab049933d60118017029d32b6036806b199233d40b18caca79f1b543b353cd876247ca9e5c25f1a85253e1d3894ea79317b40ce81d0a78f099c67f53c581da037418c53c3873a0fd29e0c5ed0ec54efe81f82691a154ef60b48ff6a77709941309050a77309049dbc01308a14ed61308d86a767005c012823ca76303bc06e8556a6db1d6c9b653afa36a)) (q (ReplayFast.packedGroup 6 0x53062ed8716a97f0cec19b86ff0df215f43218738a97b1cc422d859ca97708cc98054458bda0e84a2254b98a5203daa5bc39d06520eec1ca54b5814206faa59c055018152c610183daa95f15a493954ad84060e7c8e8839302f60eac77083dd01360bec16554ab82260302a54c22b066939ae7358e87036236caa53c09b059d5296a11857ca433069490c54a386520f1c1c954a1872607c40d2549f81760b2aa4ec7310e2d526e28e8556a93302642b385850b0e10140a28034a92f0804311549581e60f428b8c5f5086645c2a49c3a3115124160308904a9230bc4a47c1f1079d523609b9278a91705ec7a854898062007c0a745498a9203daa43c7190ede1d8aa42c56b0069520e39383b10ed15206398859ca8ff1cc4342547d8e221c2c2ce547b83de04ac0d254798dfe15eaa3bc203037d51d631a86890c8951ce29e8622a79f1c949e7547184be1962a37c72d0b3951b6395867aa8d72af41d88aa0a8d3104401887190e5a169c209832902c123b62ae88eca8cf00d419888218ada1c5a1f6c3ed1041519638885a6a8c704ac2d3546182ba15b409a545f803e08f2a2ec30f059d22a638c88a8a8b703b401a54598a8e18a2765c5491d8f10bc2824bcd9d7a3b2c3b28ec697872f345e1876517a14cfe36a933e917b018445e5457860e1bcaa2ac72d0e2d514e10181b8a8471bfc19b536d8406188a7c2c5f31f09498601e92609a63144469847af83ca1eba96ec51725b9439634590e4a5071d5c9b646578e4a195a3f7c3ff0fdd385607f92829be738546f947d5820e1f529d5c5312845403e36793aa814f010c0534df580ce403a312c4791be913d627a8624a55f079c957493d8bd624f2779c71b1de54d0e28c93429dc7040477147d380821f4a13dc2dd04f5511e2f69446a86b0884a1a53ff83e64ffaa28c1f321e9439e92190e69ebb01047ae53f58bf24fd2a27c68911f951360fc827ea2c317b48b041cf8256073a92cc11324b14c3e08a930ea3d304548f451a981f646a22ebc1f30bad512e3b7935e888707cc221544988721612003c655000d511e0ce85e0a88b06742ef871507315106046808f1ea150fe2978d3d85e603da684cd3d1a12099482b4d3d84be098469e44e18a761872150c2a10122022ca1f84e10a623cd4a20875d0ea218c2a21c1ff03755106045808f0d9e4b44452543fa5f61b3c366889aa87b0ca41b2537f84624dfa150c2a10d9e2234181885e8543217c045808f0d9e223411782a0a8771a3c11788fca8730ba412d54378246006c018843b280210e2a1ac34704b150ce10b8258a8631c4c3405335a66a1b12a17c105000d50b638a8368a8570ff42264779852a48a2003c0070ef150a6297942783f218428e5c21323954d5e02c81509ba337449ab8f72a84b04641b5542388e63c0a8ebd1d70d221a8451d51d7947a1a4c5b343ed87da475a651c115063120861f68d87104236321f6c3ed1945508667b8ccb02c632ba519c423084228ca2ebc1330bad409602584a72049091610782e1048918ae087862aa83f158c2ef541d83e6054aa0dc1010a1e1e12a0cc71706aa505e31e8034a8230f4c1e8940d873a0e629c5c663271540ee09985db241540be81d8265205d4ffe29393fea81704ac90d54098d9a18fc26486c2a80f501c117823112f9501e4b2823312cd501600f8405273d500e091834902c14fae398867aa7a307d41e853ab85160b1a9d0c6d50ed11f0623d84db008a040428583fd27461fd492887c1101610942d6853ea5bb023403481e70f064e8a8bcc3fd0a16020c3ca9251089143963908738998319549d0406180da4394660806122f211dc8d6c16f1e1145e6036806b198e45ae0b88cb2a2d317e40eb51658bea162a8adc55d0af1453639983749a87083c6a1514b826e490a87ac5d9034943a694892a726954396030816521c937460da81af1ba1439e03680710b4a03bc07592b70c214396030816700d601840b18cf2a16317dc2c65087860a0f82781cf0308fe12148b34f03a28e122c8a64cc180c2330484381371e05421e030816f198141e62f58500a05f098482a5027802e4b72660c07100d601840368cc102c633b27aec1b51eb9403e047821300293d7607e80a49e9f17dc91e4f4b8bea16326fac4712805029e14d80a687df0fbc6fa47e98fd218127a3c20f0489195e36a86569e471b541d8933e9c7f1c5438785a680c301842fd932892bf11d42408d628f331dcc316468388e6446a313c489221d18963129149091a4532312c483090a45aa27ac46d08f211dc8ae43ed88ee11cc23c917a80c311944af86830f32189c27a847308da11dc31280610c621194239846d08ee18947a7862701da0374011801707da38fc3b18f43280e0c5a1f6cf4f01de03b406e910b263a0fb42a94625a7a2456c312915480c31e644af86830c4e18c43cc84f508ee11b40368061202a05a47a34de584260902030c95f0d061e6427a84771e9601bc036802500c23cbc791928904ca3c647a18de51b7a0a6c42b4f438046005c9f540618f3213d423b806102d23fb2432c2db204d01863cc84f508ee01849ee41579f0606c470140618f3213d44af8f4302ae13e4149806082af1e64132895f10ca055a7a6c233067521969d588649e8711947a1415784ca215a030c47709a601840b48dea80c30b54132810508ee) (q (ReplayFast.packedGroup 6 0x13d46b495e51b19590643f932b09fd58fe0ae93caac7b05742d195f90b4158eeaee95e8ac731c5493356378e1e4542a8dc3a1012a025c07280e7237a546ab1ac10f018557062f695c0ac670ebc557545b81ce516ab18c16f02c632e2b17c7130e160d9a33ac6750e2d58b61d286dcac5715742be56298bf618b2b13c1f9079d5706ae085e30a6607cc07b56258e661a02b11d17503e2074ab10c1d703a60494991561fa12209846a25541806a06648a050b38e6a550283dd07b1b1a098485953d58c0e44ea724ce4919ce4f5464f561d8642584ab0dc6f90ed558663b2905eac2f09d47aa48218e62208285dc095012e0e6285cc3ab29a9412e3aa81d691c742e447190489c13431486b82971c49226642d8077113137ce6f990bb1c120a6c8254b2f81322cbab0ac61127fe42fe0fc8394a09f413c85f8e1b0532416a827d04f052a0a6c707504f9bee0a5c8275613875e0e0ab08c0db01ce0c421b2c37b06c956ce0cd95b29cbf15a472f560fa5f21782b04c0f52c11583617382ed0d89582e1738290aa9b037caa6560981c60c42771c0451dc542d60f8920a965f101401a4b2d965a2cbc2d78b36965b16ac596507da0fa363c13090b4ac0f46b4b02ce81195605a472751adac0646b4663560382c60594679560188221342affcd4f21ae099484d55fda7b24ca2afdc2f504ad57e62958462abef0ebc1ed55e588d635ca88fd0ff223e1d9489155c9832e177aaa7c03d0fa94eee39995dd0e2d4e46ae4954e95e70ebc57952b188064e42502d5e5256228128c0d1811a024eec81c4b2d8b6a2cb2afacb51075e2ceaaf9c369025e1c5aaf8c1f90b4957be07080df079d57b686b9067052a4312af5c3490b4557a639a8820abcf2a142d58a82abbb0cacaf355b780de03b4adb50dd80ae4372543ca87153216a454855cf81e6118a8c1c5692b814606aee95cea28b460c8a287652301579e1968034abcb0ec41db8a14abc7018443555e185ee095a5afc5b30b722d7aaefc7670eda1c945a283af16b5553e59483b7160d547ea8f954f16e95776135825f1a2d576e39a856d065a1c5aaecc5f70ace00d40a28586abaf02f446f55d58b562bd2ae9d0ff21ae0f5c7fe55d1875e0e02ae7d085277634d2ae6c33306a9572e02d814e95ff2c841db8afeab930ec41d78afaab8f057c93955c58be6521aae1c12702521c5a222c5f9088957062f685dcab7f15ac20a55bd86420c7c57b55bb824a074aadcc717025a168aadbc06d01d60f3c1b155b58162074a7c2c0f701623e12ad9c5710bbd56c61d78ab0ab5f0ebc4f855ad84862a72ad5c5a922a943be1de90eeab531b3c2f98e5cab4f0e9c058830f0595009e00b802700d601c421e84aaab4b16cc2dd8a82ab4713ac3b155a18e6219f2acfc5a3262a1672acec19d0bc5566e07080df07a1566654d823315dd565eac98a889c2b011470a558b8846562aacac3710e91531611994c4ab2708bc52355918bf60daaac7c5f30c614806395876f240156363b785c2ab1710845ae45438a96150c07b55898bee161aac3c31f2b0947be21591eeab0b55b42c35583863a0cdaac0c7310e2e505e31d9416aaff16cc546557d8856162aabdc2332ab70cec19a81370dfa556c2c5557980ba1e2a254c45b095155de2b48e18aaeb15ac31d949ca50f4a1c29f50e985a643a2ab9c81b0d4a2baaab8c699141d55be05c9168aadb04dc19b54ed846253b2ab5c17b03a142f602c90bcaad316b430f55678dee171aab2c53b0c45558e2d6814128f351e419b555f860e557aab0c1410675557e34c86eeaabb0c14a92555b882e1922a70d4e10ed55566392876a8a93090c32c45418a8215228a8c5a10b4614ac3084e31883a45548a884d71c61555e29c84dcaaab07440e9955380a6053aaa8c31f26f9553e2db8b60aa9b03cc2a8554b8b622b42aa4c5ad2985551e18283031451551618283031455550e18186eeaa8315ac38b553f840e187aa9ec01d005e053aa9dc30713cd54e602b81d4aa6f0d2c1c950a38732428c1ca5535860a1bbaa99d52f2a6329f418389e8aa5f0c141818a2caa5b14c4a95c5fb0c3954a60a0937a896f1cc425b552788b64faaa92c20707c150f61dd943caa47164438b53678aba4d9aa90c7270ed1547e2d685b116c95476181829ea7431c9c9d053698126026406d80e926d1546e04a802122815466a888392aa2f14ec29e8acaaa1b14eca8655158a761bb2a89c3a103a145061ca8397012e5442805c095012e0e5a803d0072282186c80550078c2e18548035143a01244fc30c9142aa230cbc1988034aa1f470c0728610aa1b16dca61543d8e6a50f2a85c5f7264954260a19452aa0f08b498055058466192aa81c29b0675540634a83cca9ff1584a3754fd8bfa1daaa7dc2030c3d53e610081b8a9ef08cc11889e8a9eb1ccc31e8716a9e708cc11889eca9e3044405f54eb8e221c34a7554ef846227aaa76c23313cd53ae1288684a9d31c4c1c954e7880a539602d8438a9c704dc9ba54e18df20cdaa6fc329078a0e4aa6ec20311b1536e2f4856329b3017402c858aa9af0ec41ec54d586020f62a69c71906521cbc38b54d186520e6aa67c2312601277e119823113bd47fe2fc91fea99b095434054cb88462b2aa64c05d0875531e3fa93a2a433069490c8396a3f30eac8fc54c584622792a61c2070c45) (ReplayFast.packedGroup 6 0x1abab73c7190d5d2f4eb7387590eb61d3c38c816702e205ccb7985b30b722fa45e98bf1170a0dec1bb834d07ea477c08a8be3010a5c442538630ae2708bc53257118e36292c1188adeae130674a5b56f382e605c409b96f30eb21d6cb8881d6ade75c24b795711a5c62e12b87d2d52cc15c362fd8620ae170a2c4ab57098e3216cc0a0813f13355c1e628805d2de95c1617182d518695c0e107970185aa091ab7fc7f30fd55bf6278843caddb12bc25896ed2df713e46c04d7d8202598426b8d7cadf318d432256f793aa050c5ba56f58e364322b79c7190e362b8c09e89ccade327340a0899aaddf1a245bb56e7adce16cc34c87192dce050450056ed8226043c25856eb88b65ba638c96b8adcf1a6438c871b0d2a293ab72c73306d95686ad0947f2dc7116c35756e18e4e0edc3b456df8d9e1ca631c86c48a931ca42a44f578e360e9c7ab56ddab8600d2b6dd41d0bb95b6614391d0a27b007489e435786ae0952063c053018d0e061c0923cac77116c33d5447ac7600d285fc4cb288d0d061db87230681423e0f990bea08b15a4b00434184860d02693d0451a4e3442822d04504ca098482e5045a08a09ac847432386460cdab6bc30713c943ae285850f21d51f6e08282d3042200f414a826b06161f6c11a56d58c32082ab69c063020a0b4c9724f9b87ae0b5c7cd56d1806600ac012801d07425462b67c71b0bd21d8ab63c5e70be60692b3bc75d0ec20b2ab1ac5f72ced012e025963494bf297c11889dcad77158491e858500b6476aa60d2430bde0e0602d8584864f0edc19383809b8b53041cc4637ad8e5aec6e2441b8f8a1e4c053863708361912b66c4ed00a64c22b65c1250252177ab64c5f70b155b1e0da8dc49b8306d40d78dc0960b2c9c1db8b04800f146400356c581f601e2b61c1df02161e9a86cd6c320d6436412f909ead875b0c136826321095b0e828826720715b062fe95670ecd3dae20f86449b9337240d981af1bc537266e481b51ed5398e7318da69cb339646cd56bf9da21b8a9a5cd9f1b3636546cb8da71b52019c8c381db0212144490f934aad7b007c0404e799b5a39a40d88e809cc339840d88e789cc739ec0d88e629cb339640d88e6e883336946cd8da70a32083c1fe8469083137166ef81af1b895aee0d98f66ad731a5434c868914b55ade500823313d92976118822f14b95ad61db8de09e7322c411988d69093212407b4f0b84ca38123efc20b0f7a1f7a65dcf39197532e665c817502d23cba65cd6b5197132d665a81751e155ad60b58d40996b34340b58cb49e7305d40b48f3886a7096c12b835324055ace8e092889aeb17bc92185810e361dcc3168607024607dc98a873500b6026c6ba81492d630e940e956afa69a0a426bac06d012a06ac0d2839d12ae0eec194934d06aa550203ec1f1071e01f26b7cd750b8235bab56c52725e15aae10f866504ad5aa62df81a4ad4f197c38b56a5ab860522b51c2e110295a86200851108955a7e06f80f30aa55a762f78630ad2f006cb4b4383864e0e0ab4dd2c912ae0ddab18c1f30345391e723963119395a6608b86309b87023c0468dc29e2b084414a8f14ad2f00c421c55cd806600c4ae647f182c636823cdc7f10f355a56027823cad270e9c36795c4ad23045c2538557272e153c28e8502a3371dbc318514383ee466a803d00722855a3e10f82ef04a949fe091927f02c15a36b33825b025e03c40b05281822a4a02b45c04d029d003e71a844b001e004c120568985da4afc8d24fe988de3fa236cc4cb1c3117fe36c85ff0ecd5a1e17b825aad0b0e742ef85e30a4e10148779140ad07017411f56818ede206ab3fc2750d8d59f629384d0acf71c5438785a0acf32a442d68a98aaff16e4abf48a98d9a22a2b3bc5670b0959d626785dcace715b42d147d9821a14343ec567180ba2cba26fc4ed09bd469e8d3861cacdf1dbc3a3566d8caa1944889542f85aa50bab35c6cd231d59a60e081a48f43018c3d05667a4060962b32c09701260b1442d56638a2e4e8ab30c51108021122113c291044e1b0ab2fc12b28a15976089851d09da030400f84d09c8f05bc0b48e46a83f14ec3104f198bd2507a785c1691e313a0e08280789ca318e480c4cad80da32b47858e8302d23942785c16502de3c2ab2dc72d123123760a788dcacb304341f0519587420e52873c4b50d8525160a1937491d70c841c14341864e0d02474c46d22b1234e2fb91ea91671cb44a288b311a61cb439a88eb063e55b487348b3928a1cc439a870d01de03ac45990e511d24ca430885e92b0d33d62fa8584916721e48ca88b2928b21e44a2806d00d6008c00b85b9029e581a4a2c72d10f201b4035894519ea16b4b0353e982ca4fa24accd170caa352243cc87927ae2564b2bc6a107993f861cf8fe0acab406414594e8a0331b3c80c55b386da1c542d1559d8cee57823c0c20f0f020912a2cc5f128b1111605e8444ab1b17c4ac654058bda5672807c39f201d029e07f80a6927b1b3449e47d381fa1f4a9eac5e727a94d162f695b2924717a4491441188225012927c655268a493c12544198caa10646605503aa060f82b29c30f061a03dab28c04d0101593e0a19278886f016c21b564d8aba592e09f857aac9317f48f9545d81625172b23c051242138ce04a8e32ac8b024c04c8502ac87025404c85e2abcb))))) (q (q (q (ReplayFast.packedGroup 6 0x1d240c4802101b6039c188826f04e2018c04c80930112006404b802b012a08dc2de905120ae3dd482a8def208e095c1a8834b0a22100423c80fb0c9a3c44829844b03c60b743c1484983fe04f473944b98972395a414cdd71ec206cc73647af83fe04f4736474983120cf401080e701b6026404980290032025434388670f5e1d241a5834510c2212445388630742224441481490622216c0ff813d1cb6540c9a548a780421ebc07380e525a5212607380e521760f3a3a4c72f01ce03943a483cf0eaa229a3d7c0210312025404b94d110c62184190956d10ce024c04a87af039a20a23d7c097012a07fc09e8e551ce20dfc73b418980420dc40c445bd81ce036c00c802b062208dc45a41898d0e4f9c07480e70132025c3a8938880431a1c0c482790042039407480db01ce1a1c0c48849012e02546b794110e261ebc2de48b584d209c413790369157144445a4181a4a259820bec17d030248aa453c3292175224604b809506524742444c1b31bb122069e98c9490cb372c73148558126025c63e885518f20a5463f4855852e0a6467f48118126025c6f947af8e1e50c21abc093012e36746cc82951b3d08fe6cc86431b49027604e80db003246d204ec09d06ae039c0728687047e1ebc4b188ff03120f3c48b83af01ce00640158257110208f468c82631a051ebe11f809d06ae219434386530d1e222407380e5005606241e7825710c633f468c423f813a0d5c04b8095065247443d788650ca60064015823f06ae1a3c073802b04ae218442d823319f51ebe00c802b012e025419491d1047e255c07380db119e22ac119825711020c449e38cfa813b0d5c432809d0ca6258c3d78099012e1b1c3a888548f5f039c07486e2813b039c07486e301ce00ac12e80991a3e14440498c7b012a334404b8d1300d20394694864f0d8e1b2c36786cd0e2622ac49994111022028404e87af1a312156343881a9023025466880e5005204840b08cb68b7b03a40738099012e229a1abc0e701ca025c04a889106ae1c3c399941086af215440885bd02aa1a1c1ab94650cf50d5e3438ed11122039c015835711e5215604c80952e5e224449b868710aa219407480e701ca036c04c8097012a4be43ae87530bd61cc46438555209a189433f867b124a1c4ca068748926f026404a86870bce178c38687110e2a19ec34088f3a81a03a40738099012e1a1c82687510e9209da42ad371013200b400c80952aee10f22dec64d10ca25542de881126e216fc04c8cc3080214440498c73005a006404a856908a238643fa843d100237ec65f48118b7a03a407286870c2223cc3988941129224da2dec89110ca03a407380e5012600b400c8097012a1a1c398859112ba1844479861319ae252449b85730b0a48f421c92a308ca16f46468cf319ba35d40d891bd10a916f604c85bd10221fccb308d4a92931a1c34b89250a8e12c249bc94910ca00b400c8687087a24dc2578423124a11d46b4495d81d2036c04c8093005a006404a937125164f5470c8753087a1d1c257894912ba24dc49285510b5238c24aac9550d0e2244072802902c21ccc1ae8ed092ab19344328099012a1a1c6588cc91986170428b84012596332404c8cc3012a32c42e0809318e600b400c84d309ae13646628cbf1a5a10e469589549a5b0264661809318e603a406d802d0032134c26c8cbf087248042aa4891912209da641d251089523ee3fe96c291e703a407296810c21224634388f30e56224476848f3812a025ca68868703120064015823d190633f443188b711e21a7c11888f3240223ec1038ce099fb0064015823d012e02541d788bb10ce08c467e4c83803200ac11e80970126320c6968d0305324dbc68180e701b609b418c8d36a6df039c06d83192cc933f6667837f19f935be04b80951a5f0e741cb4d2b8132025464385e098fb31f467e829b1a55321e07480db005a00642f393710bd6155421e84ac90cb1a1cb9688651a92321c66bc75d1065321e643964312aa025466b80971a5e35bc398938512064dbc1bf8d58a70b039c01593850e260ca4a665385972a18e438b4c8781ce039404b80950e1a1c4438a8681270a025466b80971a5e35641cd8c86a81b039c0728097012a4e161a59410a6df039c0728903079e06149c08854990f0dfc48148658d0e1cac43287490ea220ca432c09301ce036c00c809700561a1c4328189047a341c9b78093190e025c69782992c22216c1368d3a90cb1cac32680e7012e00ac04a868704aa1a043898865281a4e12432c0e70056095468e80192e56025c697826310ca495c3e14865812e34bc109809519ae024c64380e701ca0a64432827b06fa503ab96c6892e5935be07480e5013200b400c80951ade4be430885eb26e224dc21e89490846358a6b7c09519ae02646b789552e5f15a42f2572d9102039c00c802b04ae3474131972b847a341ab18c0310ade3864b1885dcae530e7c15682eb073207c407b572785160e7c80782cd2e4b0444060571f973a5c7c632572385f21b12941d28315c55c1e239847f2e0d5c862fd91d2ae0f5c1c62c571f88e63162941c42315b50016384875b0056025c00c809321764a0c002571d820e04146174249841e0984124571ba5aa113ab8cc9fd045e29a2973c05d25ce10eab8bc23112f55c5637e8334ae231c6435456f38936) (ReplayFast.packedGroup 6 0x5bf46cf965f18e2128cb978db1275e366c06f81f523be368c6cc91b505c2083c00f9199048d128e3e687fd2e625cbc6d8965f18e24ebc6cd8465093a128c6d38da50ca650aab7ed72f1b62597c6388d97275e366c0ec826705aa0424b988465093a128c6d38da50ca60ff400792492df9466632686532332369ab98d65f2e5a31c2b97d65f18e2129cb96c0df01095cae0818d96813f09a4171809eadfb035c9d78d9b0ca6145c1258daf03ee07e46c9833f1b455bd635f8da8ad8704246cb53afac1e597c63892d3275d488e9118da293bb36746cc8d9f058a0a544ee53af81be03c49d756ab862a367aaf8c1f52be159e66d680df01e2597c6388d97236a05ac00e8d931b4259e46cd835104a959e66d6965f18e2365c0b58d9303de365406f91b5009e01441709679047e36c2b41c7651b4559e60ba8c7103f63694042849f094e369c6d5810b25b9597e6d681751b2d59461548314ac23041c3d0560f9b2657566cb95c982d636b2abfc50907fe12f2abbc49f1b614e8e285880b24a24e8aa8fc49d2d7a4662a68c6e51b5553363738d9e8f571f343fe942a802312746d5400d8dd636aa005c1e900ca0cfc00587f7247e498c008824c8017002c00687aa83bb07740ef8d9306ba368a9b7d36f1b5548969128078a8cb365c63881751b5950c60278d9904be17346cf5429893e0212a07c49f0cd63b04231540d8032026406d80211b5236c404084a71b56127c0c08da6a7cf01ac08a80f6a7a711dc6d653c79b2a0df40d152cd811e0b743fb5281a44a092a865c2d505b6367c9668d9c90070d5486546dd8dd636c20c0d28102161004034850901224f1c6cf930f0302200c3fb81d903be07840ee81db1b4636bc6c98d950a121ba46d984c10b7e51ec0d5942907421b729e3c2052672042c2848dad1fd20604405530f85a20b4c16a82d91b3a366cb558db2a503119c6d2805108ca4842110c21f042e0b146d5850b00d20a4c6cb810b25020e8c166875d03ae088469bc3e71b41088610f8d9d011e0884106802f1b460e4c98782dd03464a7469b8d94a503087c10b928105894e4e2538084a70b01ac96292c91b36106481b8d9ca6df1bac6cf534b820e01e2987c1df1b2d4b4e1a88da0a5971464227522386963682907c40107fe369c6d28499010d37960478de481b303648c8c6e71b61415e133825f04ca36c46cc8c710dd203646d54d198caa146492892630896004c660409f8ca23464001c003001a027a82ac1d903ba076c6c98d9502561764b2f920b074245a223ac1f502c2006c6d6846f08ee11d46d58c71235e36c2829cd9703b6073c6ca5037a06e36c4823c26323be366281bc5cd093e369c1028da5022a023c17180670caa14641fe8d971b424c3c6d1808508ca129c22588fb1b553f7e01086e50dce36ac6cf82eb237d1f7e32a83fd0a3211423d8d22907ae077c3ef418ba41e1ec40c5465b8cc2196a7bac49727153cc61d380b103ad3c2e7858d6908e64552785c46708da360a5afd51f0b762d7a44ec6191fbd18de31b889c9e070ebc50d4b05960a0ec41d78af89cf33ff4673816d1df939ce9c88e73075e24dc1d895d49ce72bfc2d58b0396060edc5924e4182da05cc0ba8e40990f0e7c6434e638b562b142d581431371396e5a889bb02862b22719d57f2cf138c62cd87169c3b141402f85f9029938660af8dfd8e6a16824c0cdfd130205044be4dfd827a04fc5324dfb8bda57226f7c5f909fd372e6e58edd09b236aa6e5c4db09aa36a26bacb931a3e2e5a689cd13187d352e00f84629a6f490413d4d2d8e320dec5d44d2b80a6054268fc0570e36347a693c05b02a1347e20296fc9a330b8c134879c9a2b1c641bd8bc09a272f4c5e04d0397a631a267ecbd3178d33ee67d86510ca6316a67dcc190c9e303a66bcb9b17a62e02668c37b24cd332638c837b171d331638c83731881330e02b96f4996332c4835909f04c2354a658ccb104d2098c6804cb1a07209bc68b4c87a3a207c41c94c7f939605044cc4c7d98fa321c63f826718f5321e13482711bf931f670e8f0b191d31ce0f985cf034d2bce7da826919c12576137826319c5255638986bd2821252638b838b0d9124de1d783b115ed23fe47f8207040225b247fca2d03fe25da1abc61106ae03da479c131034522d669388ff116a23cc69388ff116a33fa499c1172ca124961d88af2922f277c4f948ff9a4e09b413782631a2923ce1338cfa919f081cafb48a788e6119c6b645cd822a0212277c4ef0b9a5ab244cc43b00665a0a433c01d006610ea431c561293920461d7881090b7050c19b485583fe06e2426cdd11cf1008634a802084ef0c849be4021804209da41ec093012e3eb21abc0e901ca026404a960e804303a40738099012e1a1c010881b0ea21b8c363402180421a1c40d814b8ea61d5471940218e56216c072868700424dc42b0874722a21d4cb5d402190ce036c073831910ce216c00c80290296230c41e8021005608f400c80db0102024c04b82c510aa22644318356907b025c72d8e71107a081c4264855812e024c16280951926325442a922318e1219e34387008043116c010486385320a5c746485b8d0e5a0413b4783873a42ea3a4c6cf106516f63689190862308ac16241899fe605a4798409d8d0e11e47814021813a039c06d82770042062418c93928313)) (q (ReplayFast.packedGroup 6 0x19546a18d990dd203646d5409f8026019c0958d95011a03543fb92510f4a487c04f8da70caa4edc660409f802604ac6ca808d01aa003c07a812f025a00c45d0809f08ca47146d8848d1b59027e3ce87a1013e193401f8db12636369209ac66f2d86006c09a8c710dce1ba46d891af1b5504d600980670256365404680d50fee165c6d393d31a31004e09584751b29003e6cb84511b6619bc0958d9503b611446d986d5026a366c06a80290046076400980f701f209046d3800f1b5212fc097812d174237946ce86c11c6109062288db3097e00a401181d9002603dc07c81351b3604ac6ca808d01aa195428c8d9703b638d49dc400f88a236cc28a80290046076400980f701f209046d181351b36019c0958d95011a04b406a811d001e369c0ae91e107a636bc1be81e7245a4aba007c4511b6604d46cd8655001d114600986e317420764095812d025e09046d184511b521934336800f1b4d114635d86bf08a21c5a007c4bf0052008c0ec801301ee03e41208da3026a366c0958d9501aa1444007847583b6365a007c08d242e003c19e8474897f00a401181d9002603dc1208da3026a366c25f8db320ae367c6d0834d07ce566a25fc029026a366c00987e91b6204bc0968ba10cb61b8a228c35f2821004e00982411b4604d46cd812b025e372c2288dab1b66148428e85e5097e1f44b958c708fa336546e58dab0a3a36a42908daf0b82147c6d98d970212367c3e895c90cfd1f466cd8dcb1b56147c6d3865514a512fe82b8d9f265e3682009c2411b46004c6d0834d20a5004e28380e30482368c09a8d9b00ce04ac6ca808d01aa006c3d287f70f4e487c92888050fa236cc25f85250a3a369c6d586550fbe004c66090571b3e34dc18c47df8a0e038c22591b70fbd12fe0958d95011a035428381351b36019c3d388050fa212fa3efcc7108ca020225fcda91b66141c04680d500ce1e9c40287f724a212fc2e08daf0a5614846d38dab0caa10042258539097912fe28380310036130425f840107fe134c6d38da508721264a3247d18a0e14b429785291b4e36bc3ef8da8848304d46cd80670256365404680d503ca090422887d10a0e14b429785290f4e369c6d78da9100a1f7e2e092048fa309040958d95026a366c097812d00522e843e8864d0cb636c43f490cb0fbe3672865c0d504260dfc3e187f18f8a0a0692082808fd3076413382691b3e4f9c63847df8d7a52723e8c6e304811dfe35d8e3088a3008c01481d901f2372c07b85231b550906011802903b236cc12080f91b9603dc6d585210ce909066d9812b1b2a079409a8d9b00ce023406a866f0fee494433c8da70caa1f7c9a184511b4a119400982412c8e01dc63846798b2e19d63b28dae8cdf04b4095851b0a3236bc8f08da6826b4b4c09a43c98ce219e438b40d79742035c6d985190c9a023439887170cbe36c423c90530efd035606a83c924460cb45d082e505ba36cc6ce86bd2bd10f2606a82d1026b00bc12a40d78cde19d206acd9b05b636741708da307920e3c01880290046006ca8882e31b6600bc5d086bd01aa36bc2b694670b3204d206acd9b05b636741718db30d7e36a41708da307920e3c6ca837d0046365c8658dab01ae035408e86190b824abc3f487b68793366c16a8d9f03b200a416887f105c2368c01180f705b636741718db3005e2e843e886bd061e576c1e447f19b360b6c6ce82d51b3e0b846d182e31b660b440ec8ba12cf20f4c1e7832d1b2e0f9c35e95f306be1fc46c9567985c636cc2948da90a5a369c200852f1b5e0b6c6ce82e11b46035c08e837d071e36542e092af0f6e201426050cb85c636cc0ec852321954b7628782e50fed4b36303920aa4ab099474147ed8daa18640f085fb1b4e0ff428584651b96076422587f90fda1b946d88dad0c0a1b6c3b285bf24aa4b746d1808f1b2a36742d2838f0355320e6d28da707fa142c034809908ca372c0ec85272cf236cc6cb96bd00d604549f392c525920bac6cd8d9d1b4619540ef8c8325995af629884aaacf3149c29881d905da4f9c255565f8a5a076417693e7003200848f48db0a543045495055c9894e0464042526f85da49ba92acdcb00d208146cb8da503c2119c92a53af822e0212823c1d905a20b649f38d9e8947098c1338d9907ee367a0ecd65f18e20764232972c83b336b42518dab03b214346d781f7208e364a0eccd9703b2368c0fa9199ab92364a0ecc4a31b56372c0ec91991b2607dcb3c8daea3334ebc6cd84a31b56372c005c2e10015372e0858d9683b319348cc8da7094636ac9d78d9b2cbe31c46cb96bd093e12646d88da51b5a194430d8db32dea46646d384a31b564ebc6cd806703b2372cb7e92e5102a1fb4403853f09a6468c2df860f0c0a36bab7ed3af1b360b6c35f8d9c9b97128c6d58da91b960ffc29f8809100212f2b5ed1991b4e03cc06f96bd08c55bd604780912dea3672aeac03f1b4946669d78d9b2baa364c0fa8da305c207640f78d95011a128c6d58d970216019cb7e8c7108e6142c3fb925101e603c48cc56fdadfa5cb27d5c4671f555bf62518dab0a1657546c981ef1b2a02340ec93af1b36019c6cb810b03ea368c17087f724a203cc07884652333113c9a1864d0dc636ca823c16b1b2d128e9d78d9b2cbe31c4b978db12dfa367c8238d971b5a128c0b58d928947) (q (ReplayFast.packedGroup 6 0xf4231dc4cb2621179636895d68a2722ccafe44c1829a392225fc1252cd10936084824c897706d47cd44a3874a0fd2004c50d0202135c2e0818d0f6e48dc402879709760024052449d8ea6412a23ac1f1039911ae085931888a3015c59744478dc614a436443d381260e841e9441982220ab499e40c589da03121e9c0b92a810ee6262839b8d9a1ea216fc4f126a1092e0708254849300fc23f934a8483173c0d2423f842e43b206ac55301aa155c3688e5c84435a3c90982cc801b0034a3241d9807a0606b87807881b30924008c03d2449003e9018256801b004432680d9001a08fc6cf400d81b20044326800d1b4e003c6d981811b62008403581d9044236ac291920d01ee369417b82f308d60ff46cd8d9d04ce49243e1422183021b72008c1811b6200440068da7030236c41108d9b0ca6003c6d9802100d6076411f8d9f0dd6099c6d58523241a03dc6d282f308d636743d587c2847f00346d3800f1b6606046d880211b2e01ac0ec801305da0f4c6d580f71b52372c28584710a5e10046d7844b0c324944405853f267201448da4221801a369c0078db3030236c4010806b03b20bdcaf080d901ee148c6d582210dd65aaa06cc1811b62004608a811726dd00360c08db1001e36ccb2f8d9f0022045c0064011801e36ccb2f8d9f0a5a06046d880211b2e01ac0ec80f705a20bdc17982f91b3636746d1826704260364326824724c61f743bc8d990dd6004497540d9801e36ccb2f8d9f030236c406c800c801f06046d8800f0c9a193c6d380d929a104d60408ec11a95036608b951e801f06046d88241026a36ac9068dad001e366c06c8d9904c6106206cc1351b5609046d38519030236c49068da508d60ff422587fb243e003c6cd82e3047e045c06c8d9f03ba36743e190371b42364c19f8da305d64a8211fc117030236c412591cb04ce098c6ce8d9f1b3207761739650801f003c21f82411b4e14640c08db1026a36ac9068da508d60ff422587fd00d2365c9aa8d9d05be0e6c0ee87a72d86367c9a9823e87374d546ce81811b6250e4a198d9f058a3664136829513d5003e12081811b621b4c010806b001e19fc11f804f042e00d431d93ea849b0b643fb423f830236c409a8dab241a08fa120c2410a3e36ac09ac181026909060c08db1048209346cf826704da366c6cc827b842e5a52126c241030236c401090471b2e01ac0ec811525924f9c9628d9d05d6366c0478213206e368c03384a31b26077c24e833f1b5609346e5926325b909060c08db1004207641208d9b04f6367c08a92c484f706048c84241848236bcb4181811b6200840ec86e71b3e0bac9f34241830236c46cb81d90482077c7ef8da2848306046d894cd030236c4010904700d6076408a92c927ce36741758da304820cfc33c8d9284831f0c3e487e70f8a200408a824107aa1f0c3e2924104260ebc94882930625090600781d90fca0ee46ca837d241616fc2ec8da90a2a483c26041819b2e46640c08dab040b129c9d741819b2e003c0ec8ba1040a07840ef81db1b5e368c6ca85970b32369c0c08da90a4e41542ec84d124160e3420942059b2e07641208d9f040a0454a06839b07a609ec6d98daf0a4e165c6d68c83270a0fdc6cc439b9b2e36a40c0839b1b4d09ee2fd82411b3e08146d28d97281a09ec29881d907a636cc223849f23d2102c6d6836b281e11ec51c94311b35111e1208d9f040a369408a8d970fda02121e9c52905da4f9a1cdc2411b3e0454a144241801e07645d082411b4e368424f808502c2484407185930692007c8e2424184823694140c051260d09ee6cb861b1b5909061fe84671b2e142c9878dcb1b5a186c6d080691b2e003c0ec816124360cf46d1844907ae1fe492887bd0fce1fdc10587c7011a06b49e341918a16119c94241358dca36c206bc4031ee903562a985f10aad027e36782ce80270464937400fac1e035408e8ba1025604b40978d95011a003c009809f1b660bb417c82f305ee367c6d18d9d1b365b0c1bf806701ae369c2cb8daf0efe36a495785132459035e007809f1b660bdc6cd82f31b3a084c00d80e105da367c09a812b1b2a0be46d1837f025a0e6c009811d005e277406b81910f6a4a9c12040d78036003c070809f1b660bdc6cd82ed1b3e04d41798d9d01ae084c06a8247236a31c403396c3002604ac6ca808d0b7e09ec3c4929d0a22142c2238da91b5649548cb95d484f7003c04f8db305da0be4096812b05e60e6c6ca8da31b3a0dfc00d80e11b3e0bdc6cd813513ba084c01792410483497c13d413584ca46d463840d7801e027c6d982f71b3604ac6ca82f91b460bcc6ce837f042603543f8409f81ae1f14007809f1b3e0ba46cd8067025636541738d9d0426004c04680d50cde4a7409a8da7198240dc03a8c70826b003c04f8d9f02560bac6d1812d23c219d206bc12b1b2a003c04f8d9f05d6368c1738d9d06fe0ba46cd821301aa0a0204fc12f025a00bc5d0809f1b36035c6d383c902ba096206bc09f1b365b0c09a8c71005e04b409782411b4204ac6ca812d025e0354017835101ae0962120cba104e236c46d0835104b219a4b534135801e0384986409fa0ae5b0c009800f01ea04ac6ca808d006204d46d7851b013e31c41208da707a61934328957708c50f4e1208da72d8603846a18d990dce55dc9754241ad86) (ReplayFast.packedGroup 6 0x27061d1839f074e130c20e87550ec227244e089cb074e0e7c3aa876113920e8c5908b3704061cb42b4875b07c20bec6d781bf03720cdc19d809b02f60c7411582c527a64a2a4e5c7550ec2272420e89c10e5a216c37e87470d0e558c4958b32938326c4ab189ac883b1d543b089c9138250c48d78abf158a2b0420e8abd102e206c56386871fbd107620e85370b5215fc31181b509c927064e089c98e5a15a4992923d10361f5c9e38d371fb6149422d931a9383270440b89c904ee272c93c93bf1369272619089c893830c844e089c990b650b24e0c277138226d44e4950d1379130e396875509861d1aa18c997119e2632a16d279027a26d446789c8a847080cafb53e9827a508cb2553bfa86236ba816ce8527d23c327f8cff11fd61b9c8164ff18dd61b947f853858e260d9a261c39f074e130a881d0fd219e1ba488144c3a85a130c3b084c70e5a15a43ad93bf0c1e1b6427d88f327094efe2b493bea8b32884b278978a85b130c3968755102e206c2b486d9099613eca1685a2a8630ebc99f542d8ec21d7c98d849b09fd49be183926ea8531d6c1e4836ca81b081c0ff89b0a77f4efc2ee53f789f616829f8c3c906d14fae1d1837aa7a71b0438b53c78e5a5aec2d142dd85c20b7484053bf8ad244ec27d859ea7731c3c2d153b7835e57da9dacab727e62b129c2d1c50b454dbe3b083a72d9610326d5cdab0bc5229e09881a88ff30cb43fc447188e2229a431c71b10c5131e2639630a6db023cb695353874a517296ec5f325b94d3e28893f0a6971354abf510f8916443a20dc119083546663b991989f57142c7d553438bea55f2963c093258d4cf601c96c489bf147426f52a7805a4a9a99cc76f28b1370e0458dc2a66b1584a6041ab83de06aa999c1132df54cbe9fc95dea2f3119c8bc53198a4e5852987c3a12a814c362b495c0a60f102ca34524f85c6493a96ec75525b14b4e2fb94989a63041469852af82ce580a953c0192a35170e2f885c29d970caca7a40af815e3b2a69ec6c30d9214b469e51f5847208f410c9676a29301648fa440d8292053402d892286c300c4019836102c203c422f825c86c30d6c1b0840ca28f015c20284f10871443e01e826f26950fae0f8930a848307cc09281c504810f961f283eb0ec53c2e386942c8f2f1e5c785847708de11a46b347978f2e443c241847b1ae1443e8a384891ac51e5e3cb9148903b207488752a185ea096a91ac40324691ce639c86f50df2191419b8417026e1622942c531096a37ba937c20307c149a62fe8620a4bf0bec29886f2a4933f6c3eb522d829a04fc74052238a7a4db290fc2fb0945485e3688391293e5442909c6d50dd9483e34c9030a40b1ba480151e98da64fe28f0c4430b45245610395688f4b1dcc2f983a5122a1e928ebc1850b8d46de09b956aa35f07fcafb51998be618b28c8c6d12271152631a85488d1b1a3431a8f6a8f2f1e5c8b1421d843a4a228b2c143037106260c48d449e7b400c79e81691aa9106e29185568277097c10780670536010c04587c508361e4c3bd80150f9608d4192813b066d432e39885a2a16f570426680f71bf7183c6fd507f8e321cb48228716a0af1b2482ac6c320a70bcc371504b8daa1b72823c08f24d1410e2d181232b3d08a6147822886cf0d9c1b482f5001d40de7e68f1f02d2345a80fc7450ec53f7e31a892a9fb7158491e858500b610e40188409080616742d181f702c2500c7794fcb902e27aa7dbc6d50ddd1c8e39187389f371bcc30d83e09eeb0edc53b4a838b5a2a0a78ac2311d812a3e2b491d2950716dc54189e51e2a1a94547863526fe299278ac6131c65185e8fd91770c2e0f6a3cdc045084a1e6c0524ec1ae2a191a73cc6330dea227c3624e3586421d84ac24e318b7245da1a1c727063e0cdc1a181632bed046e714811a9c3b0eac36985fb0ed9379670e84d09b9705a40b58c8c9b6704f40a089b49b6349d419d8daf827a05044d64dad8cca5a1a6d5c1a3035207cc2ee4da99ace135c6b24da780b6522421d4da581360a5c4714da3959636862118acc946728cc9a74c7f98fe04fc09e8ae09b3f1dcc7bb4d9da346365c2554d9b8ec21d543164d9982120f5c1bf8f149b2f14742684d9583a6014c0e848ab812222aa6c9c1292909363e304836b0a3e16926a5c6cf292534deb6d928a9a4b04940d24d1980a652aa687d01f09b237a2672c0530181330607a82ed05ce4cd265dc6c9059a14a49994c838d2e475a638c6cd27ed2e86019829105e65022579c2310675294e320863a93bb27745298ce504c23f2a529c26b04be338a4eecfb719c209947da495d809e4842402c6cf05160e7c16647fb8ff62014579895d0c324efa4aed04304d2343a402c95d04de098c69286191a411fee3fd8fc720fe186483b47fb8ff620141308fdb0c3242da402ccf70c3236423fdd3b5215d1fe6a5b8957077604ac9aa836c8fe310cc8b247ed8ea614123f4c13d24f11f9e0ff83da8fcb0e9c0e847df8062007c0a447d1827e05044cb47c98f92271c09e8adc8f9304fc0a089948f8f2a6429d8a888f6f026403782f729711ed60f9920a8f4f578436247a58ee60e941f9479d9b16363c3b28d5e8f2f3c2c23f8d728eff18e435347798da2154a36ec6890dd919e608c91aa8ceb32ec73c42a581420a92337c6cf05161b22334c34f07d2)))) (q (q (ReplayFast.packedGroup 6 0x78c4d5898d1b6649e20f1c75503c616cc2d891b1163e205c9e78b2683c715748eb418ba34658042d1417d8b4658e417a8f0a82730e9c3b0875502724cd492188230292048c092817d1dee18c49068cdd02d23dca0bec13924860e9c7a1818b06820e8c149817c830f1584431865d219505f692193350292049c0918029104615843b087550c5a18c43059197241a4ccc0be923509a6150c16881fd1e1240846798deb00ca078c348818683fb06c46e58dbc82fb208c318933324864cd40a481230ac24f1c4a0873506ea4d6a09cc18b06820e9c1cf87610eaa0a4c0a68d9b0c1618240d3871d00da165c09c8e691db602340348631109a3a04b2e82b705820af499981db1dbe3ad474d8ebb1daa144420082d304220124084817d21d104e61cf83a7034e1be43e481851f4a01a41cf83a70df21f240c288c3034e05343b087550c622134b2e82b705820af408980f705a23dcc7d48f931f163dec0848047042207f409c88aa8e3b0e7c1a083a71b36182c0d3814d03160e8c3b087550e3a0f2c1e782eb067a0b4417c8631109a59743c086f9133a06143e447819d0239a47278ebb1dde3b7c04681db0242042428a923e8e3b366c305860903161d843aa871d0c611a2e26b868a8e3b0e7c1a083a7034e05343af884d0126597415b82c1057a4ccc089871d01ee1e0417b86c68f03213c3c0899d9ee6058c77b4781811a06bc08f8f09201240847e18fed202a3f5c03283ff008e0cfc12f8780909f3a047348ecd1d363ad475d8ead04be366238ec14d00d62304b0246f9827a04fc55946918eb6144428a901d206619b48ce468b8a121e121eec46500f1062e1d3839f0746062c3aa87610eb645dc4cd872d2d020f740a68561109e4cd420ed3c72d7610721eec63107ba262c4c683af2d02512c1b8834d1d9a40240b7871c87bb581c08b917713364e4cb40418b8ec21d541d383a3073e0d040c595ef0c620f2c8bb868b24860f74b40944b069a4e4cb03468b8ec21d546cd860b074e0e8c1cf818b0c620f3c1759175029a1584427933323aa0b120c5c39f06820e9c6cd860b034e1d543b083a30c621a2c2b0884f266a490c90681371e8605240148123024e49e44d5869120123dcc0c58f088d231a446af81691e811a461eb83b11972267496d873505d20db2345c14d0df21a440a6868b075e45dc76683dd02de5a0438ec2051abd1be68048e810d220ebc6d94691935e26b46d793788d1726dc4da8db326f1062e1d8818a8c2f197498d44c38ac2467c427441d8b421f7c24b81490a56049c8e243dd93a20d0c9bc89cc82f305e403b8a5486875bc409f813d15c50d063aa876125b20e8c1cf83a7083a15a43b0829307ba1cc439a83410686130c30b86910d1638d4ac3899c8d1752c41e6868b16091a4634894b107620ebc54e4691a1ca266230bc3a3073e0f7439a83410e3a185c5568a9f076e1dac95b85fb26dd185e2b48761164a561c57844c3873e0f7439a834109860a4c1d1839f074e10741ee873506861cc434844c38ec215a4592958715ed0d0e1a18aed13aa4e3c58d4343a722130c1a189bb0fd246c21a1d4b10685130e4cd94b115910d061ee87350e3a10741d1839f074e0a4c1a086f90986272c4dc8616939726ec1a1c9b3068626a230bc617134b16ac8bb46178c2e26d2261c761139626e43b585fb227605ec26188eb22ee16ac59046f98df226944e5d4b113734e447399176934b266c4e585ab13251be656491770b562b021a0c41d07ba1cc41a08aed0d234394575434187ba1cd41cf83a72b7a0d044d8885b166d0d061ee8735073e56f420e83a70e621a4442d89d513a626941a089768d230f7439a841d0e622dd45b98b110682292a1eec7610ad21a442ef85fb083a0e8c1cf83a7052626e41ee8b2d0df22ccc95b8569081a048c2d18b39136638d44cd4b3984062ce42db86211662116c1f086e9265d2ce61d78e350b6e2b4c22d955915dd2cce5a191af13a91be63b085690bbe17ec20e83a3073e0e9c14993f1075e1dac37c953f15da4e344ea4b2da3622b24592d48d256d0f763b085690bbe10741d183a705260f7469b91b087bb0e8c1cf83a7083a17ec5928b2d139a57d41ee876c965b0e7c1d3841d0bf6245459243dd8406188437483dc964b2dd45768b432c9e27524dcc9b90b7226e438f87610ad21a442ef85fb234e1cf24dcc3a3165a2b141cf8b2506420e9c4dc8b3310b62d3a599cb25256e04dc93c8ac4965b1d842b486910bbe17ec1cf91fb079a0ebc71886a1143d1a461cf83a70ad205ec27d8b330bf650749ea93b5277e45dc1e685a3256e2cb422d8b390b561a445a04b398d222ce29dad3d507460e7c1d38b330bf650749fc93f7276a45dc2d592b715814fe64dc91770b564adc4da53f787460e7c1d38b33283a4f540bd85fb0bb24fdc9fc871f0ebe4adc39d86d30b562c84b3f8f50a7ef2c94190885b256e2d3a9eac39f074e2ccca0e85fb02f610741d18293256e4f529f8cb43236253ec4d953d5a7aa2d0c8d889b31576542459d53d59a6e4efe1d7961b2c2534de72d927915912cce2b483a7073e4fda4e5d177133527063ad93f08987130c57d939111d5130e93891b129ba26ca1d6c3ad070510761d3839f083a1cb42b493d50c0e4fda20ec39f074e130c1d1841d13822ab44c58ab71393080c1f0830713e1) (q (ReplayFast.packedGroup 6 0x2b1445393671581229e2b09325278e206cb5d8187082e19ac34388a70a7a192c7c189f304be1bca4e9c7550ec2274c91e932510365aec0c3805b23b9274e4e98adf0aba10842bc49d38eaa205c937818513fa080c1d689ef0fa23dca4e3c8cf06820e7c1d189c716461fa456149c7919e01d41a0839f138e07fc09e89cb95e657dc50e49c795ca26c610193e313f5233e1a083a7119e25d44ca839f135626ba467c075074e0e7c46789b1132e25dc4d5c23124e9233e3aa83a3073e0e9c2e1875b0ec2233c4d589c7102e26ccb8b9274938f1d541d1839f074e170c3ad8761119e271c1d3820727c625ea4e3c3a70eaa0e8c1cf85c30eb61d8446789ab1382271c3aa83a70ec21d6c2b0923d278e206c09b87df08c2560c8e249c7934a25ca4e0c5fd122926ae4b389a5840e4f8a4cfc14126f1233e4d5898d13760c84467899f131a55444da83710fad233e4c6937d136a158491e9325278e206c3c0c05b0f02118430b48c38a761bca188c09b06211a7675b8f690379170e2e188c30d3a49e2461c8c30b86158434a87389187170c1cf80751c621a74a5f8b368e43100cafc45c3873e01d42e18ab70b720e9c1d18aad281a0d0455a869d0e7605dc9bd88c30e42055455992ed1571170e4d2807506820e8c34e88cf158a170c57248cf934a0d041d1869d1372233c56149b9840247f24d2c075074e38c44cb4849a41a5a423e8c1a9026600c44dc469d934a0e9c03a869d13821f4442483a3119e2b024d2c69d074e01d44e089a50fa31f4456f49b98e6a229c0d3947b01e607ccae381f12852118a478d5dd006a1904779469d91e201d41d383a31372398c0a1896d0d3a1cf24dcc9b9138304dc3b0923c93730e8c4789657145123c609e88f09207419c86b825f213523c68bb81370ec248f44248341074e23c42d593f30bfa271a478c075074e595c4bb468b82021a2a461c39f074e01d455b898b24462aba424d177073e0e9c09b8761247a01d44248daf156521262d589b102862ada41cc52909a11ebe2fd91f283c71824316407583c601d46cd85fb279901d60f18075073e0e9c1a087af10722bec1cf871f2706280a41cc3af1b3617ec41c93f313522c5c0c2961c907347ec55547af80ea0e8c998440f8c163862158ce4102e207f60b58c908273095c9aa82e9058901d61d3834103c601d40fe840f02720d0c6cd85fb27e504e603a81e3074e0d0409c81fd081e1d843aa962924f21ebc2d982b113251ebe574899b0b8707fc8fe440f8e6a158499a9243026e052409185a10bf649e415882b7aa02266a158c3af03fe47f48fd8ae883fb0e9c3b0875b03fa4cd4921840f005205220fed68103c60e9c0a6839f06821d543b081390c5a182c0d3944b00ea0adc15881fd05830c1c94642b7874e57dc94681ff060e259a0feca4912e606140fe42b1875e1d843aa81412bee05d40b58631040a32841a68c9080eb0e9c1cf82c12d021a1c03a896b1e2a262a03ac39f03c601d44f882ab860e07fc1f0407583c60e7c1d3875505821d6c3b081391072103c37c83410c5a182c0d3860900ea0ac415582b70b8618c43aa875b0ec2103c37c862d029a5a04343944b0a6208143d786d30dd91ebe735833d03fe1ebc4788849192a39f41a8859704d639bc9278e7a8b87560c1a082c12896170c1d1839f0c1645d446187550ec220e439a836d050a01bc2a186308b871cd43ad859106924f4a03ac7550582512c39a87610eb601d431685c3120616441a487170c7236d2481c761074e04e4160875b2d0220e4207814d03c623c63b087550c6208144ce45c38682512c3aa87610c5a18242e188c38e6a1d6c0c5967d0692104a207d6810e6a158499a924310464f6cb5d85a1278e1f7c24b86092bba471203ac1e305825a043aa813928960e9c1cf83a30ec21d6c3af829311e2240c31686091186081403a8597081e0cb44ce814d266a052203ac735067a26e4b5d8351029a07fc73e8e6f1cf632547388e871cee145403382e10426493c03a83b5208d26e64a0814d133b07fc7208c9491871d843aa862d0c12182cb40944b0e6a0cf41a2834d25260f3caf782f505a24e4c2078941029a230a207c75b0b1e126c20791c492071d543b0863091e318c439a833d0a46413407082d105da0bdc9c988c3029a4cd441196bb1282185c3c048c383fe212464a8e711cde0994109918724ae4a4241cc1e3074e0e7c3af8097003200a404c80e701d220e445b8149027a07fc9bb904d1d0d0b061cf82c11157240c01083cc909f1aa445a42c1a7d61cd41d3839f07461d6cadb82c10ac24cd492187df02921e04aee81232c7e27041b342c18272078c1cf83a705821be40a6871d83fe39d2160c9ad0b6626ca0bec73502f9078e38e82c103c60e7c1d1884f11560c7418f8ef315e122ae0f19243026e0cdc160484f83c6490c09b927905811e06aed81488e3b0b041d1839f03c6490c38e813724f223c238ec6410c72078c38593db104610243aa876124864cd401a8123279646743184691abf24f2a160c3a3074e1d6c3b081e305821076a808ac88583208c92193350ac21cb420e968083c7078c6cd42bd8dc21ea20f1c13906820e9c1cf83a30eaa0a4c2fd81e3169a16cc2d88b55168e205c9e78b5283c7078c5908ac10fd226d20fec13d0ec21d54b4081b902ea18c41028c9283c7) (ReplayFast.packedGroup 6 0x325c1328e8c911703b406e831500de01b40358017004a08dc4458e4713b9241674f8c9d04c23a32445c30311150cfe663833f1abd209e0378e451d590ac62f492ac804f4ecc158802700d6209c6868e7d278a3502413c827004e09949e28904904f4f74158c06d00d600944ce92890562209a4ced3c5004e01bc036806b1233277465c817502d632d412f8cb6920b009c037890502da416c130908c920b01bc0368f1104c23c72435c3a119492176917878724a90d062df84d0804f009c1a0467f8d4a21aa1a0c67f0681215e9e586808cff39dc48c80ed00e201bc33f80ef229a5afa1a0c87d004e01c403595e309621b543448340804f3a1c0138884904f01b40358e411966059c64a4027abc6209c42b80272b1a4f5a413c0ed01ba0c6475a4027abc6241407680dd063239dc3a280eb00da01ac0118017004a217411e900f004e068c41380c1029204f44ce884c804f1b3c07780dd2d2615547ab80269d6b2414036806b060a32e48434e879cee1cdc1bd4e7d80de01ac135825f1a4539ee1d380bd0da20b3a73bc06d00d619d248cc07100de1cac7684905920a01c40369329279617ec9ec8e772cb5244e1358d22920b2414038806d26524f2c2fd8e7712321dbc40b89129cef39dc489d3cf122539de038806f23d251fa739c28f073139c602d95389cd70a2c90383970e260ca40fc827f203123a638b83912d5d11c62388d8711d2459a6bbc6c30d920bccb574471a75611c46bb4b2b8a7a14ec5954e638e36570c2c091489c9f135c8d44829a9ee5c6225cc829097106ce72781b3036239fa727c00d035e37a2414c829036a06bc6df4e358e9e1d643144e318d2a1a5c34c8a3c9c3314948224dcd852a37c26d8c075059d36be04580911b9917562ea85272c0136661cf83929a6f1cd42d193cb0e2a33722c5c5670b15139621184e499230ff46484cdda166511a648c0690a32494a5b9c71716b715c42b7803496af48147f14b51a2461ba486b4b4f93da0c145184b4da63a03d42e14b4782524d5a5a1c5e725ed2d0615e9056967319bc2949018966f015411e42db84260b6c13e4b338d9e190414486c4965b05b48194b2782da3f5a1f4c3e92bdd2c9603c933d00760032591c39f05163eb2590c143067504d624f940f0cd600cc09a80e104ad2bee04b943e91e707c41c688f295ef11cca174af181be03cc2ab4ac98ab254b48e94a858e36496a348c39d072516be34891b88b5716bc2d58a84956701ac02696dc953b08bc5114a0399061a9c89049d3a24e59b484f49c98796544485149c78d122a6a4dcc0e9099a17842f18f2b0e221b2a3edc7db039926d60e681d70bda42d23edd3a503551e0604782d30fed170e08c8556875b2a0c54643878ee60fe41a784a2868314c4376432189960e6a0c3c6991e2901d61d3839f0ec2170c1c383ad00ea26cc1908187139a55b491e4187875a170c1d385730686170c1d383ad00ea0e1c1cf9279136501d603a85c3075a0e1c1cf81870fd22d0a0c3c5c306820eb41c3839f030e1e041c39529030d1e06b278b3e830f1e0410185c3074e0eb41c38187073e0e8c3b0875b0fb626d41bd813d1cea0cdc2b0831d063e2bec39a836702ba052402d9324936b1fa41c347db8f02080c2e183ad073e57dc59d43ad8f020e1c0c383a7073e1d843aa83ad0fb626d4a119563143608c46d849b5870e0e7c1d387550ec2061c1d689b512d609dc4b949b59036267e3438f14919f16b474047db80ea0e9c1cf81870f020e1c3ed8b4110c6287a3edc72d0eaa46bc3a386871e2a25da3c0c387030e01d41d1878116ae18d43ed8a2c8f030d041d18387030e1e04453cb531456218e31a87db84621a3c32347818746170c3c087db16a215840c38b5b0ec21a24b7c84170b091f6e3aa876107460e7c1d385c3030e1e043ed8387075a2c8409e89b88fb726ec1d689b48f0316b44cf8387830e01d41a083a707461d843aa8387075a1e045608ac3131a1f4456247818eaa1d841d38187070e0eb403a83410fb61e021d6c3ad10351f6e15589fd13f627e43e8c5ad2c991886310954b15bd0eb62b0923d264a4f1c1d687df092e57e23c0c3a712ce0e9c03a89a5132d0eb63968561075918862db85ad15990e1e03a8341074e170c1cf83a3070e2aec4cd8ae9030a2b2457682030c4214f429d8ad315b640442ca8ae2870f01d42e1834115d217f457641878b86061c1cf8387119e0e8c564807515da080c1ed8abb075e2b221c3c3a30b86061c14983872362233c1a08b55030a01d45ac83a3052646c47a882752d821b4cb6f44918c72218a1c3c38700ea170c0c388cf073e49e45a1820307c20c1c5114387827a233a0c3c387030e49e4467813d030d0eb6b5d85a0870f061c398839f07461d543a38687070e3c5450a43878eaa1cc43a38687030e01d41cf83871e2a287a1c3c755119e271c40b839f04064f8c50b853d24d1061e4678075073e0e8c0c38ab713922ab20c3c9c7119e06143aa88170e6201d41a083a7073e0e8c3b0875b030e2b4455e8203075a2a843e883870b5a1d1c5668561247a4c943c093c6870f06147b94187938e233c03a8341074e0e7c1d181850ec21d54453818728460b044fe41878e621d1c3438ac50b5214f456086f30ac24c949e396bb030e105c220831d0c9612443ed8386914f1d540c2876113a6))) (q (ReplayFast.packedGroup 6 0x1cdc7954d63a4861f7c8194a858da22a12312c60b1e85027604e86251ac611f46b84e6b8ad239aa33ece770cf9485e99b89d8a40b044467251b9a6aa46e28fdc05500b2075a8c3c56d230d47ae2f9877323d547a609495caa3bb048c1b651b984ae0ba416351b181c203d42aa51af87c64bf28d6d1870291469e2b0840ea2a34c942f491510b41467e55b83af15891e9e9aa87a6a2a307e48a851878e6a58f28bbc1f1247545cea5982ca9d8b353c762816f1ff90d4e1748352a2cf10a45eb515f8bce1d8a8a9d639001d45366ca80c32d6137ee2b48dfaa29313443634227844e1b1a2a8c55102320fc28a0d5cb2d1612ca88bc3a527494426a7689faa20f1c6c2b18716a16f10c485b84b2a1df0e0401a50e98e36159c72150b7809a162285ac5dd0eb21c5a831d063095942ce02982cea08b0f141e380f6a07b01d4166471d827a1c7259bc2c7166e0b2a819d3350872208a813c5450c6140860ae8d36a01305540bb4fe384a258927ebc14500693ea609183689f4b0f0c07b4fa1873e59527c9c56b1cd53e2e5a8911a9f0b321465b4f83876e59227a1c5ef0c592d862f886308b3f16942cf845f10fd1ce61d380bd0bf2074a1c1ce3116c21ce45858ad316623e0c5b183b723e617ec7a183829f072cc41db872729fa2d947b9d24310463da609b8417124d3d0e0bd8f189e8317f49e647399c622d8439187389e5738c41e64f1d830a49c2788c77309452d86a808ad3161655445b047a5a7021e948cc4b1f860a535a57ec6df0dc203da492c92515fa24941db8b1e9e173d046af816920113c26a3d836c91a71c6c46947398d2a1ce45504ef98d9a2a1239cc5610e71392e0ca8cb2996b32d4a0a8fc302da3be2710cf091c42135c26a8e1e9c43441c26d8e208047008c72584d509b63222784ce23222e13648844ef7a4be4fd2777c69920b921c61d388709dbf07d42d34eb5a5ea0b1a731c1f103a1005e00b8e628b17005c2c54afb802e2bea69bc0171a6d2dce00b8b7296b7005c5ad4cdd802e3372478c01711e13a7e00b91489373005c4dc49c9802e272269ec0171a793a1e00b90b687d7005c1f547a5802e1e9273ec017242d364e00b8d929cef005ca0b4e6b802e56021e9c01707a5114600b84509007005c4014e47802e59c2009c0170025391600b97289c87005c9dd4357802e0d5a6d4c01728cd331e00b969a9973005cb1a4cb7802e5462659c0172ca532b600b9684994b005c9874c9d802e4c32597c017165d321600b90ee97af005caec4543802e150a5c1c0172bb9267600b8f848a83005c2a04951802e544249cc0172281237600b92d29197005ca0c48c5802e4b22460c017261522f600b8f2a9167005c97748ad802e4b6a07bc01701ed151600b8544806b005c01a4567802e159a454cad1030e28e2445c0ef203122161198b2091031b44a49487d874a17e4454487987564cda438c6d1017a0b32428c185014206f2420d15f22a617047d04831873e39aa415c713065251343624827851653a433746a18d420e3c36c473d8a5e4be2350c6cd099618ec36386391ea501f68e990bf0e2217ac265863b00fa178233fd58b16c1144e00b8b5b2cea00d21c3c0ef0e2d0abe198814881df005c81e406d8bd64872035c34b2d1d01862158cf4804f005c3678b23051619bc3638713190e004a012c1192589008e6d48c84802f144c0129681265201842fd80170cfe4f3c43e40178a260094b408687002e3c5445e4017855e03bc00b8027004a008c9ef814f0a26512c1b793b300da01ac9008871119605041188880855f4ca411bc5fb279d03be00b802500464f7c0a7806d00d6209c72291ac81db0ff42124025aa02009444240eb8e2a4ee2038c773074a0fe2012c0ed004a22cc011801706ee4f6c0a78071046e231443c80ef01d60aba11bc025116603b41bb8071002e008c9ed814f10f203bc075823712720abe30885fd195908de2d6814122e64de44a84071804a4f6403840ed804a22cc011801727b6237206ec25f171101c6038806d295d01be36786c4804b22b415786a100de0e1c09b8025002e08dc07680dd062a32721c3c025002e08dc07680dd062a009c011873d074a0e1c9ed814f111608c44ce473d804a005c11b802310560524418822d13391a862f785f310a2210435085b30e7901be4568027118201bc036806b27661b3c72e87090e064ec41b683e713ba01bc036806b1c8e32945eb8265170532960b4816317013276037806b13ba01b465c8cb52c0e097c72248c1915a009c3b988c1194a0e8c89b85f31939329607680dd00de01ac00b8025062a08dc8c048c180de01b4384870306d122b6036806b109f0ddc33a42af994a0ddc4568ca52766005c01181ad029201b4035884f055e22067218c9702d239b2427c1ad24862302157c017004e008c0d6814901ba01bc0358cb3055e03043688e5d170209845dd42af802e009c01181ad029232cc075806f00da01ac65b88810346255c19483bb055e5b944274881802e008c0d68149001a01bc0358880996f009c1d1806f00da397416787090e064a62659c1ad01d60374037806b0046005cb6385f101820034440ce5904c22202652c1ad193b01ac0368023002e052472448ada04e06b4b2b80ed01ba0c54036806b0046005c45693ef06063c4467f814902ca2676037806b1d12) (q (ReplayFast.packedGroup 6 0x2bde2858af69373038c4dc47c9835a1f221c4c095071139160888e44a7e30d4c1b653dd8d9e403c4029353012602dc7258c8516721c4c0778199240d3fa61458fe927e24f5400d801f0562506438993dd240d50663378b3909a1194e38d86529c970a2c4138d2f1f4214a47254dfb8d9e37ea329c6cf0ca523eeb5c83cc889323ec2245371812a02642f0528f874a4f02873d3710ac6390a1b3c15d06cd40be94791b89a3b231caab86d321cd341e8178d1d1a0d505e128836ca70b1c449c254158bee051c0eb514d8be60e948a6540f9f2600d438a845f0b4d46b62b0923d070246b2a06d243266a15848d6c7df2359093e1279340a38f471c90552678e6a548c93353fd860a5b5a9fcc3a7039a0ab41fa4dfb9bf64d4c2f683a70a6636946598285058d4fde08a82cea7e714e4a8b8ad0a7e33fa402b8804a7df1cc46d4528fa6aa093c75a4f099e124e9a0a9c4fb251e054a8afd3552a6d3a8e3b9915e9d233a8c65082611d213f1eb0f905e99770a2465d4b4f9f8e2d3a9f6ca590b5a293a7c0c65d27951536026854c9a1334247c053eb8a9a38a29f0d2e323be0b2a92bd25705b534ee4bd8a47014227b268ed02f1a3a097c69d4fc7860e3f1a9efc4c501ed4f7664381a4a7b71a6452753d9a5864d1a15dc05505753f1e1818a809e371c443614d119f8e3c6c0b48d108a9b15348da4b7596ea108c5b6518585f6529a33fd1850cfd343e68790129cc3192437d86350afa2dda6e4cdc91cc2003268ccd190c614f5e21882b0a7ab3fa40298804a78f12cc22c8554930b081c4c253b9a6e24ee29e2c6350cb12c0e2979056930b07fc4c24937926e2c0a9dbc6392a4d4e4e9c993b7040e27529ddc5692e414ee60779106a76f4e4c4dd4b0b969223645854eff81420a8a65eceff02ea05ac65e4eff99d205b477f43d187260f441c981f1073121fe43f92bd0d85403605d803492bf257ca104d619ac240340b78ecea76b4054814847f19e515362a68630a767128431846b18c821ac29d8d49b0a051ac607786b1012e423279dd121200205ac79d538399ce4e0c7fa53ab8c0e144a9d2c0f5292915d62bf85750af12e8631f8ba126ed470e07080e30dc51ac607786bd0d62039c8e144538816114c82b4aff95fe0ebc1d88af4a6631b3498893310d85461620f842116d122268c28888a72708040ff8b58a71b1dbc3a5538388da3fda987d30f19cd4df60e7924b0729450e8a184aaa6f705d48004edf8e1e1c540fc8edea38718fc84691c30dc54dde2649310a653149c363404b8096074a299c4cd0a654c6e87990af04be41da8ecc823080640ca7a4c83326dd346e7a485a0823f346c9944009823e00228e3c1f30b494106318836b0c165b1a25cc4b918e940b613090ac9ca71cc48ec90429aff100c8e34a3d8b8235fa4afd02d02de05a47294481a08228f42468481090e359a27ad5e509ea257c98d536f8c723e4e4108f9300694d6e9789056a2b3325c12f8c98a08328f4820848308f6361a820cd6d0912456280bd5a50b622a427a4c0f3244d372e018843a948714f429c8a429b7b405c6b681691e9126d624e89b507e92d966de8dcb1bd528f68208a3d08fa11fc6c64a3d9b0612148bd488996ba14ec5b24683879a28f225cc4b904c22222313c6270d054d0e2fa85028ca717bc72e4651a13605b478f464f8c9e194432991148c9f425432790a09a37346c69084832149346e244847b1a351a0e88886831a9d4d0622386c4a6630bcc148515da11a4694223863f2385423636286c7013203ba7afd0311b1a05a47af5041a2ba45542458d689227244c9f08d0d04ca416a489d08d12264102997c05b08754ca669190a708fe42b2987d30f1ff511c601d80390019027604e8470a63713d49a04f6da7fa354a40ec81d26363db46a646278c4e35342378d488c4f11dc313531ba7da119c6a3530f88fe3fd2986d5fb06d14c2e2f796810ac248f43969325092e410a97ec6891fbd38de26a84db1c6d4bdeb0e93b724f14bd61db933ea5df025c04982cc94fb080453e52ed839e392296dd3971c52075a867c265219d277e9fa8b2f0bc9245e4ef8917045e298277bcef71cf54b6609f8141131d4b4e7768d8d02de40c22dac1ff0b6949261d195b4800703240014cb788ca4b4a085c10b196d2a1e0858a86a3d31dccac745818b0247a2413c39f104d131e2f584c69b5f02346d74e878aca4d0a65dccbb0d8932b6b218cac882300c42084e7d8e5a49221c4c3891cf9255617c89549c8b024c7224da58ad23a1a3d8c2fb1b49000e068800288d7078423540d984c203620f3c1090f6100260f38008a5a7122cb834fe98d9e5c9a003c2e3000d32de2858fe8950f0784b6a45ab8b562a1a546d00b196d16d610389968b57579c2d585b515194b261aa92c580b610f2956c73108b61584acf44378e2e0d542c084369cd74d9473552358062117c91a5299860a4a32948c45b0e6215848219246a4e323141c9431b8ea21d5416342bb85760c6a92fc9e5060a28a22dcc5690c0e52f22d9c5b90b65496e96a96a09cb307c413f4dc1876227ba588c19f1622178438a908e9623067c2f148899cb237044448f628b6716cc58852538bee493e398845b0ac2410c91e523b806248d62b5959e90af1cc422d8856a4471bec3244f85873a3e128b9d173058d3cae99982ce8e6f) (ReplayFast.packedGroup 6 0x104c9ff96010f3e2a34057949516be1abc71891448a87038c06f89570d7e0ca43c194b707760e748fb87630e0e1c6c11c85d128f606942e780310c22134489585431b960fd420c91b28ba3038c06f839d0332128c20c93e70232075ca44814f2b9637922e7c0df1a4a173c34a83cd0b9f1c6c1a18bc2867318e43998957065252dc1dd91f72e12441c0d083390d7e51442ed87172a020d0c0a68bc2867315a4a5b819f0e660ca431c91072e1201b44ab828d0f065c2c1dd839d23ee177438b87570e9e08e40a683f5083222b4280950106862ee45e48bcb001a135cacb406da96e0ca446985cf0ba2174c03687330c7242d2036c7592e16234cb8485e90bce0e743a9806d23ee54041a1833891a71d4c1dd839d2ada0fd44ab828d2e160c5408a875d0eb247ac961966b268e0bec46991f70652540433f8f0b0e6618e438b96010f521b4ca8286870ddd5416969867709614b4e22d96249e1752dc0e2875307760e741fa811523ee5ae43548f0a959329645278ac914013c2e259841725a63c2ca828e32aadb0e741dd94b72e161d4cab5875906521e0c0d2879f003600c472187350ff155ae95a83f4918307e446055598bee39f2aabc3b123e1552e2d692ce96cf1b545b3554387565332a0cd45f2831505e118951c8e1b1c543869416a8431c3c38a881d0692169a90cc39f05164862a02d63315794fc61b8872f06f54dc6385871327e258ba2d9c5b3162616b458d4f759eea29ca995c717238204c472352ed94620ebc51152af85aa097c7a351cf8e6a56ca8ddc79524a2064432686a88fdb1d443f6413b841e04ec12f9700a06b40d40eb516b9052081c48b50bf8b4616942b491ce9d9b1dc42514ca1a80e080441448cd994223347664ca182e205d46504cf78eaa1d4418992a9118a0b32588c16b02da33da27ac481265613d239ecb110e790a7eaa19421053d39e690387130cdd1bf637e93711cf12c461d085ed0d9a132ca0290bf16221c1c38891a12375231e34b88c69fcf08b419d4fe5845e284a1bac37525d93ca603a85c3059d3c9ea008a59026e2bcc5764f0b95da16b457147998c0e179c3cc4e41a27a43b23d3c2a90471093e9aa824f0f4d0e361c6911889d313a4ad141fdac0e39040fe92af22d507f672081fd192936e67858f291e5a36e43e08f269e1705ac7f24cbd997a3c2a7f2cfeb1bba3f943e08fe6923324644895541850a0b32a9cc30712fd4afe07a92beaa6f08148cd552dad1e50e41624dcb8036372aa91c41309a14e3697193f701094ba6b4c8084a37f159c2c44b498e5e4e3238ecb49137e1c745695035ab765a2a7d4c7df02922e0c7d44ff18a461b8a342d1bf0d093dc629792e89ccf1b5463f4dcf9fe240ac81a86e91fdd149e2938610836706cc7b881b31b9e399aa8fcdc9109a11a4432551ba6aa57ec1c943678e6a2e0c1b38034910317ac44055198bf61d9aa49c52320ad5186a4993f4a50b0cb4a304dab8bd6132c6d54d3d8aba456c30e85c5082e4a12292c5251a794576b06915caa2308c452d550dac72168aa84c143149d53be5488143130d2b260a0857b0afe156c2ae8417084629545648a46a9db08c4b8945798af21bec32253b1a9de29aa884d10929da08bc5335153a762153a1b1c72f0e32454c1b14e61827a261a5b7c18515d119fe5af867f086a222447ec54f22a90ce619c95990d1251d45ba88fd24250ce619c8e612dde108c5b754fb8ea21d7c1fc4cb9a9f632e2738c5f7028e39c4b6454fb828e10c4b6454f5874a0f0c1f944158d9a114c2648414a7af051c9eb54e988422b52a6ed30508721622a68c421298153361948fe08b5f18fc2d754c18a7a56aa47ec7c70a76564a19cc8fd06722bbaa5fc2330671089e2628226a97b151c2f886cd09fe12d4ac885c4a6071b4c3d452d795fa4c0a18bd2d7062d03b6b7f80eca9730a2428954af822e14122b5c56b0069505614396d0a2cf02dca0a4cb9a2ce32e2a55c43b265e55baa53c43b2c81524e05e83a70bf2253ca4981d29d8f17e405c8ec6a3771b348dd86c3262202cc57d4b0396061b0aa4fc4c90069491605e83a70d9a17e44388e7b129e074c1428289263a049418c88df248a1412a4ed29526791cf61d094050e221cf2289c5ed268a144a19cc3390c8d526e31c9466a9331b3426285231bdd521627b91ea88af5214040445388ae114aa4ac1472add524e09295caa91b517c74f4e4b9c962c8aa42c11723fd51a6a049303051e00d2a33cafd27bd0f4e1d287132176190431f83d3194a519c02d9168a04b140c81284fea8cf190431f87130d9a17e434883d30d82140aa02c4cb28094f7e36693030d860a349ef473d8bf2132c63890bf033a2c4439e5465a3f608f2a2fc03328bd5176ad38c84a36f49e48db88eaa88f17dc2b0950b070210a4546ca8d19490b0e1619620a87f4a8ca0581d0a86306149b3542f863a08ac8fc542d817610ea1e8c28b07a12a361478a8c885f02ec217893ca8531b4c728407d899619bc413871100f950863698275260550761458e510dc20f42114c32f04510ea603a83a88afb108c2be51f99fc247e48074e438c72390a9bbc5bf23454dc613a95d08d1f1b3c89c45498d1e1522114c6410451461e018918695ef099457b51518c7e4dda030c56500c120ae2b091508d430e2c4154513a6e2144a03ec6a100f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c03d8487022e426406f80db02e205ac7508f1f0b2e489c84a8b8300d20fec224407b9f9a07ac085807b2129042e0878dff01163f3408a9085213621dc08b909901f2036c6058b772126014408584d309ae425c20285d52d5a173c2df8f7f0362076c105818d023a04841c385991e3d082e28580690c3648dc3d692e50f720bfc105410b822e42642858fcd213621dc243810b1016202492888010f264bfc48fc10f1bfe3f347ae8ea101f2037c052891f035a06c42df8b7b9a4a3dfa5bbcfcd021e37fc08b909909b64e8c085491f81f2037c7ae80a5269e2dea43bc1172132427443b86191f9921de84e807b212a1e8c6ff8fcd011601a408b90990a1a121c07c887708d6201c58e853f1a2e134c26b84db022a425c849908500a21bac84f84a516f921de43b8117213214342438b1d1a2e045484282d32102247c40592510d7e598484b491f890e045c84c80f90a7e135c35f909690ef42845e1859a8f473f3408781ea80f701ec2cdd085022a2dda0f5cb1d1a2d01ee08b90990dd21bac850909f0cc6470a032c11721324274286848701f2022c03d8f1f00ca07ac2cd407b9f9a42740f0808b022e4264286848701f201ec2cdc8150f46201c2df853f09a6135c5e4407b890e045c06d8c0b00c6345c08a891f093e126403d909b06d621dc0b890d9095211542cd85931d4247041b3927e923f0dac48f4487822e426484d848908f611bc2438d172126425484f811501ae421437490a096f73a845bd9096979f045437590849793468c84b4bc3822e1ba484c4b7d880a10e25bdc1ad03623dfc09290f4822f045c5bbcd17163a3f325a2cfcd02ea345a58ec175213522ce7e68d17206e05bc9138ea090072f3c3b146d9817a24f458e84cb0da231c459986c70e221c4c382870b050a1b644598803013d07560ea82752915258e0ce828b12c52c760cd85710db12c4e36783a7059e493405b94b895df08e4189905c937b4b644de813d15992b264b9813d13f12a6e5c19082916717e42f288b30bb9296e10183e1230a51da4ebc17b27511fe63fc8aee92c720c4a2248338ea63cc21c4c3a31fc20a2c7d0882722a20e5c29491a507111e0e1d186cf05163e844138529238646948b947338f0620cc4b1830d0e662d1414183a32da20fd43a8875328ca0b1a4b1c7830e662d144ab88328a831b442a08ec713bd255e3678fe105161c4c9a047838e662d141de883312c61b3c14593410e221c4c382870b0c8247440bd89570da61b1c3c191eb27ba06740cc8b7d1c8e52345bd96c926ce2dda3c1c783163a2bbc9c789d692af1e0c58e872707561da2399c73315dd20ce54d8aef0f0652ec58e47f9830e296a3c1caef00da2d14399d51124e90b0e1618238868754041a146b3aa024e4233fc83315f9176655e8187144917464d481431625173e2ec967c8a872b141828a688a072b1c1038aea8737007474b433986720e6c678846f19e50e6e239847720510ce680d8ced09124072055d4ef14d901b6a8080ab2e1647dc03696b90d520c5611c8c03015f150cb5b406d873a255c14783290156546c13a970b296e0eec8fb873506da0c54a3d806d0d9a1adc38b8ef30b2246642e7406da96e0eec1ce8957051e0ca4055951b0e6a0db418a947b0ff250f4036878323ee367c1f780af0d821c5c7798cdd0b2647ec19c81d72ade137c2814339ad161aa445a93ed159102be1ce8957051e0ca4055951b00da1d8c6cf94b707761cd41b6831528f60a343c191f706721c5c7798cdd0d86164c0578ff10a0640d424e85810735140e9718057073712ac33f4339a96e0eec1ce8957051e0ca4055951b0e6a0db4a3d943d00da09d43c1970b23ee0f4c2e794471fb50c564ab832901561cd43fc806d0f065c2c8fb97091cbe15a407786b72d721aa411c8d9f070210341a18e9d19423a12055d501015502beab780b90b02140a055d1f7067202bc31c873300da255c147827506521e0cb8594b7062a1d443a787730e2e02ac2c0839b0382140c2e78567828e159a1cdcef3029902aea5b83290c721ccc18a874f0e2e02bc3a887a906720eec055947b08860db433b85a4815752dc19486390e9e02bc3a887a900da255c1478783073a065457e81d70156337218ac6390e6601b44ab91f7062a1a1c718839b1eee1accb1d439ba3ee5c2c18a8687128653cc7188239073a0eeca5b863900da255c38d8bf707360494b4592d3170e2f8c1a8816917a90e6e38d8bb90686128c20c81d6862b0e741dd94b72e1655ac05783390c721ccc4ab828f06521e0c8fb831528f60694692879f06da006c018871721d21d5c1a187a90cca2f3a18ac3bb2e1601b44ab828d07363c4418a81190c610e6e1ce83bb2e1655ac057863906521e0c2e886cd0736519c25180b30026237a2e8d1f7067218e44ab827506525c2c77985ce815f255c146970b07760e74057831507ea255c25a83390c721ccca5b817b04ea0ca4b8591f70e9e1dcc38b855b0ba254045e485cb17852f265768a99282e29625e1cae913a2234e09e94f88ba352dc194863912ae1e0cb8580af0d7e0ce48fb819527be3bcc13a87732a02173e2e793ed1c66150ca8e45cf9592150ca8e8a9115124e6c54b4543845e53cc53640af92ae1afc35c83390c721ccc036828d06521e0cb8594b707760e748fb80df01c6150c3a787730e2e) (ReplayFast.packedGroup 6 0x25be5628a0713ea2b44512896f15ae28e4101813d2bee285c194945302f62b44512896f027a07fcafb8a1707b60eac4f081be95af2b5c51a85ef0d062b444b78a2503fe1dbc38c8b432d02490c2b08a37026e18b42fd93cd23fa281c50b940d06525aec33390ca95af2b44341944b06e22b444b7813f144a07fc4fa95f7142e0ca41ed9165075606fc0bd89e1aa064e9c4f04ad18d0647dc5038ac593ea4e3c4b74aa78bfa28da4fed23d0ea6206a37ec3af0df91a0e718868290bb00f442e92ae932f158492193352332476c2d0451b863e520c9e6930123ca146c0f08d428f070c1c43b42dd85ba2df21c4c3890f050b7656882dd158a2a9a16ecad715d618e44fe82dd11022b9443e89971a962ddc78e8a1f1ca219bc36984f30dde0bec5914ad793fa0b743268ad707122f0e1d5933e95af4bd450f4ad195ae27f416e87710d9e0e8c5bb8aed15a22b145538bc30c8e24ac11583912d9e3d5c57289971fd23c7450f4bc393fa1dc431a957295db3dac20f86331a392b168fb89fc94d34114a6649fd95da2bac4fe8aa7158a0b74534827505160c9c50f4a69adbe1b4ca4149fd94d22b1493d89fc95db2b145768f23154d2bb699f8a6985ba0eaca66919e87a30e7c1e845438daa54d216ec27315d629a4a1d89fc84e754045768bc304e62f24568427397861a5c2a189fd062620a411c905b05ba09ca5e4c6a50a8627f4189882904723bba5e1ca692a022bb44fe83030ee2205c56886a300ee27f4414827296fb54045764b7b8ac232e25bbc69913f908569df9613070a180c10a9046862f1d543a98316854f08cc18282a7067606d484348eb82f623aa5b8d5a70eba49224afc95f069a3582345c0630d152d8e8229270969f4afc9548119263a2314a6f4b45a72e0214b2394ae964f1a64118864a964b3bdc7b4894e8d3f1a7c55bc077052d287e55b8187143d2c763b8893695bf0dec9864a8781f64c845924a5d9b66263252ac18714a9292e7f28a7293a704f44ea4959ab9a539248fd519233122ce2f78e7c90ef1bcc298919a902b17c48c8431186223b82409d60d25e5203e5b885b116c520361318c7a901737e47028261191d20261948f08900f17445554801a1fe43e423b8d448f7f586483447bd877e4f0a3dcd0cf1a891eb653b83af1501193e32789d28f4729744f7823313b51df60578bf68ef332143484651815e41aa302c06121dd176e22d87312ce64ab22e7cafd1ca1166e09f813d154502a60e98d95022602a21dec5db0f3d082610496590c450a0e1ce8283077a0e5a2ccc17b07564ea229fc053024a07040a4450f848600020eac5f9074e02f40ea88708a1b0414790803d0ef9121e05b82ca88d717c4a4344499aaa099486d43fb92b235521c8cadf030e292a17ec95d27190b76241864a85932c9c671429784620c1c139420b860a0c0c4f941eb83b60f3434a81db862608e45a780af06f641420d7cf131a0205a47dc41218ebe1d44a7d82c907e5045e014802f2041042e9c88ff281db0dc48e640bf893207f2054c4fd0ef24c22052c01b0662481c05f407b8a3e126c8e240659f56011426d80ec800300047e64041a6b25232000c001163a345c0208f1f02c61f8c750404180823a840b8909a80832c7468b88190003036c06f807b0e1e3f340008dff021e345c02081ad02de22cc75080531f51010603d80011bfe043c68b8111210a045c84c810b213a14347e681e100821ef49b69081044a048409680df01c205bc4598ea10652014c14880b1029101060008dff02420444842810f021642747e68117213201ec06f8a8707ae42441ac88b28003042c84e8fcd022e426430c850d090e03e404581af0a7e2024403880d0f261ef40208a87014a0004021803908d640e468b91df210a0bf4054404180823a847e6806501be06b40d88b7a835f045c84c84db035e424a020c1172132042c84e8fcd0c32143424380f9008206d40f59093035e4a1c05241af80ca045c84c80e309a6135c9789096831b4a5404140658b7e01940c68f7f035e37fc0d88fcc835f042c03d85bf031a3c647bf8065035a3f340d78ea1024e34aa0c6c065035a01ec06f813103460ca40c68dff021e22ca0c6c59b00f601940d6813101be068c1c89081011e23cc84882dd021642740f682fb052e063468b8fcd036a3a8402682ae831b045c84c810b213a143403d87130e1e1c5424380f9181601cc03180392c221a2c3c29181212e136c995909280cb3f3403d80df00ca42440ed818c83d7136c9438ee280cb042c84e81172132082c6ff8065150e0f5c842811503d50196085909d03c2045c84c86190116143424380f90f721efc407853f0eca135c85090970d7e0b74032881500d24252105c1172132042c84e850d00f6037c08890851f9a18640f0812103b642441eb8a870f72204c30241db825a0d640b04121821e40da085c1211f9a042c84a8597031b426c0b58f1e8217042c849810f1bfe011408b909909b63eac3fa88010f26247a090c10b2126045c84c8d170242425484d87c10f4637fa090c5970ca1042e08b90990216143c28590a1212a035c2cb909f206e045c5e790988217426c0858b4500f61c3c38a80db00a204842d1840312a22e0c90a412180f61c3c38a8359025a165cacf410b9f9a424458e8d1700a2426c58e8d17022a421416b87a31bfe)) (q (ReplayFast.packedGroup 6 0x267c3a342c3863e334a139d2e3206901ae43e806b23ee1dc43968747118a07745708ad9084609cc2d682dd0be6466465c93b30a9a182c9138b0d161109ce21191f70ee21cb43a381dd00d6109c34382730a8a0b0c65d82dc8587487c46142738502129c8f491550a760b72035c7710e5a1d1c40b882f074a47dc38c887d2ab209cc66085f3233247a43048cb910de1e64161860b0aa6522491381192cfa24647668dad00d6197c3654cc1902e556421a854f0c424fcc6608da122a909ce3b8872d0e8e205c43e9559086a0e945658cdd00ee16c42108d691c5208146478cb9298209ca66ed55915a9330640b84d3083e55642a7843522a9323e96d875d05f9255e3b888c58e5a3dba415c3ab27411c06755800d1d4e45e475241cb8e021a1c78a81ca8fb74b8c95982ce8a8b20bc1f3891324fa4c8c10ed21b03f907763968c8e8397151436a887d0c9a109c3b8872d0e8e0e9435588c51a961b3c2f685f703ba072ca4492c5043a302c167421d8d9e1dc4396874723ee49dc1868d9d043a410c255871112ad087622c8cc1043a415a0eecd4b0bda1b3c3b8872d0e8e1aac43e87db08b233048d1935924fa415c077805510560c3c18681dd271120ae591882a8fb7352c2fb85ed0d9e1dc439687470d5632ec43e91f7247633743ed891324fa4c4cacf84ab1b3a1c448d889579fe21b0a3edccdd105e47dc396923b1a9617dc2f686cf0ee21d1c355887d074a0f9c18681fd12ae073c3ed93f9016e4d0421e914328f933766a585ed0d9e0e9441791f725c632fc1f38115061a07348da8957039e006c8e34cbf859e013c8fa48c58ee21cb43a3864d0d56109c2a28cbb0daa21f48fb8239198248ec65f8cdd05024b8ca8588c517863b32462c3a5256a4b0c08a9035222e4694462875d2291337611c91f712264ad496181fd268e05847a788db0955330624f84591226469483e4cbf847248ec5969043258a15b4b4584ab27b2244a65dc7710e5a1d1c8fb85f327025a4c8cc91e90c0e32e435582390c16081424d8899064a410ca4489130e223302349c4972b3d151636a887d0ee21cb43a3854519720b742d686931e9e2b5265cc3a523ee17cc8f481d1040a31c60e781fc8a8b21f465d82430c9a109c3b8872d0e8e47dc63885f327025a4c8cc91e910de1aac11c860b0a8a32e491382ed123131c639682dd0b6e16b43498ad5159631c4a854cbb8ee21cb43a391f70e4a247c16e85b70b5a2a846478aa299733f740ba8d28991f542c2b0958918e3125c5964427a3ee4a84a1c8ecc882b109c20a4c0ba4fa4c8a5e7c7a3289d2f26a3a87f896fb49e450f4905920a456413582651d112dde82c908b04c64c6a58dcb1b2a652cb62b09042963b36e47f68f2f02c63aea4f4d52f13d12c6e2d6954715050b261648efa961b05d40b58cbe96134054675816d1e012b9667c8b2d1e1d2b267e18ce102e639b24c2d3b5130a33c253ed4011c82491a4c2c483202525fe4c28a7d12fd04065648107020231da564ccf101f637a226acde31bd213546f34ac5961a2b145848ac915c92c661408e29248d2b9620f8ae495d710849f24ae5aae2192a324d7150c912b5e0a094a4959308c45074ac585ba540458d8771141e205c118944f16312a9ea808b1a94773c5416e4a39aa0229ca51bc187064526464c89209131d28d63359432821b356c08680ff1915289629e86f2942f0e9c89b4a0787b249d417d822b2c2e0b1a4fac5fd0ed927862db85b10721146e564813f0282259a184c3b129ae0f6c184851a936b48f43a987d690d3179c43444678ede2c72032c46700c91436135850c822f006c08b4487874e121a4b7c13127f52506367954091d750cca964779874e459a2d7c6390b5d1b7e3858778818b044c062463d824e4d5a1c6c63d1fc507c60f8838c87731b7c1dc48cd8e62503a44cc773204d21be02693ea90db1b3c65d4869a6ca4eaa349c6932a2920ae1d289b48f5f208c41547798e0a4e12358c71b21cd18961a3915e88a718fc22946038c721ac21dac465202d0ece02e889886df108ca5240a98aba02a40bd85c6864b1dcc38d88230c4a5a743d29227290a0ddc396930b23b22502191c9f50f5e28943bc836f075625bc341886f10d221b446683af07660ed450b83a110d60ca451b9195072605ec4758a350282165475b962b066e0c8c19d860307fe0c9402491e7245523ae2f9872d0e324c942b0933511d523363d78a250ef20dbc1d586830e5a25bc38c886f075e285c1d0886b065228dc1c988cd0bee4c942b08587028e23ae1aa934d17ad233651c89f52a5228d23d7c77923ee1a0a3bcca0713ea0c7c4b783372aa204dc7a78a3486df0dbc51c86830ef247dc8f88a248ef327d41b78a3912de1de43d78a352a5228dc2f69161227623ac50b47af86de28e450386830e5a25bc2fb85610b42073c8f9913b154d1de63d78a0686df25bc34185f3289623345129199074a47a41b7860925b61de465e95c5039e02a23bcc96f0d0621bca2588cd144a0dbc8f485310be60e9496d91990c16181c30496810d0e1cb4a1f81fd2b8a02a437681251d520e343da92130da61de451d854b0c72062c36548cd8d0625bcb4085f32a6e278456288cd07b527861ea868328960dc41a689e1158b04dc4fa896f0be61a0c3b7862d0bf653824f0c6832d0225bc2f9953703f9) (q (ReplayFast.packedGroup 6 0x4e5cb2385cd0e3254dc820836b16c21e643ae876109a20bf41fa92151292163c58e80d50606298a06ad51f163a0c0c4be40478c72011c0d9882f0ee247dc38c81fd01aa15340b0931524364ad46cd83f481ab1dc439587470d4a47dc38c854d02c24c5406f80f301aa0daa0d9c04723ee1cac91a87710e8e1a9438c82dd036649f410986630cd6090c1408561248e0174a6e428184720b7431094c904822b344de888129963b52121d1f700ee16dc6558d2314fa15142cd833f0b2e1e72109d59f0e2a15a42b08fa30482084c3cb42418486263a0d9c63905ba011c8fb872b0ee21d1c3528719036609044c7872b0e3207f42a693152b3e53fc2b48243959a1f44567424180ee16dc437853d1b06084e578816103f906ce16e80470ee21cac3a386a508c219ac0fe8597036601dc2db89131b16170c67986191b0506ce02387710e561d1c0fe859323ee073c16e92350d4a263c10081b30c4226f474041b3a802491ca6e854f2a2e015c0d94047a3ee1cac91a87710e8e1a9438c814d165a0e6c8ea856108c219ac32e804702fe0b741098aa1117e2b3c7c18aaf27de016c1c08cf50eba109a109c2dd00ee16dc48985c30a7a360a0bfc65d029a4cd4b52405f84020b72023d5c308190116ae18951066500564ab806b0ee247dc396881b002a011c808805f165a0e6c8ea849f04b205fc8fb89570e5a1dc440d80470ac201ac00a805f165a125c9928045039e09042d0417f80a65c948ed8918808b255c02390110ee2206c39691f700d6005402f8b2d092e248c3ef845909a20e6c12c849b093e4754985846502ae0114011817f02ea3f047de84db09a905fe83a8e3720e50116417806b12ae11943b8804723ee4c2c808872d002a017c596881b093e125c24d839b04b2248c3ef845909a2055c8ea85610ae60114109817f1322218c4e1421398f205d46fb417f8362333c0ba8f7a808b36bc7da81011f823d847de89dd1f7e375c284804507ce0ffc3f78fbb084a1e6c0bf821d0fd5055e2b0857304860a04109820102ae060a140c23105b9060e6d78ceb19c633346788c7719de0114033820f0fde0ffc0c1877682af09840ab8fcf1bb23d8c7e982c924c2165c7ec415782ea055a121c02304c2090c0ba8fcf1bb213647e94243a14e38dc85642138462264202fd0110ac21dc440d872d105e47dc38c923d248e125c25284312cce15242d194ff2b3e07dc277802924fa017c1f3972509723a440068daf0426010ca0382931966141c14081df04850a0673782611929090e07e80a307121e4410ec0672d45084e64b8e9b02ea39b2023c01512ae1dc440d806b23ee053415a81cf008e4b8c14084a7093e084c4ab87711036011c24f84a705024b8c8fb82b5039e01ac0a680150439084e141800c808f20bc8fb82b5039e011c035814d002a1cb438c968d048608e448283e7256a3a440b0802f00360474b0583890586084c221913329e212e2221cc9304c2395a121c719105e47dc39682b5002a01ac0a6968d039e011c3b8807508860f9c121841924ba3a441c4818708aa0b0c1bf8e69192605d472a4243a3ee053438c872d2d1a090c1c4845510c64dd457c4455ab5a2ae2121c82f23ee1dc40a6807508860f9c38c872d2d1a073c93c838908aa090c4c48c7504c2513a1c4c389193111564cc96b51551110e1fa805f24350e2675681751cdd0ad6035814d056a07f2161cc9b04c23a2a15ac06b029a00543b8895710361cb48fb92e30502129c24f800d0a920874141c2390886115210ec00d052623ac38086910586090c431898880bf00bc93e82591209011e035801512ae017c14187711036127c1c491f7105e011c0a683e7120a49f410e4283a3ee20bc1ce872d0e321524141838907ce0efc15a900e8587269c16189988d2321946e491790365017e8fb882f008e05343b8881b0e5a08e402f83e7120a4b8c14084a7093e0034348854908851a4611c8455a80e1a4a221c865109a37243e081b280bf1dc48fb839d029a35bc02f83950d22073cab5845507e9017e6b7882f0ee208e40a691f7008e0e7440d872d0e321c54198805f2b3e0e5c24f8c70856b49f490d959f0b4a1c542b4844323c65044876823d056a013c25585212342509a2a4c1cf0a911a4e74d8e991d261f0474a4549a3c2169222ad2c305ce4f9c0fe405f8e2a1c4c198832f2b3e127c24b8455120a36a420c805e808f01fca1a92a10d21005603591f7026e00549238046802b01ac8fb8015008f31fc2cd8e670a9100568fb872d12ae1dc440d8497094212940358693026e119438c8561202248f421894ff2b3e168c277811d039e599c4cf89a102e60054b92817113b900560238137097236bc5648b0900d259842008ad90fea00546904b0982e233b256cc0692cc210046be87f518f600561078014959305c467749a1808e244cb928dd1134209846468d731af635f46c149a1a15a42a48558d7d1c05267e4cf8d0d02de3f0a4cfc13702e22b22349c137045649f44cf85610d26491a4cfd44f18fd166e2cd89a1028226223dec7bd256123162b6803100365372461c5690f3d1c862b092470b461c842d0486f8ada56e2231c7df029a118cafc85611a351ef600d801f2b9e05822c6cb2d0299154eb238e290b1915360968820884f18e433191a30d85072e95a87bc80d7072c035872d0ee2) (ReplayFast.packedGroup 6 0x13d456892a319610d9e8fb83890e6a3bcc320863f067e124436780750ac21c6c1b3815f0736010471486ad25de0e1c02d814709ea54041f1cad316621fa44df439b89221b3c03a85610e360104977838716f610c4026831f19661aa422c84ae86cf1cd403a836687133bcc32084910d9e1cd403a815d028a04e41b387350f5d0dbe41188ff02ae32d21b3c36d246246e219fc6cf00ea158438d90bb240e0a2c092853f1d3e40f2192c71b070e4ee4a87431f8d9e20f43ef8e9f21660522161c4992ce502fe09c873502ba02fcb3941398ada05741968029005e1cd418f96732256126424b82c3081e5a041928773029a10b42c18d1924fa2264a8083c106da04e405796b91a210c9618f815d0e6a59cc24b82c32d0215b4895815d065a00bc39a8adf19a10b0e161831f02ba1cd4b398497093215b4895832511fe1a64023432582ba0054b5c804685870c7c0ae87352ce6125c24a8029003600bc161856d22561684092814d0e36160c19f95db02ba1cd4b398367065a00bc36f836f064a0db21b7c1f9235e1ad497c43678ada0574018801b005200bcaed836707ce4dc219fc71b02ba00a400d8735005e0b0c2b6912b065a576c19f81f915be206c3aa8f5325f2373c360839925250cfe38d95db0e6a05742b6912b005e59cc196836d26e20c96ace8dce863f15b4018801b00524cbcb4b871b0bea390c8d640479ebe2c4402342c388b259cc2b585a2845f2604117851a85072f043b142818e6248d2025c73d033a012a139d50114e64dd45364243802a0dda120d1bb010505fe642839481ab202c06a8c7904d237b206ac26f1019027eb479439058d01ae139814c808f332c0ba8f0c802b0054023806b23ee05fc4b4831f013e1dc4396874701aa500428d833682ff027c8fb87710e5a1d1c06a94010a360904121817f0502027c44091f708420c8cac69551141a157450785ad2c950a068fb9551179e2842121c17f0ee2205c19184210ee2027c8fb872d0e8e0354a00824282ff47dc3b8872d0e8e027c06a94010a365294a00824081ab1cb438c814d0b1a15848088cf508660ad432e96a4813f1dc4396874723ee05fc04f85b70646205c06a81370fbe05342c6833f093e125c4918d9d058614ec1928137040206fc04d8d0e81ab05fc04f85b706461dc440b872d0e8e47dc38c828106de47dc39687710e8e05fc04f85b70646205c2d6868701aa1c6439685b706460a0492384a5092e128465494ff02ea5c32140c5b70646146c09e81730ac2491c4b88979094a125c250853b2cce1b7469086551ae1027e0bf86130ee21cb43a391f70e32027c40b83230a9e14f41418b191b060a04773816f20510a062a782830ac204dcac18e52813f05fc8fb8281013d0dbe29d82c3a6ea2822140c53b12e24e3c504409f82fe1dc4396874723ee0b0c19f8281013e146c21a8a331da90a068fb872d0ee21d1c0bf82c3067e184c343849b094246c4923825b0a363ab476d82810caa1bb219fc58d09360ad2161c72d0e320a0c2b09667215a027c14082c3026e525c192d37512d10b0e923849722c6195436e409f856a491c04f87212d2e44f43de42b588c61632141c14d0a363b9a140c979271e28420bfc17f23ee0a044bb938f15890a068fb82812616090a140c77123ee22cc121c51b04834dd4505417f82fe07760a0836e82ff47dc4b88945141102a649586fb0af901ae023801500d621f40bf91f70152554450740a982820e943b8872d0e8e1a1c38c85f3233247a4b4991eb0f32078c2fd94bf13ce4f3c7e580a882ff47dc3b8817f0e5a1d1c1c88a0b29c632e20bfc72d0e8e0774aac406b808e0054035887d23ee1dc4396874703ba205c343817f0b5a28fc29d80d482ff1dc4396874723ee07740bf853b048228fa0bfc771102e05fc0a08243148a108c2bf4243a3ee4bf4120d551141105fe3b8872d0e8e47dc0ee88170d0e03569098a4c80d70054035887d064616dc30987712ab210d45198a3f0a6e23f2035c015008e21f40a08573064616dc519857e808f005403587710e5a1d1c02389f701aa0b74343853b02fe084e90989fe82ff33044fb40d5808e0e948fb89ef0ee21cb43a387190be646648f48cb90f32078c2fd832513f61c9c48f89f90daa47ac4ff8817015101ae00a887d008f1dc439687470d0e259c023881713fe18d4035814d13f2146c49589f72b1a4dcc16e406b808e1dc43968747102e27fc4b391f726160b74100806b248e105ca3a406ba02227dc4b381370b1a475424b892313f647f44f893d5296a2762023c9670ee21cb43a391f70e320c8c023858d08c605fc16e82010b6e51ca023c32312ce011c03589f90a3616c477380d50ee214f40d9cb6105b90356191853913ed01ae1919401248627dc16e8537040216dc8144047808e4ccc19189670ee21cb43a391f700d6152404f89f90b62213204fc561118a567a035c531082e0c8c343844100d627e4a0092430a9d01ae2d8848e808f0c8c92389f90a3616c42108ed4802b20bc3b891f70e3201ac00a872b0e8e1a9491a8187008e1734b239397010a38a4908895d16324ebc06f801d003605847c080d505ba18840d9824107c6027c1094241a78620d2109c71706660e2c4b7904f109a25f20d9c5690f3e090442694d1132503568fb808501be484400d816101c64ebc3b887471c52)))) (q (q (ReplayFast.packedGroup 6 0x74a020d50b0bee48f401185610e5a410c201814500ea03e473882450e360cac0a5804102a63a7c9a6887112b103e62fb80230ac21c6c04a81cf1e9e051c0a281c101f21cb4a8585a308060cac01a8e9f0ea204e211ac1190a9e1b448a9418387da0cfa07cc02303060ddc07c41839e9e051404a814701de1b3c01181cf0e36208c6c7823505160a241998035030621a4aba935a846b008c0e78f4f1b1e194c0a28095028e03bc03a86cf038209142b08fad0d924234b0688dd0b3e3964b68860b046903e67a78145012a051c077871b00ea17dc89b86cf0382008c0e785610eea03e47d686c9207a423418693ff088e1cc48e088cc81f31c6c03a85f7226e1dd47a78145012a051c077824500463aa414483f10306153ca8080f8867f1cdc5b388890dba1cca19cd1c10c8221b2196d50127250cae03a8a85048a39f2192c37722390c7e5b78aba848b07940118245255a176c017812d08621c6c014936e848b079420b8245059354045e442a9a54a0b3a085c3cb021509160f280230ac20054396932d0ea648f4821849706e21d320f2d24703ca542c8ea41e5a64a1d4c01182c9265a008c94893250eba4044923950b0552481481e807f10460b2449187df048a468cb3e84d11b3a07942d24245a40a5404122839b02321f8a164c2a92022008c94892471046005418786a90fc64f1c25742a980ea4c943ae950b2022491c3a98023059e18ac67280df244e19d41548015109d0aa69968378848b0dcc3fc8e21148e143c58741e581c620620acc03302031b3c32082890201054e01a89512db104e69a6903c82372df416e405182720522011c15300460cb4028832b02362cbca8581488237008c389832b065a01440a9818306521b3c39a80750ac21b0c3648097050a00d40f284170b06100c2148fdb125e168c0a4852f02be0d6c1ac8afb016208d42a7811b02b24d4c31383231f8e2c9ca02411b8d9e1c4c36186c915f60aa408d42358c0e267208dc54f023507960a9802306560cb436787130d92025c01a95bf08ba117c82a41838d9e055c3648097006a1f7c215844482af0264a4f415380a21b3c02d805900a64cd40a990110bea4d0c28284c51e51054e028802300b60164367871300a6248c03a82cf0e6a054c99287530fae1d1c1a48347068a473cb3d91a3084e14ac8d286c282a70144011805b00b21b3c3898053124601d41679335009a007c00c856102a63674361815708b611649a386a9216d055e39a85a30956057c009415380460ca4028805b0e26051c4919501266a013400f83e302ae468c0a941578a9e1b3c361879727161202028d2b700a103e63678775111238c41f786af22390146028802301f21c4c2b087f124861b3c03a91a30d861b4c923805d0862015c06b9501059e27f4444935c80a303e4028805d248d014607c805100ae491a0a9d67d1b2e5082080c6c510721b22028c0f900461de4a8081e50d9e01d44a082cf248e006419487350ac210c402883e3125e168c0af8349115a189a07cc023065a0cac38986cf00ea158407c92ef006a054c59784030d920a1408085f71eae20cc64e87e5065a0ca43da95c724150406011832b065a01d436780f925de00d40a9840303ca1c4c59786c30202490c194950102ae0f8c9c9818283cb1cd42b095eb1369055e011832b065a01d436780f925de00d40a98713165e1b0c0808e87248647dc0ab41838d9e060c0ac83388307106c7954159a72e4fdc0404157aa021b4c4448e310dd9054e011832b00ea1b3c07c92ef237d0406214924681f3008c195823c817f006c02e94db2d920692011c1010046490c779863f0c82124436780750ac256249239305247a1d4c05f815d21da4bbca8080350862153c6da93930efe320c07c40bf804615849219589248e3bcc31f86410e6a37f42d780bf08620c92080c0231de6190492390ed0046491c2b095890d9e1cd403a871b25de040405f8431070d0406248918723ee008c92184911de61b3c39a80750ac21c6c97783870fe2190436791b90d5a320ca8087f902020b3c9cb80b7116a2b443468a46820354042e688890a9e361c775816f205503e6444902a808300d4993814880470d9c39a8ef30c8218fc1c4831f05f60cfc09b863309221b3c03a856105261c6c02091b925de0e1c01b805b009a014c1c09335028e33d44a0903d0ea6054c35e86c107361f5c3a38687263a03e4951810100464dfc08fc2dd0b6a08044c6402382b2008c67882611fa9008e011811f1f9e37640ab91791fa1008e033826118ee33e4666802319d20b8c0f2941a82b33d847dd8dd719c23efc7da8fc103ca0b8434541019b5e23fc0808f611f763f0c6708fbf1f6a3ef47e48fc103ca0b8424185152c210406080833d02b2060c191807909561e1c3c48597245e1ffc3bd86f3046a3f647e78f631bb249847e94235867a083c1228235124e4d2c8024183a76a12244c2415999c633e46778ccd19d2083c28a815881f3158439a833d0ae6168c2d7846506320dbc07c8cb502ae0b2457282e31e8e1f1491787930f0e01e463b80230306028a1cdd50106f64e4c0008ff51f72339c7fc8ddf04c2136452343678e6a3bcc1c491f706ce0f0c1cd431f80ea158438d883d070e051c18f439b8c7e190424886cf00ea158438d95fb00824bbc1c3839b00b601340a385af0d5a) (ReplayFast.packedGroup 6 0xd6c0008c811c46387c6f8826108fe000a068c08b049e37f4a018e27000232047118ddf1be2098430c887a819b0e9c166932303ad01fe046808f019a01fc068836e80ff0e9c03f80b1016e0ab405880b7074e0224046808f240e1b3c145871306520cc484683971672239416e82f9262e3d949ba81631de10ab6044808d011e481c3678e7905160cc426f908d1f120e5c45e8f650c323e32066c07f0bda033418080bd011a023c4b1821505720e6c7c48f9d05660ab4178962716250e6e046808f0a760e1447a42b9817a0ae429d83af11e90ae61d38719011a02440478fa71f120ae415686bf27823e447d986e71f2e1d147d8430189be4a2a10ac08d011e23bc7a888b8819b258c488808d011e040203fc3010ea201fc0668197033602c405b86030d861b241448afb0a250336149839b019a0346046808f06722434067c38511f1033606480cd019e034404689111296085450f439b80fe0c043a880b703320e0e301866e80ff01fc18093ff0ea202dc05e8383268a144c2668603043641fa1c1d3ff017a0e0c9ff83898356468c38c872d1c7e169ca9180f320750e0e05e8159016e02240ca8199260e00d203fc3010ea20224046808f013a01fc1b7c91102030e1450f409d816202dc05e8963032a0664145900f0b9e0564301915c80ff022418093ff09be1d4405880b7017a0e9c04e807f09be1d440188453099e10149058383055a1f6c255409d86024ffc26f8751074e451c0808033006218fc267840b241606ac1c186bf07124e5c8dc86ab013a0dba1c4d46d0e8a4e5c33a4383a5520c6a080c08906024ffc26f8751016e02f403fc07f0636040428992bf09a1040605880bd02022ccc0cb84cd0cfe469203fc1c7016e0e9c38c8289055a0a143608035291e463409887170e7e1cbc395874100fe4364502900686df1fec1914301838e1c6450b42b5ad2609e415a42a38116023c483889706460c0415143678be6466a15ac2b511723e1c44642b5856a0e841b3944123162d0c47c436787420d9ca2088f686cf4b742f9876f247a208c0e481c30c62465c6d742b58542571213cc01511aa0a8413c839d2882240213cc279056a1dcc04680910ec63a8c2f789531d6e251a13cc71b128e09e414ec853011a022c83788d484f30ad4044808d011e0a741a288d52b521c1413c835996720d26367828b28b90d1644388af011e505c46a429d91aa0ad4a208901053a56a43848fe0853b0ad478882fb0116023c4578887045a0a7215ed44111a90ad615a82bd002a0cfe4a98339811a02442e442bd802a256a15ac01511aa0ad497d88ae856b256c048808b1e0a24d4046808f00fa09e67a88900844f1994af041a5845a21ea0c7c3a70bda2c4c8fd8512830703d411341678bf21b346f785050172055a0a5cbcb177e1ba45e8410b8e362d7c61f404587823e92016c02d013200240309221266a490c411802300ea158438d810b0e6218e424883390089042e4118009005a139c122809900c2005c91093352486008c03a86a719060dac3058d25139220c41bc86b3220100b600486d12486005c1228023005a024c05a810b0c12182c07b8b41057a1c2c15a410b8012208c27c836a805b002436880750bde1c6c28091a10bde00243688501266a208c12280230ac2130ca1b86d10c064d8436482890c090026011837300120914011802d29ca04e4a7384092a0219bc1c183cb272243e440090ff08de24cc87e402d805a005c411832c81f327145a5820316d900b60048245004600b407c9501161503e612294e71046153c0a58ffa805b00b46ef8009048a3fe407c8ffb09ae042c0a5c14b1fee11bc7fe414b9ff604e47fa847b1ff904e620194e481f3091407c8ff723b2153a07cc24501f2153c0048017048a008c03a8823266a3ff4b4b969f034a24cc673847707060abc851410baa022d7207cc18f0a9d02063c887ff09790026921802d002e09140118561248e4adcb4b80810012069409c85a5021603e209cc245248e5a5c00b92b70ac2008c0169243010200240b0410ba74a468c28f95010216209c9c8410b9bc2401c4ea400981e6553497880f9039e0cb41bc86371cea3fec7ff8ddf1ece00247fc40f98b4a35fc2d04081a486005c011808103ee0de41968e751ffa059c77e4081a4864adc2b08587248e13bc3ae861124da14ac04093cb0d8502060118245248e5a5c98a402d802e18ac011802d19ca037c04092270ce902060118378805b008c1bc9243002e0914011862b005a0cb404095010e390206987938302263932016c62b2d2e360406f81611c91005e00b85f700ea03e40e840178082008c00b83770295005e011802d0e36091407c804100ea17dc2b08e7101024e7436781450c06042c13c87310272573400b8dfa8297008c12280f9008201d42fb85611ce202049ce802d0d9e0514301887f07061a5c50186a71ed904e601180750ac21c6c398849106720cca085c379021604e449285bb1a9e01dc502413987960de46a290ff02ea3fca085c37907964e4487f8d4502ea042a016c561273a0514020807501f239c42fb8245004604e49248cad005a24e40a9924b077e4e04b1b90ba805b15849ce85f71ce202040a2802d00c2100cacf870f0e624df40bf86a70b4a18242908182827301d495381530806567c38791952be2428a040c081021e)) (q (ReplayFast.packedGroup 6 0x105c211813705620e42026c5e7290d012e005804b1686287a025c08d011e0e12020c00304f202340478837070a20ea013c08d0116510a005c00310a609e448d808d01163b944ad81bd026e002c921894680170a74001c003068a09e401389630006002c4a9402780060af4480400b8016000c13c808d01223adc01689468017000c4ad833f04f2000c00588af004e258c480402780060af2005c00304f23e1c48d400384f20ad400580c90006034c00180c90096002c19c88a1004e535443a402787622382005c1010e320104194872f009a104c02580030016009c9ff828f011200d403f83a12ade468c6cb85a501723cfc22887971b3a0a8a05cc0410742000c068800b004e0e3c02681010e320ca43978413009601fc1478089006a55bca9196090192022c006849d0e8e02e46f58e2d07ae386a05ccb1b02e23772026c00b0082009c1c780c900060244045804d1c56379c048808b01a901360058041004e0e3c06882a100fe0a34064800307421c6404881c70ec60c5c02690fb1ff20f5c86a404d81161d1494f92e303fa0d44026885f10f6558c439402780fe0104194808d012246540138e651b5e3e541a692e31dea059466c402780fe0734080871900820ca439784130096002c1478089006a465403f80b92a261d4c9af834d004d040603f804103324a12068c5f7247a01fe001804100160a3c03f91ed051a0324048808b01a236bc1c78e2b1bce03561eb83131c2d0346046809103824a6c9718f8f19b23de4135810080ff0104005828f06521cbc38c80890116104c3608ab32b8600d4029807f1902377c0ba8e2480ff000c020800b051e022438c83290e5e104c36095c3006a016c02c805329a6159c55986b90742022c080807f24360d441ca804d038a407a03fc71900820ca439780030016012c14780c90742022c013966b02ce1d1498c83130a62169463e935508b6022c03f89e116c901fe49095491239009e38c8413234659f42d2400b80820ca402580030742022c047839929460e4c005834d004e12fc0ac402780820e8419483930006012c005834d0116023c0138db70116003404781631bb5009e97181fc80170ca41d083990e5e1c64048808b011e430470384132632071c0e090c700fe412400580b91b2e009a005c08f20920244860808b1c0e002c013c027114a069416e407f811e3abc04890c10116381c02a800b004e0b7491e81410721012e020819d000603241d0871901a21cbc194886b00fe0e641d5834b051e4f248f6804b01aa47c443d40d58e320234048808b009a1d149e083130d723422026c8b5009a0352025c5ed0742012a080c08b011e2164968885e81a30104001873d01920344069c8a5163e2392068cf871e6a226a064c04112220324486873d019b3cd448440c98672244203fc3290742022404680910bda06747ca8399051e1b046ca8b72809b0b9c94d4041800608540268893008257da026c08d011e55740804041914a081c44a4027913a430a005c4ed2611000e068807f009a36bc0458091011e382c01380031c5657bc1f5400381220134045807f0006033471d400381a2000c013807f009a36bc0d580410122022c8bb8e2b0b4a02440458daf035636ec0478e0b20a6032406980910116193433b800b1c01033602080cc81a3000c013807f009a01040458091011e382c07a8daf01e6482c09991190e32523c71580d10d7a5152068c09101160342026c041004e000c02680f501e614a41e7818b098a0e22026c041004e000c03f804d1b86064c47392a9031d064e1c48dc2831f482c0188125129e1342026c72d004e000c35f8719009a45d40c5911920764f4a0c5c04100fe0234045818e809b010401386bf00fe0e9c046808b009a17e4b11818b031f374c6ea87651b8d062e1d39409166601fc044819322d200d402c9244809b000cb0091a328de0106001807f0e5a010407981f303ee36bc39c818a8083000c013807f0a4e1cb438c8daf241644642eb802f0e2e1844045809101ea14bc2958639009a10fa013c07f004e0234045808f032a45b2013c0410e7201fc045808f004e0e3c703940b02b3376c6db816b1c1d009ea0a8041004e0a3447382ed1f41009e0cc807f00821c64b35802727ea277c02d849c804f02240cc8541004e17e427382351645009e3668089004e237a020c1590082000c03f87190116023c0c7819708ea066c6e18e1103e20ae4a918b230e5e472215cc07f011600341d3808f0a3a38340eb8ddb0c3217dc156c39102820b720cdc38f0399065e03f800302b220147d086bb2831063e046808b011e4ffc8b6415980fe022c048808f0516382a068ce3b019b1d9471c404d8c5e095c7004041800601fc40281592511000e03f83a70bda000c0ce81d280070104001807f009a065c0cd86d1074e0224048808b011e132c49e86d911be382c179801305121504167945f295501362658dae800717b403f83a703a60244001807f0116065c0478e0b22ea38ac6f3821507ae01fc0268003a7fe000a026c5ed074e075c048808b1c2e49dc64480910116379c048808b2555000e367819b008217b403f80890006369414280cc8007460c2f6807f0d9e066c02080cd05121b0479885ed0a66460c83f84cf0112066c01a85690d9e065c02c804d00b6063c199811901a219346fe808b2806) (q (ReplayFast.packedGroup 6 0x1c6438d8019096e0574340401982c604b43ac874f0e321c6c00c845b02bb165c2e6862d16be2e6a00cc00500261c0c0b1815f025a1c1438c870728fe52041768f710d5e057408a91b500324f9a0aec0130e0a04b4a3f82ed000a058c0ae815f0eb21d6c38d8b9b17a62e040a695cb1f32076c25542e582c600a41f382e5171e045419c42e580520f9c5f48175187d058e0098005005204b4381870906d20f9cb724013825a1c1c009866b219600141ae875b00521d3c1a883f280270014009835105ca2fc45ef87590eb61d3c3ab816902c62e7493b880285cb1c64002801306a204b4383912b1c61004e096800500521d64382875b0e9e1c6438d87571882008434a82e5061e250c71893db08b6549c0a08283029a5224a7a87b700261794035906285cb1c6411c877c800b0c8c3ac875b0e321c6c002837700d6344a002c00501e61c641bb8b8f17d21d643ad874f0eae05bc0b48283244e2f6a002c029061e0c34002875b0e9e1c641bb8b8f07e62fa498b816917b5092e38287190d0e12dc7184029862a092c17287570eb64aa438c8373025a1c14381870705d64c7497982212b4251342d0802902c10c5638c824b06e630dc17287091fc21aca172d2a90e320dcc11c8bf7122e1e8c8e483b1186d092e38187090e32092c17582e906c9092e096871903d64c749798ca30526092c32687190e36119422d837b199234b45f48c3d1876142c8bc8169089e30e45ed87f502ba1e4cae587d31a29092e3578e3106f631020edc7050e06004c342412d8e321aa438c96b903b631045f883e71892077c38c95010ff21c143ab831505260c3409680f3234a4d0482b8c6f26aa10643d38c171766300c0338655008603f462c840b0dae0b94079878509a61344307876518d904b60ed9501062a0c341498c4117e20f9c62481df06de1d6438287090eb61d5c659850726823f84299935508321e9c60b8bb30496300c03382e1008603f40d3812d17c21e4c0d880a2862b1c6418a41db8e325ae466292a92a02076c38287030e121d5cb44824f20324a4c1b24389841e098498f853486df1c143ab809701321b2219fc0af17710ce640c8d12861331945ce830905790c8e38c823906ee2fdc18bd501015d0c26b8f92bd08fe3142142c2852c1a3eb215ec323030e0cfc1848323057a17cc155898e857b0af418483232d021a1c3c14309946e0ce41848abd062e008c53183052a4a22a218bc31711510d1625a9302867f0cfc15e4317862e0af451b8acd159e270419fc01515790c5e18b8309146e0b7455e820327c60c8a18bc32306720c5c15e8719030e263c19f8771251d0cfe55e82c1155e21ac1d594d512c6298a19cc3090bb20ce419183b124f50ce6191818715410cce36a87250ed21bb43b381ed278a1bbc170812e86571a242a143178d9a28dc1848abd062e0c1c19143178d9e28dc5318309157a0c5c43c8a3714c62b2c195833306520af4397875f0e320e4c1ca8275051a1adc0bd88e90ab63bfc4c7886b0b8e2b3a18bc317061228dc55e83390eca54d219cca3706124cdc55e4333861228dc55e86cf14c651ac99b432b86460c2451b8abd05822aba18bc69906450c2600a82bc86031efc83642f3816202dca668329208a481c59c819901dd0bc6a8b82dc857b1cdc15e8ad285cf3c8c0e242bd830e1a0a15cc0ff05360c2a15ac9d914c249bc4be42b1812e026498842a3865e39ca150c2dd1eaa287a14fc5f3142d0a7652183228533274c16e427991c603346e68e12849b08e4328424b83a63df40eb4235a4ae472a10ec7451b1908561d08a8c83e308cc76041d59452061c56041c78e364704abc91ed0b11000e001821c838b000c18441b7800632420d5c0030499069600187a0825f000c3ec412d80064a72085c0030fed0246001923e805300a4096812f0246344c32d80911d9100a6343812d025e042c0ae8731005e00a41258ed08053056c0148afc821719b422d85970e3238d4085419b9656287a0cbd33500a1064ea2d8256813f50cc04f418f8e521fe20c5cda3083e53a20acca7b040e2a4a080c7d7002a0dc206aca4108462922069d10915dd0346aa2953b14f5033e1019086819b238c3d8829920a1032685e9322817311949124091a00205c4890408faa122802046cadd0117061c524408990b650bc590407f826e0752026c6390c75012e181829e80832b6c4cd80a114d9009e36684c529321b0a001d5010005002e0a6871b2d49000e13c80030016009c09e88b8804f000c046808b0379002e0058f87111a000c046808b03fe04f40db4003800609e441d800b1f0e20b2005c04b0016022413c80271221002e0208279011a023c03f890d00160e7c067400b80821b3c005876f0e3244dc23585ef1252013449d407f8112009c04680911d6e002c3b7827900fe242a044c0030096212c005876f0082000c423808d01223adc421807f8bde0caa025c04100060234048804b0b92211a025cee5008209e404680910b922432020c00b0e32000c04480410bd601f426585692516474c6d581310bf600bc00d936f279e10fa020c04104f20334025404d8122022c21184e28083012c772804b00060244045804100fa3c1441f404b8d9e002c38c8279009624443b785e722720852025c6cf0016000c025839f00fa0134496884b011a024404584e3037a) (ReplayFast.packedGroup 6 0x3fa034c46504d65c0c034942b1819057600380cb008604b40aa828303621284014846502ba087c91c82e50f0e1fcc61d942b18710b96002817517ce0d945f1415d88ca0b943c3815d08ca05d40028be706cb09ac74142e5800a1d6c3ab82c7094211943f982f505ca3074a158c1e85eb11945fd942b17f10b963f98465000a0b94615942b18510b96232871904d60414169829500f21e343f0830b05670f540f541b188ca00146198c0304d6041401e81b08507055409680cb08ca010c0038005093612546198c03005209ac08281b180f21e1c3c4922f0f265c0c60b82b305ea300c0028c330eb61d5c10f828302262fc41678bb312c21f2c0d88be08507025c98b804682ab032c232800705061254014812d0936300c0028c3304d6041403c878d0fc2193402187590eb61d3c3ab8bd310060c3402982e502a90c3660180050eb61c643ab82eb859e0c5a172c0051866041413582e5182e0b5442e833d198a0f5418582b905265b345d942e58e0e57ec017939e850704b40658465000e00143ac875b0e9e1d5c1418c33180612bc62c826b020a00f45e981811006318402d82ea85071934b8841ab8e061c1c0d2c5210b3904b60218719173a1aa4065870719ae44ac9518b8e8197001c38c86af173a300c634812d06c901a60028c2b2e06303a021c0cb0c9a001c172804308ca01a45c38c0317f63004250802917f20a0c0aec00517ea1c6492a8bf302da2fdc1bb835117a901a6021846505ca032c326800502ba2e345ce8b91172a12840348b9307fa06ac12f81a5171106ae0ae8043173a12845c980cb05ca2e540028b8d08ca19340d58b890f565c0a0d5cb9509422e4c1fe80691722119432681a58cca2e7c28c844b24a200145c6836903562e120aec04308ca0b94002875b0e9e1c6401e815d1856310c135810500f21e343f083f5034a2faa0aec043061a12840ae8c48861b00f406582e500860b5c232864d000a12bc1868c2904d6041403c87870fe648bcb818c0d0cca4b2c629430d861a00140ba8be6861b0ff401e84650c9a09ac08280790f0e1fcc22642d788ca19340028c69173630c462b84a1007a09ac0828c4f00f20ff43c387f3245e112c28c8c6b0cca305407fc20f2731010e17280070e320af418680430d5e31a2021c2bd000e001438d8365171a2e445ca82d700d211a45c9843509ce13e42698b9716fe144402180ff05361e141b4c1df17090d9615e80050eb61c6438d8757090611dc6258c2b086a13e41678bab05360ed2186cb8717f611dc60042e581960b9438c96f285cb2e74634845b025b1d643ad874f0eae0af409682e500b62f4c40142b38a1a308a0edc26b293a029a0b2c005020a03ec5d340cb800a5c446198b9d000e300c135810518920594014875b0e9e1c645f883f501961e343f081a5a4520a4c0f540cb80f205d4065402980522e4c0248b8682cb1c648ce816509421a9a0b2c0071806312462c815d973a00f40028c3304d60b5c3ac875b0e9e1c6c3ab8bf103be05742888c611a3e10142738bb3258a12ec401415d973a0014619810502ba0692003c1db000d057623b8c6882ab1c143ab94930d850326002826904ce2e32003c0070d0e05743828703019205940aa830d0d0248c41598bb6861b5ba4003415582ba001c0648165061a1a1c23287050e0605541b28b8082cb1a1c00287050e061d3c38c871b2d720d0c340929709460dea0aac15506d205945e243698d0e1c143818365a4620c5634096e882ab1c641bb815502ca0c540028719178e2efc3d987870fe650ac19cc64d2d710c5634a86870e0a1c0c384871924621a041b687f919f6148c96f40c9800e5bac1864007861a1d643ad874f0e361d5c003849b173a31a406488032646048c0b68bde81930c34003849b1a05001e186846502ba00143ac875b0e9e1d5c18a83391866314462c803f07fa0324401816517be0acc60b80070f124952159c0050eb61d5c10b83512d1e047659b8238800f0014619810518b21d6438287030eb61c6438d8681182e09940038c6f0566308c9608df5067a04740e7955506850ace29190528193001461981050e3648c4064814d182e4c8c14981ad24aa04743c48df50f26308c05182b317650ce638c815d0d5249f418680050eb61d3c1bd833924360fd219cc70722550c565cd871b17a6302c5c0430dadce0af41768b9d025a032a176c7191c610bae38d840509ce10f20aec15d03b630e2172c71b092a43220edc05d000a1d6c38d87570472517c11e843d09f20aa20aec22b000a1c6411c8c25171e00fc0ae8c410d5e1aa424d84650c9a30ec61f81db00024954141c7870fe650aa0edc7590eb61d3c3ab923102e60a0a0b1c26505aa4a0492a415d800a309414987190e3609c43d989430f121e4c34a8a4f08462c8452391a912f602f45d4412d891a120c62840cb989e12146344029807e00f45fc40198c4e0af2009c4230ae900160ae801900520014009870305ca058c0af833d025a193438287190e0e076ca408f710d5e119417582ed019605d45f140cb819605d45f240cb841e098406c80cb02063c945f542ed97de30546238c0102060b841c442eba6b232cc11c41db82ba04b438c96e282bb004c3818163025a1d64382874f0e321c6c25b86810b2e18b45af824b18d10066009870302c604b43ac87050e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bdc3318c4a814f193412487870f121fcc3c9819101062ecc5da8663175501a60028c2f171a2e9c614818d0491010e0148021000a0044021824b1865010e002801117ea0084604820f171a00f4003971d185e1c6401c80290c9a1abc23285350f0e48bc12397050cc61f5461540118e32008401c80290c9a001c002875b0eae010c0348b9917121bac3749703173a2e7c3e686af0022198c3fe8465059e02065ca96a1032235d2034c0290e32008401c80430c9a001c002875b0eae5c740348c130dd61ba460b8c190d5e00443318465059e303c29a87870fe64ae40c88c111a3e3032034c0290e32008401c8043007a19340039703245e1e1c92a84650d2e02ac3578c65061a09246618c50808719340108007170e2fcc5ff8af70dd61ba45fd8c030cc6301201cc03900862e1c1328bf2808709ac06e4039800a2e345fa826118110046014864d0e321abc23280110d0e0084003800500722e345fa8c092e3a036439180ae80731a1c32686e900722e1c5f98c0515ee198c5fd40398e320f3405740118042001c0028b99182630bc5ff971d04ca0044b8140298042001c00287190d525ae45ce8c3318ca305cb8e82d504ca1ba4637830908ca00a435f8c610072300c42e8535067a1e3466287e107aa0c2c1498322807308e494f829317664cf494a8e4e80531c64b5c86a9005208ac01c944f0ff100e638c88fa805300143ad87190eae300c1638316804300143ad87190eae008435496b926aa2e7461980290072300c163826b015e43944f54039800a1d6c3ab8217023900a61498239000a30cc60182951845008601c8021000e01a401080a70156010c01c8007010200a2055c0070e321194357971e810308e432680810cca319462c8c0304d6553a040c71903d60f5411c864d01021ba4602826b007a1f5462d408198ce31545ff82d904d600f41b287870f1a1fcc3f096a10572317468f8bae80531c640538043047200e4010864d000e02ac33286af005211940408c5481575c7c25682bc805300a432687050e061c6433d86af08ca1ba462d8c53180a064496a8364814f00e401080070cd619dc63286e918dd010e01c8021000e010c034cb9d0cca2e7c3748b98808700e401080070086315462c86650dd2316a021c0390042193400380050eb61d5c034866518ca5c7c15e84ad047e0b3c6018d1f007a0d940218c6080d30a4c01c864d000e1c1438187190cf61abc23280690102029c629803f03221fd43fe87930f1e020c1b28bb524663012053c6e900710206002971d0e32319c62682d9036e30f41bb834b06a231140f48bdc80d300143ad8757047e0b3c68f806917fe317401e925b06c901a63748c0518c600f41b28043a5aa4ae201cc005000e19340108b8d186619ac6158665186a30bc01c8ba721d61c143ab8c25008630a468f86c28087018c08380050e320644928837706960d4436d8c2717b207a40854039800a30cc617803917ea1d6c38c875701360baa01cc0050e3208fc919823918522e9c1498240804300140108b8d000e30bc24582bd0d0e19343728c350cee30ac256848b000a08fc5fa910f0a165c6a010c6870c9a001c01086e70dd6319c33b8c5508f20af4256823f04e20014b8e875b0e321d5c5ff803d167a317468f82cf0d2a02ba010c0070dd62e62003c12d000e010c34384af08b6032a003c12d08ca010c003849500422e6c034803918bd01a60028c3118021d6c38d8757080a347c2738069258a0b3c5d8950101fd00e60968021173600146188007180200f424a8c57008634c432680ca804304b424a80050042020401c80a702062f9a01cc007008604b424a871b0072236c040802102aa00f40558cfd0e36572a0aac4950e362fec055803b2b962ee2055c719067234c2053c0070086001438c8c2b17ea09bc01e8339167900e60408021000e010c096849508ca001426984f902ca00e46158bf504de076201cc16504e2029c5fd8ba300720602053c03d06ca1e1c3c487ff0f26029c5d58511080212f2040c021025a119400380050102134c27384f917fa30b40ed8bac810300840408d1f02ea2fb2040c71b11b600840038043025a1194002875b0e321d5c16780811a4e54040aa8bf5174e2efc02082330155055600395010eae00143ad82cf0e3205540578ba282ab010c13895010e3234ea07fc6870e061c6438d850d053602ac4e393ad177902060b28005035a01a45fe8c2d175a09b429a92950f9501a63ac875b0e36101496281d68043001c021812d092a01a404087590eb61c6c0108b97080a347c27392c503ae0552040c6870e0a1c0c17b80fe804302040218005171a001c5c3826d025a12540d580210d0e1d643a7815d02265bb486e855501ee06b41498613170a18b40f381f917210576040812d092a2e540038b87000a2e3423280430e322dfc0aa81ad0f961e5492883392d4105565c38005171a2dfc14d87570eb60b3c38d88db0e32349ca8080ab170102060968495172a10042888007170e00145c684d309f22dfc04080a6825b0bb402140ff8e3219ecb5c40cbadd2010a034c0430d0e1c14381831480871c0c38380430a3e0692021c0cb000e1c640218c691802126c16b86a8808704b40658043000e055414181b1094200a40ae846505ca1e1c3f9922f05ea119400280691856302461483fd04c2) (ReplayFast.packedGroup 6 0x1c5a096c6f9135a05044c5411d86764dd4525410d9f8a3d842e08fbe82171b3c44894cd051629a445e9328820f001439a95eb0e2d03763748d5481ab194c01640d38bd600a2034c00529b21e2a01cc0052b5100a601c802900d1022e40e82bc80870e9c6474029811627ecaaf8005011627ec183802907aa010c36a8ae701a61a9415e80d50be61dbc14f83130472442403b80dc81ab00a404586d515ce034c35282bd13f61a641838a2505b9034e04586d515ce1b4c4fd8699060e0f540698e5105822ad2068c69928ad022e0688207210e022a068c0d5011608cc14983d5020e08e4068831306e24142083c029008617cc045823305260f54397966f04720344189905b07c205d406ed19b040a33fa06ac08b0466010c9808b1524ea287c1d0832914a2505c13a90b90725022e06a80dd0086005c045839102822b5c19d8643084608ac5928b6a8117037402180172ac6022a081c2f3100903fe34c829681ef16dc15e40dd800a00a439680d507aa056454988a30086558c54585f7247a1584a85805b028a555cafb8a7114ea0ca41c340d581aa037454a9109289d037606a802924020af434f89e681b30ebc50340d580525a4c0214029aa0200a2065c3a1065241141c99195051a065407b40c98da61b540c740ab8d2e2bb2046c5390579020e21082bc8087540401c80c91586023453d8083057a010c055920116a608cca2740c9819207fc046803901a20f82064c08d0156260c04182bd008648044e78039065626da046c0ab011a00e40218083057a48044e786d5136e557c4ba408d8072010c04182bd240202345618ae703fe4cfcafb83ab07622ad4552839f0e5e2d243128808811b001402180c9027a1dbc396966f0d0e0234a5292791e2a035440a8a1c8193010c2f7813d01060af490080c9019607fc4e540cb8072229a064c00500861dbc34740af83fe0f6c2cc885481572ba401c8b5513a204f40ff95f7167e4e3c58b87e710aa421c1d589d7152d020e0218039010602ac01680832a0202bc01c8b5503fe421c54b40ab815e1f240418465007202ac5aa880f03fe05e2057c08313a202ae38f85bb0e75020e01c80ab136e020c34b8ab712e902062f780808157010c05585ef0ede02bc0408100815f010c92180ab8156020c52485b115d502ae0a68083027a010c3b78465007201dc05385b105560752053ccab272e484404292e9109a006c06f96c6810727ec01c8ac305562652040c1972649010e01c804300d3020c5614043810226540218ab5284601a2040c069008602044d789ab12e9020610195f7030e2872034c04305ba287c4d58a508087010c0348a51299e0b72034c06900864e3c0404083830e28aa040c03913622b0a021c069008600e45808b1524de283203cc39f1b320e5c18e817b06220cd2034c04313462654a6789748087010c4ba81871329010e00280390652010c034890f14f653341d583c5078e481c90c879f003600c4721933f16a501a6021806915265334002806900862a4c4a6803906520eac1e283c7240e48643cf801b0062390c99f8b7880d301e40218069030e279a034c32900d101e6021803906520b745338ac300d30a2c36794ac808700e402182dd019e2b0a021c039030e0a9c515403b800a205201cd501002a00a652a8ae88043108c911857c800f1904017828f065e0a8c31d94a0800b001c3ab875b000a08e4027823d04324f82002c02117a6540400380050eb61c643ab8c01015e4b8c1674021800e1d643ad871b00d61d5c002875b00420b3ca808719067d00869718006802311ec15e40078042001c002871900521934021803900222e3460d8c092e3a1f0c91787870076119434b86af186500ee002871b0a6a01e45fa8037007649f40a78bbe80231c6401c8043005219340108007000a1d6c3ab8011047249f41498b37003a0834034971d0106304c16a970124c648bc3ee878706160f5404084650d2e1abc6324083800a5c743ab875b04722cdc106801d052649f432687590e9e1c6c3758083014e0f5405580790076053c5dd880302962bdc3318bc681571e1c3c6922f0fc25c0418582d3180d029e04187190eae00143ad8239166e083400e927d0c9a02043c3922f2e020dec00040838e3211943578cb681031c6c03c803b029e3452034c0430eae00143ad801104722cdc10682cb0e3200e4014864d0042001c5cc8b890dd61ba4b808b9d173e1f3435786630ffa11940404039808600a40108007000a1d6c38c8757007208e4165806901062e645c48b8f171603245ce86af08ca193438c8377067a472c3e687fd0dd22e7c331808081071c6c1328c0b177605bc5f24069800a008401c8b8d1862001438d817318162efa021c0050086086411e805900d22e345df8173186101a60348043043208f402c805d04720a4c94f80290042001c38c80a704e209946098ba5181a2eec60b80832376303c0b986e90cc631aa053c00700864a7c0348219047a017411c82930052008438c8b9917122dfc5c980c9015501a6021929f000e086411e805d00b200dc11c829300520084002871900d204340538b9916fe2e4c37580ab8dd2020c5ce8b9f2376198c5ca40a78eae1d64282864d0e36029c6098baf189a2f2c16a8a3308ca01e40b18a870f1a06d43f088d90615029e32686eb0dd2029c6288c0d18a6)) (q (ReplayFast.packedGroup 6 0x4f3c27140ab81aa02ac0f684cb0bca14c44a186ec81571b3c23d81db01560af20edc47b01aa12ac1b7845f0d9e076c36986d50192138c13a86390f520c9c25a84cf08ba0794261881f09ba0b743748039251a10720f2d3d70d61076e06a84ab06de117c0f2837a8303151c1b540d5825e076c16e80d50c721b3c0ed82dd005211542ae82bb08be0b8415b831f1d6e12d43648275070a10740c0830f08f50b8622f81db05ba00e41bd41db805217f49e784e305c21b4c3b396c10dea1bdc393817b03b6117401187390986250c32242e18d9e1ea472884b508be23b47c184550046117214fc9432a2907b636986d50642138a0f2c03905ba134c46382bd048a115426185ad09c217ec8c184b5103d063e20b81e5098504be14984a109c65ae439286350daa484ca278659267e4f3c377829f05c207b40c7812e81f311eca1488c7057a16e407c43eb8e4a138a1bdc41d0582106a187c02908aa157401c82b706860c7c34e422585ba089416bc5fb07d5089616e9011057a14f42db861c809b117c366804d005217f4a1882b70b5a34f2026c293009a138c9dd93ce809b132c2f58639009a4cc400e802f044a0b5a163c53b08f50aee1cf86cf0516032415d84b50b9605ec903839706520eaca90845c857719bc413863906f5076e15b85fd03b6475c22f41db83b610742fe828b0d9e01b4064845d0e4e1d9a0edc2b7040617f4a0f847b0da20a2c06489f5031f0eac1d7948308be533422e40f981f22014367839f25de403c145818f16720c3c163418f85f60a2c36787130c723f84b5c8e45099a209436340f985161b3c464836f01f2536c0c787130a4e180a0c7c39f0d9e23241b780f92d9e1dd4a6d828b203219bc59c84cf1f0a254429a91c281f311d436788c9051603e41cf90190cde1b4c26788c726260af40c791731f5a02b48e181130c5625440ed86610ce612b20c7c2bb031d11d638986391fc20dee5e184e2831f1b3c464828b073e19bc59c8285061e1dd40c785d3240e0e5c194959b063103e607c848108ca14b42f4848f08f6050c2f39375091a01b4a6683ab0a1103e6232852d0bd2123c23d81430bce03e4036853281f311ec23a846508f203e41bd452d8a5a11ea29ac5690e62052a296c4650a5a4e3c2464533891a541c212452d80da11e4232852d091e158cabd955b090208ac7f4452d86522c84442822b23f21202295c7310ac21b3431c80d5052d149e0d091d08a3b1a5c15e40d981b210b228cd3971b611456a5d8aa68a2720a448b94b1280d143e16e8a1f105249d2286c66b23010f26a598fe8814b0e7c0038099017613c401a83c9024a02920dec3ab06520e641ec817b086212e40de450b87220754a5884008a1303e41ed84788027114421280130819141ea8096f6870f54041c3411daa020472064d50101911416a808a9c849b54041264299aa020a62020d50100811406a808806811f540404740f9aa0203e218fd501063d13d6a808a4a89df54043d644edaa021742274d5011ee9138ea8087f889b3540497644d7aa023c9a26ad5011cc11346a8094ee8987540494144bfaa022dd225ed501111112eea8087c68973540472d44b7aa023ce2257d5012be912aea8088d6894354044684499aa022ca224ad50116b1123ea808b68891b54045874481aa022a2223dd50115b511e6a808b4a88eb54045b6446baa0225ea232d5011389118ea8089d488c354044c3445faa022aea22ed50115551156a808ae288a754045834451aa022962227d50111051136a808a908897540454c4445aa022a02221d501116110fea808b34886f540453b4433aa022cea218d501137510b6a8089b2884f54045114425aa02291a210d50114d9107ea8089ec883754045004419aa0228c2209d5011425103ea8089a8881b54045274401aa022732009c5ad00250ffe1c7949087fb4d1401443f38ac600a21f7c32902950fb62f882e487d717f41e643e78c720ac407080f1051a4b5a10fc5f1043d0c3e1cf830f196632140cf839687cb052c59c866f2c020e7c337828b03b50f8e27a82bc879f008c0f543cd951e00a2163c6cf058e204c166416382c60cd21e4c5f52c8a162a1e3c6d10a0250b427f43c18b7200a2144c28914a50ed61d285f905c90e6e2ee8028871314b49394387967649e4571437baa0651da1b9c5fd2ace53f21b7c19d0bda0a2c4b18d2f16e226e46424369873e537c75a41818da217c40c0436599aa17046b243618f2e12ac15e429f8dd251c203fd27524f208ac03f4005800a0a7a1aac0050a990d4e0028a1680f7001403d4117800a045a19fc00509d1003e002800e86730014a424335800a390a191c005226d0c56002926686230014466430d800a3a8a185c005070d0c2600292c885eb001421b42ed800a199a175c0051e910b96002921c85b300147c942d7800a39aa169c00510410b2e00291ae857300148f54297800a35da141c0051a6d092e0028f44849300141b04247800a59aa120c005232108fe00283e4843f00146cf4205800a0f220f3c00506a5076e0028dc483b30014b5941b7800a5a320dac0050b7906c6002966683570014aed41a5800a570a0cbc0051d950646002918e831f001489c418d800a232a0c0c0051cb905e6002920282cb00149a64163800a408a0aec00506a9056600291c082ab00143b1414b800a) (q (ReplayFast.packedGroup 6 0x2661a0938880e30264049806d05721b3420f8699090210841bb812104720c5c59380711be20bec26d86f28133024c2258099018617f405e80ab089a035424085f9004e05ec2ca40d581260264055844d0846456c05e80ab012616ac22580990bfa01b451c8727279e2a0c27186392a4e1b4c3b340c3812602ac04c86cd090211342118e3322b50266049809901561134366848108460c7c25d819d061a0f1c25a84dc8157024c22180ab0126107c05e85f700da112c22180c30d9a40440138195033217f42b08377168a45c403b80ef01aa3544297845c8187024c20f84bb0d32030c04980bd00da28e492981e51056138a061c6af0a9e0c5c11c907681570e840ce83f31ce217dc1d0819d01560a8c7eb81d0817b024c2228093056502de21186488133067404c4027a96e024c05e83a10546232405b80e30186074c0e88d95127e0ee412e80e5072a0b2c1dc924b004e1c2c1218b030b49009e9258d930772138c0798027029600c40a2895501d2036c327902505864e5a074c459294d009e07780350616101c01340e591921c543898951004e03e42158da68187038c04983a1098a24fa05bc0930742026446481d31b2a02dc26f80c30166043c1a0840b080a0d8206dcf3d00020fec32a93bd1e65030e1d082a305be030c0bf833102cd02de1d08093119236540e881d30132036c22e80df077e423c06183d3042a0cc405b40db874223240e88d950546036c6c980bd27120e2c1d08d9503a20a8c46480e502460bac82b870b0b41039618580ef0e62415a06dc3a11192074c0e88d9501b6044406f82a3072a0fc4389833128060a2482b40db81262324061817f0e260cc44a880b7a0ae0a7c0a74099863e02dc04c80db01ca039c07492a706660ae41ab40b787420c7c0aa80bd016e0e1419983c70a5e3c6a05ec3a1051a0e641cb87132e4502de18f80ab07420a8c0e981d11b2a32944a8803507320ff41908123118207e41e3810f0d820694334867481570c9c1bd83c6813b07ac049c3a1015600e42f992a7016e06540cc82b107fe027405e83c501262c8c18c91fb11163874a1240bd8d9e4a9c8e4827f01790ac67f080ab00fa0c7405b80392952027636792a7013a201205bc3a1016e0a2c1cb40b781560ac40558039005a02dc0558039254e17cc1d08d9503a61f940499489139102de05b80f101e607d439c8349068239e21a4c3a1015617cc6ca8039254e00cc01882890dc6222a05bc0ab074217cc0e980ab0be600e495380b706920ff4014832702a50d2605582b1807220c2055c0ab063e06741d0828b1cf20d4c1cb8099070a0d243ba40ab81560e84367828b240e23241cb80c90e260ca41d5835900fa27d415840ab86e611440558373099a005c34c84bf0c950dce0bd83731f421b4cb60437382f60eac1b940bd890e222a055c28b0d9e02f42fc824711ce1dd411f80aa8667067418f8414856312541738aa6848703cc07180e90a49072eb5c81cb0486138c431807c8487113c14984e307aa0cca0e5c4e3062e513a050c0a10396090a050c0a1008a52dc0ce846b08c23f9c15b4243808a1dcc1bb8239062e3a3c9138243048e067403881af022a0ac2121c14d066a3d0a050c30f073a01143b9806d05ca02820e5c773039502860d6837704720c5c74780c71be2028402041bfa3fa090c0df40a1a6ea28e4050848c857f0adc02081be848710dc050843e811f023c2354045a296011400a8342808b01148cc4121874a17cc3b983770241011609b804483c71154226822d081901161d28773008a0fd4b1691e90be60e940e881f30ee6078c15c92590036044c3d28015198e4b32022d62d23d2044c3b985f303c64e0402282430f4904861fc815502220afc09044cf9b2228f466f439b86220e6a266c23100fa0c5a139c42109aa09ca265c6872d7259bc39786890d3228421b5c36b241a354c9bd912086d74474890836b1e7611bc2cb9112898f01f421082b703ff07fc8434493861a0e6a15ec493057911be23782bc88db11b415e447388e60af223bc477057911fe23f82bc8917122c15e448389060af203bc077057911f623e82bc890b121415e44ad8b620af2250c53d057911a623482bc8913122415e44798b520af223ac6a3057911762df8610834f16fc0d3442f8b7e482a0d4c5bf035100a62ef8028882b178401443c78bc600a21d1c4cb00510e162668028833f067c014437b899e00a21b7c60d00510cd6303802883430684014419d833a00a2193c56f00510c862b88028863f17b401443118bd200a2187c5e700510c362b48028819b026c06642f381fa3ac2028c05b00a105fe1ce817e83db0ca40f641e587420792170c0152659040e4488102850b1b3c142409381260bca05fc059017d0aee3a485ce83071b340c142b18072453214fc56523dd0a2673b831083db42ec5b141e5a016511a0c7c39f283904be2fa860481f318fc20a40d5856251a2055cd6f1c9501f606a86cf015604bc31c80f9057a1a5c576847b0bd607b403e84cb098e1bb422f85312dc2156483c83c708ba015c35840f9825e1b3c06a81e508f603e422f82890da61ea425a841b058210741d1830d05ba063c40f428983ca035409780f908be11ec367837b07460c3414f82dc83cb02ac06a84ab03da01f414484c7085e117c5ad96e123a611742fd833503b7) (ReplayFast.packedGroup 6 0x131c20e400980160184718800b00460ddc005802d004e018400b800900d2500426b87bb01ee12445014069801201a402e800b005a0184011854f097a10e488e82810d4d01a6005802700c200b400b80090ac233d4923908900d100b601380170012475492140098012009c00b8075005a1dcc54280aa805b002c013801700fa025c030802309420a649ba8aa6804f002c03080230d5e009a004c00b018e002403a802d0eea3be2063c02300160de404b8061018e03e40768823266a0dac0a486a70efe049c16940f98016025c030802301f1031e005809700c2008c06380f9a48603b625080ec818f008c0058379018e004c0aa80970a6201842b0813700b61284087836b0d660f2c35390ff0e620a04244904317ae351497080d72205031e005809700c2208c85881370942043a04bc09701f2002c0118379018e1acc1e58101005a07aa080c32d1fe5031e011809700160de407c811d0bea0184080800b00c2490c411933506d60abc063410186f21dd4196824102023ee204bc11d012e048436884f71046041c7a54121823a15840908cf4820f04dc0058023020d048604b811d09ce002c09081cb043e14aa090c097023a13e420b800b01f20184011812f0b8636c4090412f80c2025c07c8af1241a047427c8417001617d401185210a46048403a82cf06ee1abc11f812f224a1d9489341218202192a07cc11d0bea025c00580610046005c098813902420ce427c920d15e20e9400981d7244e19d465a82cb01f232f2090c00b0272005c2b0917100c2008c4118f4b08ae2bc49138120827313dc27e84eb10463d2c0a2806115e21d440058013004615849b1842f073619e48d59215094504c6005801703d504be7f98d45031205bc9138ebc823b025c030854f001604740048f73083a4624210411d812e018400580230a9e40cc14081ca820f0474112410184e608cc16e82b701ee525a07cc4f509d20edc28240ed85ba145422540c789221a9a055c0611ac5025e04b800b00c21aba04bc00b00460c9204acfb122fe17048b740698a9e12f479b911b02d63fea030c2450016008c05585db255a18e41aa4051922e20a47a087a280170144396802300d22cb4030800b0271018601193250ea60402005c0230e5a2cb403480150ac217d40308381012a0dc40809211239a1d440ec86ab26d21974176866b0016254400b83cb0626460450290ff20be03dc414409580461dbc08040819af217046c240698e5a005401182e1165a1d4c992849701d9014600a802306e226d2020c19b24f20bc2011c0230ac201443ae87530ec217bc2fb83110bea010400a87d710361a1c03489170a260eac414808119420f82034c7350c8e18cc034814a8103501c18282b52846234c52f817b0d3501a639a87130652041c9bb82968083008c39a8561038e01442fa80230bee0c442f7856100d205ec0408095065a06ec0dc813d0081025639a809500da31cc0d484fb034e49cc09881ab06da03c4338800e812b0eec1e181a680d301442fa80230bee01a442280c7248d02062fb8023010101a602880230bee01a4040c2b701021182034c023062e01a2040c233010101a602885f5004617dc18885ef0ec201a421080818676192409b80f880d301a40408329072a52dc1cc83ab04ea0a94284408188be287c100813d037d01a60c28dbf24ea0102028c0810ac2008c91e8069002a4c9402d8239012a01440a28097028a016c39a80230ac223c40778ba1082210a414b87512ab1025e07794d2812b0c4c09b814711760b744d28860810301a499287350ede59bca25808127663f6a040c02300d21dbc11c923d010205149928735234e016c00a81370ac240441238db5062604bc04a809701ce46f40a3888f1176204445b414795e63d34b32412f88562e0c0c6406980d20f3a087c44b1e9a0b72034c10f00d2542a090c317047238c43578d1080d348f40878145004604840aa81470ac201a4497840311e101a60118121021e055491e81450ac217ec034812f032e076a034c10f247a05140a38023024205540c1817f0e6a1584034836f02ce065401984090852100c141824b1fb6154425e831720c9065620b856117ae065c1644183874a1cd4011856101be07cc0fb893f0b464044215812f032e57e20bfc121021e48f40a28167085e5ac422e81210046038c297818326a1059e1d287350046208c8d3899723d20cd486e842f03a5055645584b724ea12aa090c013021f48f4028932481f3105c92340e983d6072c31c8421062e106c4a1804a81cb10b40a184328187004c0618419083a1264066c4cd24e9030e18f80cd0026030c26c83af030e117a06dc2c705b9030e3b583eb0ed61bdc06140cd8be60c7c2fe875d0026287c24a83af0ec20b7415083d9140e49d414a844a81871d742e283450ed902f623a809d811a1bca01ac02f0066190401a4013813a024c036801301575ae4354802786ee0932009c0ab012601b400985f90d9a009c0e78195119201c41f383b9293602cc11c831706ee02f46f8823f071e0332009c06d06ee024c061806d0502004c2fb924f0ac20e04a244013812602ac038806d04720c5c83380d50b66541c00940d585ba16b422a40c3ad721aa412640bd87e24f9c11c8317035d02ae04e806d06ee1e9201ac035051e42343648529068101c6049807103d5)))) (q (q (ReplayFast.packedGroup 6 0x80c04788d900f1023e00a81d504064f8c06783db07c20eacb6b94cd1e0501e600a81d504062a8c15392f707b629bc1f08af507560bec1458078810300541d581d51e065334505407da896001a038ce7519423a3a037cdc910ca11b463a406d885e15b4a314069993e11cc75f40618942187202fc0fb07b9017603b8475195d005600a8006809b013402e805f00c212140408cda80c3453c2e08f9e80bf122c23e836480bb0174245847d1ad501766c2848522ad0136267884108fe0252022c045009a35642419134809b11a42368d5e808b44bc6ab8477225100e66f08df312c9009e00386a510ad00860038027060e005400f80212a62011401c956514f100e62fa8038808b001c00a9539245a075201cd0110aa601dc6794027800e005400f802112ca00240038015245a497a011c14d1d0100860038015060a0c0ca97896d2aca187c3118a270bf6128480895472c9a0f3200fc97f060623fa00bc08d28ad004e92887808017353c885846d2221001e00480170016004c2108455000e0b740268007002e004c210841b2876138c181847b01b602f437886d30045001e00b801308aa001c0228773003e0ed418b802108f5007e00380450026005c210800b083650ec271845f056e007c074847a803f0c0c05e88510781002e005801780fa004e01380170026039401c805c802f001c03680390026005c1c88463128a2a9a00bc013000e002c036828b0d9e017c27680c90e4e1d9c3b482d70756005c00f853b26ba2c8a02fc00700da017a01cc039000e011402fc33b26ea13342094039800e009c0368068804f004c1a19278802700e401380930026033401c8141081900e600380270072024c02ed279143e0e1c025c5ad28f1009e0058187081a09dc2134013828210ca003c007004e01bc00984b924f20182013c06f0026001c25c927900e1001e009806f004e07ac003805e804f08ac0f5806f0026001c367802700ea0362013c06f000e009c025814310b6593c37f857d087d012e037802702861b3c42d94a500ba1bfc20b8083297a151c025405d8286001c009805d011301d452d40278112009c00381e2811301bc0098401027a0cea013c027086501be037841c80ff11e4018c083006101c6003849880df004c263402783aa004c20092f708a9004e013801300e2030c037807f086e113421084ef07b20f6c93a91b705fe1d7cb0e86fd1eaa0bcc49586eb09c901fe037801300e201f403f81dd086501fe061807d074e009c1d791b680df009c009807100de10fc1d7927b0849009e009807103aa126413b841c80270a4c0058013083a009c24c4013802601fc037830507b20ebc257843f0a0a02da03fc0132532117a037c1eb00de01fc03e406f8026117c034c187084d0186005849880bf49d4072833a80bb141c08d40318a3a15e2013d3870831006e59b82170635001e04980270652481c00388050062049402c801a8063001c591828b073e009ca6f880504565334194920729461b3c0498031069e4afc9c483bd07de18e4b5c8ec100f900c60038b2305160e7c01394df194601f47248007100a08ac59180270652481c1cf828b29465334367809302560d7cb54801b00ba2d3c02583e50c725ae47604007804e0a2c1cf94cd0d9e024c04d8007017602b41e4917305f606f2003c093004e001c194920705160e7ca6f86cf1192006c099812b02c61b7c9a0401b8652481c145839f29be528c36788c901de0e0c9a083bd02c5001e0138329240e0a2c1cf94df0d9e23240498007003600c40d0805f0182038c04c405f8d9e232401380070652481c09994cd069a0a2c05a9045021613141c486c6800f0a2c049839f00be001c8a8900c80bf0ca414594cd069e1b3c1f280ef00aa0da2013c28b0d9e2324049805f00c20eac9d2959b00d201bc39284e3031e18e4b6f86e105761c54198832f11e61a8436493d11dbe0a2420580bb068200a4013830f0a1501be03480612b36024c14586cf11920e7c037900f22e608ac02a915112a2063ca2784e280df01a403093a507560a2c7228713113e01ba034c0612b36443459140618126017c145839f104e3e846cc83970d76007c4028b23050a18f46518374803f0a2c6cc832f06623e844138529073e0e5c36788c900c201a40cf801f0176055a00fc0c1003e0d02034c28b1b320cc47d088270a520e7c1cb86cf05765aa48d283a322e501861458d9906620e7c1cb808f104d017e14586cf11920e7c030871306621b2403483970112017c047c0df015a5aa41bd895081131c4c1978715073e201459182850632037c05f823c80d30a2c030871300de2ce436786c92b364b7c15d805f25522c8a02fc6cf00be0f22030c28b0d9e0e7c1e88fe1190e03848e482f922e62c8c363805f89920292013c09300fa009c0a193750112114a005c0130015012e06983a309fd00b620b94a4801707ac036800a804f103c1738430801700b40138f4d001500b620f81870015009e005800909a21404a83808e802f123c0a184648017005c15b800b00bd008e31c842100124edc34383170836192c02584c28017002400580a1008a1dcc1ce84552c560fb4261401780160e7400b8773008a0fb415f401780120adc16e8017061a008c2fd834301aa53e4a4b817b01b6034c0144023801255a422a401785ba0024aa584548017) (q (ReplayFast.packedGroup 6 0x1c00a9594821348040034107902e001a082c0152a8d0406a37800681ff4d7c00340fb8f9e001a07cc747000d03de3a2800681df1dbc00340ed8e86001a074c72f000d039e396800681cb1cac00340db802a075206ac015157d034e00a898c819700544b640bf802a0f2a05cc015158d02be00a89f281571a940034095802a2a7a044c015062501ce00a8a2c80cf005451740638e96001a02fc01514c1016e00a8a7e807f005450a403d800e48c46858d3f04da361c35280d524624d54162924d0392053201bcd871a42099c69f402d801a01cc01e803f005a00dc00a809927e2017c0ec4037816e40fc1349076805b003401e803f005a02ac00380150e5e59bc03984b309621d1c02d840326d64aa495f83130ea61d5401b8b8300124504091812506da074c7229292805b00b47f5817521e1014e00380530e5e5224aa98b8323b900fe016809900c602ac1a8803e80c7005404c8371007a01cc0068099068e018c0338581040a12c2033c073007a12ca031c1e700bf16042594055802a4dac02d858102c500fe878816d1e5900f634386f3005b00b401f803d067a02aa01fc009001a302c01f404f9036001a01ec265020a00f405c92ae807f41d40ba8fc0805b0024016403b82f2064a01bc01511fe476c814816d1e0d00b60168417004e2b5c021402d80e612cc003802d006e00ec00686a5007e42b40ba8fd4807f02640828063044e57ec9aa825704b2039c07080f505a20d440138043029a00fc7ac913f20ea43348be81e904220a54935403f82da3d6c36a82770196288201dc007013209c41359077207e1a9483a825906a205b478b4037aa7a0032016cc0b0019004e00387430e8a4a240ec821b017e2d1a006c00701a6002401686a501b60a4c01d822b015e3ae4009803f1952041411e803700aa003403a804f04ca3aac9aa8fac809f0f7401380430f121e4c59080a2807f004cb4a803a8027001c0278edd015e3ae401d80db01a600b404c8ee70e8a1d0c0ac821704323aac7598067007e32a424f84a5012a3b647698e7f1dd2598c08481e10a2e004a01fc03b04323acc10b8eab006600740278edd015e3ae406d829301a60024132803f1da610f426984f1001a11c48d4929500bd00fe1328105007e03941ee404f809e0224654404f8076013c11e80d3005a127c76c851101d249040578eb9007609ec75582d501b60a4c106821904fa3aca074c0d3005a127c76c84a51da6531c77340958baa1b3c04a807509e632fa072c78724ca0b6a057c03b0112477c6544089815e3b9a01dce990076002411880268077001c00a80d3005a0024021802701b61a9404c87450d0e00ec9098a2e807702a49098a450076253c3688a57011225e201dca45129e00eca2c40db802a001c069802d0d4a3b9c343800906263ae411c8e9901aa245c92f830501524ec44ec8a8313c653dc11b933881ab00541838916805b3bac34c800901a63bac34480270086035405a8a57005a12a206cc45b14ad035677380090b5a010a069c0091dce12b402140d18806002421d40c986ce001a021c00700860e4404c80c30e5e031e00a80070ede075406880790be6031c343966e818f00540ea80d1002a01e4379835324bd030e00a83708087005402181d5004e061c1738a0a80f301e44b94043802a075402183ab23e102b600a808124bd010e013804300f2061c4b94043802a075410391f100863c0c19483a1072a49a40ce4043802a4f8c0ea4027815a033c0038015015a16b40138ee7027e010c06189f30d3245ec352904b158d030e2d680c8808716b4064801513e6263403b8d8325c625742e680431c7a41d4878829b14c1009e00a809906e202b406380270186530c0ea40c3813202b40638027029a04dc9bc831f01860c34a958028804f005495183ab01ee16b41b8834b267e009c57040c7815a031c2d680cf802a075410380cda7c627e2063c015026e02b4063937903aa03261039028818f02ac061814d063e02b489f80151f5e54f40a69029040e031c1d383a1039229848f68aad1c7a41d41bf829b219a4cec14840c7a0520534aaa806b0246504c6c140c3802a053418f8099015a070c29f806b2c42360c83a902902d2081c7ac89f306a240b2060c0151b8227ca05fc309232608e205bc0b7215e09bc1368d2124ee2dda05bc26304c2097c6c3927721e502be0ba81731cfd02b600a800705ba02b405b80bf13f212b405789672d260c4c4ec830521e102fe05b80ad017711d4a2b40b7800e02ac19e876f102e132c109800701560cf43b788170996515c05640b5ad02001a057c1ad027e053477340ad802a02ac19e81d5015a05344c6813f015e12b477340af800e00543b78817158e132c90940ad8be602b400a81d5002a27cc23a8077095a020c15e40ad800e00543b788170c5208dc56340ab802a0dc404c40a580f2264a04fc015205e027a050c00925cd026e25680f70721026604c8d4d1ff605d488d40999ff6446c0b581711e6e3b0c09180092d15025e4a882871b31024e1c882ad095a15fa047c07701fd005e23a801680f301e41c88093002a001cb40868703aa025c0f8818725ee146c04789e4812f00540ea82ab13f1024e00a81d501262a8c1d8927b13f1025603a8322812701e41c880072d021a1c00a81d505ce3c54505408f815e286a03cc01503aa) (ReplayFast.packedGroup 6 0x5a4343807d001208e48c086f3032601fc0ca400d8072026407f87550ea61d4403e80090016147c2ab8113001a36c411e91fb00b200acaff81870c41002e017800a806f014c07f8751272e00d4008895d1b61004611c800900fa03fc3a881690ea6212404c93970fda0bc434386ab0c9a00dc48182310022418201ad64700fa002402992e72302007407f875100aa026427c8db1006a435c0c982d700c100d6004807d013500760b48531006a01bc244801f003a035c06e406fa222035c5a8405380fa01bc0ab809901fe014c01c8009082e1284049405382d6014a037c06f05f605a43438fb6814317ec2fe8615061a026424d810080df01a403e800900de025e52b89ff2ac62932037c001001201a403e818705ba02e457082c1157216b4095808905263e841458185218a0cf411a406d88de11a423b809921a2483469a4069815603ea031c0fb0072007c050850c80ab0a742a7809880a704541fb939702fd014636386cb0ea21c2c031404fabfe4bac481404da6aa36b411382f701d2088c223875100c5011607390bf23561692020c61b1ffd00e601c80110912351a01cd10b08fe353a01ac46f08e6353a019d0dd013100be0178d4909064412017c46908ee351a016c011091211bc6a392bb1a91007604c84891a690036006801d0d5500ae03c84ad1d8900a604c806909420ab200fc48908de3522006c01d006600341f1401d805a1b34017802d0ebe00cc015801d003e25441478392803f00cc00e8439005e0394016875100c61d7401483610a9e18b400f80c30e2a09442c896e4803f00cc00e843900520d840898119005e0114016875d01ca065c0bc816502b2161400f8167058a00d44ee804107ae04ca014c029005e0394016875100c6013c33587150b265b94061402f81ca00b43a88063021e0d3400e802f0012053c0fe402d805a014401c8113023209440294039805200244338051022604640168251003a00cc0158b83005e39dc07280df15365b940a580f70b2201340a7830d29d6011401c806d00aa0734037854f029218b415491f5280e010406583af12d500e6019802b003a025c11c803880ab01442a5802b005e007473b80e5006600b45c1814b04a22a6cb72804d0b220c34004814f005203dc43381130232037c03681cd00de0524172833f055247d4a03810d008204ba029c11d04522c8c11c4051805a0074017800910ce0d840a781fd009b164c0cb40419a0e244c23b84691a0900e63328228806b34e486f847721c500b6017802901be058401680c301fd00b607b8674805300ac017801d1cee039407180df01c200cc07d80f90ea21d4c3aa80ef006a065c0bc814b02ca0564340867d12a241340688009005200e42cf81fd08ba04dc1d1854f008200b201cc0ef01be500c24e8113022202cc01688b5053900a6004810f01be0384017801d034605440fe8597005206940288089116a059c0298039018a00b201ac0e501f21d5407d8035009a01541c685930e1a0a8c1f44055818603ea026c0df118500d6072802b005e007473b804d01f203bc3aa8009061a00d42a78113029e45a201ac0df005e10bc07280f90eaa1d44015801d006a02cc8ff858122d1013638a80f90eaa1d4c0e881d3022602cc17a83610b1e3864026830c80a7128416e9301141d013e0cb80c2806f28cc14e8e2f21c2429409d9070801b00244334003800600dc006403d8466278a01bcda7008600dc2569154806f020c021402d817e00b48aa912d026211e40a2402d817e007c89f84831ab9007e04181308007026401680030012007c01b80ef01ee360c6c384b1008616b434480d8806f002400680370192053201bc0090006010c016801f009e041c6c186870b5a484c52b401f8012003404c81752d16048c01e80138ea61d5403540038012000c006809900260534b4592e302ea0e8409190350ea600f2009c003003e003401680531a420df404c80371a7e097c68580592512517c93e93590472004c9ab8153041a08646b381ad038234cc70a8c8a80a7000c00680990112302c06181030299000e00f800d005a01546058d0b016e02ac0014049840e16b406d40038132302c6859489029a02dc07b8d2104be34fc04481b5258a359c024829302d6058c0cc820f035a030c19e91a5028636246ae805305c6322c67880fd03be028c3ca879124c6329c0014055803e003404c80c30fc603a4b458123024e04741b6403d809e127cb39401f801a007c3f180e100125a2ca9e8129024e095c10281232195007e006802d001200f400f80ab01ca0ba491880552d1e042c3a88755011205c41664055803e02641a380ab00aa12ca00fc2e92a7a095a00ac015003d069e00a8a5c80a3005402841a5802a3ad20d0c0152a61067e00a8368833700548b54007843a001a0ccc01526d5065600a925e832700544f4411f802a047a0c7c467000d063600a8b4e831300541054185802a47220c1c877000d05fe00a8cf682eb00549f84173802a140a0b8c01525e505b600a8aee82d7005495f4169a39a001a0b3c0151409058e00a92a882af00545a6415586c6001a0a4c0150751051e00a9244828b005449b4143802a4a4a09ec015160904e600a8ca28267005448b4131802a2bfa097c01511fd04ae00a9688824b466c0034121acde001a08ec0152bdd043e00a959a8217))) (q (ReplayFast.packedGroup 6 0x4e008851d2a8600244fc80110106015401680511c52004a028c009006a369c6de40478052039c0908033008e002416e82070b5a0332023c02901ce048416e8033040e40c4afb869913e100ce004802901ce048416e801101b602bc2d6804f00a203e4776800d181641ec019804680a7002407380f9001a3632028c699015d013e00482dd01b616b40a6811f1d01012e00481210135008e2d692cf0096008a00cc009009e00a400c80db14ca0c14028952505b901460048a6501b60cac0294019801200a402780570d121a6402982dd00a20062029c121021203a405c80531551015e05a802905ba16b42bd86fb0dee191c2ff81330b5a15ec2af82072a4a54fc10483db02ee0bfc30083b10121015600491311b4e3b3a029d4d7060a3c8c535404f816a0024044802905ba026c2508003275e013c028c207001e0f82027c05f015e0c0c0274029816a00a2025c19d240d00a6004802901b6012c014818700e5013e03b8d40809b002451f808d018d011610385ad122a4b3c2fd830d201237f2014c0b501ce011407c804d00120e44ab08337285e00a2026d4f7067501160048037040e54948f893e32ac602b2020c19d063e074a01dc6cf0516067a01ccda72c8e32ba01bc33d0021001e2d682ac8003001c000403592be0002019c351000100c607b8000805f03b4000402d869a0002015c0db00420f82014c0ef023500960bd9367033900869fe80da803f12b4018401d825a04fc1d781a680370f6400a4019815e036c0999560802b14ec06a401181860002007c305060e2762005c14d0526002c0078089060a07fc11c94071d19003e06d800b052605340078011003208b411c80891cda005474640198022053400580db025e233c0394011829a002c06d800f052600440658019095a4fa200cc10900ce04cca274011829a002c06d8fe7001f02bc069800f01de004403b84ad014d004eb238ed680230424a1d80b8801f0b7408f88ce8017002c007851b287631fa007c51b06060a4c0448c21045e1a640b6905b015612b404780a4801b4b8c009849c8017069c09f80da800303fc3a8875500020034007968f0016006c0b592c70441002e000800f2d1e05a403e80090112004400c801d08f2008400f800b04f2068403690d2803f19ac355400ba72e002c00f8032804309ec51a83b3005d00760008089001e5a3c00e8e09047657b200ec1690002003c6d691232d1e03fc3a8801d0daa1ca402d401d8112000486b8169001e36b489183070daa27640e289da8033002403e808902d2036c00c83ad2dae435a00cc00900fa0e4400881690d0e128408286f2802303fc007800101ce01a40d887512d1e05a46d687110d89003e00080ff0ea2039c00e801100d2003c388824e80230064010823900210086355816880230064008800101fe1d543a9875102d201f400486650cbe094401080991092153c022800b26d20d741ad8da705b20c54ab78301045e2f32010c08916a211bc88a86e921a5006600e800101fe1d543a88169004202ac00c813904f61462010d349013d006607f87510eaa4e54008800d000200840b5802500310086008800b001203fc3a892e7086a045c03e8db11cf634ac27c8028803b000407f87550ea20ba4177802100360072010c07d002205f400082f705d2038407f87530ea205a442481fb10324b8c24e8099006a2d4200ec0ff0002094c3a8824f002251f438880ff0eaa0004177807d02fa0d6c17b82e904a603d407081170ea600240738239003a0d840ae95cb0076015c13c81d7130201c200ec00d00fa11742aa83a300a1004600080ff0eaa1d4403e816901ce19ac09a9355009a00441ae859706b6164c124911f072601ec007814b013203d417486170072006c28780a1008100460008169026a19d2006c00102d203c4008800d003a19ac09a802d02a90076006801101ce57c4a86400d81be03c4000816900fa0024006825a8023037c078800102d201f4073800902be06dc006c255015619ac4338af1010a022a000c16901fe1d4c3a8807d001a03c406f80f302c6000442481fb01320044034849f0dc63e2c00e881925c6127401a401d801a03cc078801100d21b8c0008169093e57c407f87510ea601f442481630042440c7c580990eaa1694075908f16ae186c0c74011801a037c0b4800103f603fc3a8875300fa21240088055272e1fb2000c00d02c605a403e800101562bc404c801d0071000601b802b000100de00680f301e21b8c07f87550ea600b401b867500fa00240f7815b2aaa04bc8014037801a058c03e80090daa295c52680670b5a574a016c1f50ce900ae00680f301e21b8c0b180ff0eaa1d4c3a880092302112411c86d516662cdc11e828b00b200ac73181f5098100ae0b180f10f7204f40af8154804357c40af91ce802300340b180f301be03fc3a8807d15e2013c04c8021272e021c00892eb1b610086031802c801b05a4006802b094e0264252849f00a603fc3aa875300fa002403592e3206a00d486b910b22223894010829322f100d603e8037025e186c01a40379fea39d47fb8ddf0aee0192015c0530056002400695ff00d205a4343803501424f3c78a80b9122a2b8201ac1690d0e01f451d402b801a01a403e8009012e05a4343863524265be429884170cae11041b0400d80a600d401b8039001a) (q (ReplayFast.packedGroup 5 0x20c055893101710036000800d015651d405c400d800200c43438005015e02f437980d50a6212840d940058012001405c80db000202ac00f4005815e0c0c02f80750c9a0014181830700be000401883230012193406d8001279e1aac2fd933f001a0b742fe831f003a013a006c00901b6060497e80d4800b0c1c05c830300be00dc04a9543267d000e0048001000a000c4ec89f90d0e003405580830af2002400289f90002000c4ec800d015612b2006c9ff267e0eac06094cd0019000e002800300020a4c0c4808900263fb4008819a80271a1c0c480af000e004600481890d0e060c2f9800a800f3e6c16e40058002000c00280070022002400a94c4802300240558233298a4ec4ab187250daa004c4144007801200140018001000e02aca628003007a000434381411fbe0042003c005002a002400086870042027451f4005801200040178005000e005451f808d008601342a74015828212b4a3c4013aa320602008c0a9148900160048011000202ac19e800502822934040933e800b002400380030456004401d800100621a1c009800524f200fc50d8045143d004e004807904ee02a450c40078012000c115801100760004018814700f2146c003827712d5001e9f485ad00ea0fb408d400380120004343800313f2513c32589ff0156020a001c0010d0e3b02000c0b500120004001814101b60ab41038011000e061c004833d01b602041ed400780120004001814101b60ab4103802a8007004400480b505ba0004001800702de081c02480af0d32014a003c009016a0b7400380ce801b56bc0574007801a02d416e85ad000e559430f82d72b620352006c0b505ba000c00383ab065200948ca40038012001c1d58001014a000ca66801c800f002400080b505ba001c052811f0a3616b49074007801a001c90b80ae800f02d4006800701120b74009805f03121a6487b4013801e081c1ef400d800e005400940078012000405a801101d204dc00380f913f2003434c8034802b02d416e85fb0bfa0c7c2498009074e000405a801105ba04dc4a781d725c6137c01a80270dd6006a009c001016a0b7409b8013040e253c00a861c8027187c16e40038012002c4c04001816a011c0088001003200a4a6683ab267e02e40b983da800300240148019008e0004084801100660b7419482070006008c4fc40038052006402380010066042416e8207060e1a6400480110032011c1cf80291d0a3fbc0a6816b02c606340f6800328c202c429d80412a962b52000c00901ca012c009807708ea00e4000802d1dae38a46b6402d8012062a000c00908ea01dc1cf86d105fa017400081910299) (ReplayFast.packedGroup 3 0x2061c0014001800600240008687001a001400780110026007c05586ef000e1b542f9800b14d5004e0068005001e00043438183000f001400680890472003c0008687000e4f8c0cd905a80230024006808904720014007800100621a1ca7680a520b6001c2f9944f15c2041c092853101750036002830700021a1c37780050da61b5400682c1000a0c1c000803107b20eac7d08ab11572041c00b400d8da600141838001006206d416083d9001a0eac7d0898a801b00040188687000a1bcc9f18531040606ca002c009000a02bc06d8001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36893 : (runProg 6 (evenMask 217) (s36893,get4 s36893 0) p36893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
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
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h50 h56 h63 h64 h76 h80 h84 h90 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u56 (R u50 Z2783 50) 56) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36893 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R (R Z7451 u28 28) u80 80),(R u1 Z3 1)⟩,⟨(R u12 Z771 12),(R (R Z5086 u84 84) u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u1 Z1672 1),(R Z6386 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2411 63),Z6965,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4172 u84 84),(R Z7568 u28 28),(R Z190 u84 84)⟩,⟨(R Z1049 u53 53),Z5245,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1832,(R Z6721 u28 28),Z1832,Z1832⟩,⟨Z2663,(R (R Z7078 u80 80) u108 108),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z338 7),Z4415,(R Z7739 u28 28),(R u7 Z338 7)⟩,⟨Z1193,Z5435,Z1193,Z1193⟩,⟨Z1974,(R Z6796 u28 28),Z1974,Z1974⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7194 u80 80),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z605,Z4927,(R Z7849 u108 108),Z605⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5958,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2171,Z6873,Z2171,Z2171⟩,⟨Z3325,Z7326,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R (R Z7475 u80 80) u108 108),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z5110 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u50 Z1726 50),Z6470,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6995 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z267,Z4223,(R Z7596 u28 28),Z267⟩,⟨(R (R Z1099 u54 54) u150 150),(R Z5315 u90 90),(R (R Z1099 u54 54) u150 150),(R (R Z1099 u54 54) u150 150)⟩,⟨Z1856,Z6739,Z1856,Z1856⟩,⟨(R u56 Z2684 56),(R Z7097 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4487,(R (R Z7764 u28 28) u108 108),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5511,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2012 71),Z6813,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z7221,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z644,Z4956,Z644,Z644⟩,⟨(R u126 Z1536 126),Z6030,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6891 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3385,Z7375,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,(R Z7497 u108 108),(R u1 Z40 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5140 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1765,(R Z6562 u28 28),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7038 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z295,(R Z4274 u90 90),(R Z7646 u28 28),Z295⟩,⟨Z1119,(R Z5342 u90 90),Z1119,Z1119⟩,⟨(R Z1897 u53 53),Z6757,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2764 117),(R Z7131 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u12 Z456 12),Z4570,Z7788,(R u12 Z456 12)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5567,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2057,(R Z6835 u108 108),Z2057,Z2057⟩,⟨Z3104,(R Z7261 u108 108),Z3104,Z3104⟩⟩,⟨⟨Z683,Z5002,Z683,Z683⟩,⟨Z1584,(R Z6130 u28 28),Z1584,Z1584⟩,⟨Z2310,Z6919,Z2310,Z2310⟩,⟨Z3489,(R Z7406 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4128 u84 84) u90 90),(R Z7523 u28 28),Z88⟩,⟨Z973,(R Z5195 u90 90),Z973,Z973⟩,⟨(R u107 Z1808 107),Z6666,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2644,Z7060,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z321 71),Z4339,Z7707,(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5377 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6779 u80 80),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u117 Z2864 117),Z7160,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z540 u76 76),Z4703,(R Z7819 u108 108),(R Z540 u76 76)⟩,⟨Z1387,Z5670,Z1387,Z1387⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6854,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3209 126),(R Z7293 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5061 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6286,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2345 u125 125),(R Z6937 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3550,(R Z7428 u80 80),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R (R Z7457 u80 80) u108 108),(R u1 Z7 1)⟩,⟨Z778,(R Z5091 u84 84),Z778,Z778⟩,⟨(R u65 Z1695 65),Z6406,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2432 107),Z6973,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z194,(R Z4184 u84 84),Z7582,Z194⟩,⟨(R u117 Z1056 117),Z5266,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1836,Z6725,Z1836,Z1836⟩,⟨(R u56 (R u50 Z2667 50) 56),Z7082,(R u56 (R u50 Z2667 50) 56),(R u56 (R u50 Z2667 50) 56)⟩⟩,⟨⟨(R u7 Z342 7),Z4427,(R Z7743 u28 28),(R u7 Z342 7)⟩,⟨(R u56 Z1202 56),Z5447,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u7 Z1981 7),Z6800,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R (R Z7198 u80 80) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z618,(R Z4937 u90 90),Z618,Z618⟩,⟨Z1479,Z5978,Z1479,Z1479⟩,⟨(R Z2186 u108 108),Z6877,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3352,Z7338,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4052 u84 84),(R (R Z7479 u80 80) u108 108),(R u65 Z28 65)⟩,⟨Z859,(R Z5117 u84 84),Z859,Z859⟩,⟨Z1740,Z6502,Z1740,Z1740⟩,⟨(R Z2501 u108 108),Z7001,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z271,Z4235,(R Z7614 u108 108),Z271⟩,⟨Z1103,(R Z5322 u90 90),Z1103,Z1103⟩,⟨(R Z1865 u108 108),Z6743,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7101,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4523,Z7769,(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z5519,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2019 71),Z6817,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z7241,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z650,Z4964,Z650,Z650⟩,⟨(R Z1547 u90 90),(R Z6062 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2253,Z6895,Z2253,Z2253⟩,⟨Z3425,(R Z7384 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,(R Z7502 u28 28),(R u1 Z45 1)⟩,⟨Z941,(R Z5149 u84 84),Z941,Z941⟩,⟨(R Z1787 u43 43),Z6594,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),(R Z7043 u28 28),(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4288 u90 90),Z7654,(R u7 Z302 7)⟩,⟨Z1125,(R Z5350 u90 90),Z1125,Z1125⟩,⟨(R u117 Z1903 117),Z6761,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7135 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4584,(R Z7799 u108 108),(R (R Z487 u76 76) u90 90)⟩,⟨Z1370,Z5596,Z1370,Z1370⟩,⟨Z2069,(R Z6841 u28 28),Z2069,Z2069⟩,⟨Z3119,Z7270,Z3119,Z3119⟩⟩,⟨⟨Z695,Z5014,Z695,Z695⟩,⟨Z1600,Z6146,Z1600,Z1600⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6924,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3503,(R Z7410 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4141 u84 84),(R Z7528 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z980,(R Z5201 u90 90),Z980,Z980⟩,⟨Z1820,(R Z6694 u108 108),Z1820,Z1820⟩,⟨Z2648,(R Z7064 u108 108),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z326 71),Z4350,Z7715,(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5395 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1952,(R Z6784 u80 80),Z1952,Z1952⟩,⟨(R u56 Z2888 56),Z7164,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4906 u84 84),(R Z7827 u108 108),(R u12 Z551 12)⟩,⟨Z1391,Z5715,Z1391,Z1391⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6859 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7298 u80 80),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5066 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1639,(R (R Z6310 u28 28) u80 80),Z1639,Z1639⟩,⟨(R u126 Z2380 126),(R Z6941 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3613,(R Z7438 u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R Z7462 u80 80),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z5097 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z6426,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2451 u127 127),Z6979,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4196,(R Z7588 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,Z5275,Z1070,Z1070⟩,⟨(R Z1841 u164 164),Z6731,(R Z1841 u164 164),(R Z1841 u164 164)⟩,⟨(R u56 Z2671 56),Z7086,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4443,(R (R Z7750 u28 28) u108 108),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),Z5466,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1990 7),Z6804,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7204,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z625,(R Z4941 u90 90),Z625,Z625⟩,⟨Z1490,Z5994,Z1490,Z1490⟩,⟨(R u107 Z2228 107),Z6881,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3372,Z7348,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4058 u90 90),(R (R Z7484 u80 80) u108 108),(R u65 Z32 65)⟩,⟨(R u50 Z879 50),(R Z5125 u84 84),(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1753,(R Z6518 u108 108),Z1753,Z1753⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z7012 u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩⟩,⟨⟨Z287,Z4248,(R Z7627 u108 108),Z287⟩,⟨Z1107,(R Z5329 u90 90),Z1107,Z1107⟩,⟨(R Z1869 u108 108),Z6748,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u117 Z2746 117),Z7112,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4535,Z7774,(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5530,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,Z6823,Z2030,Z2030⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7248 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z654,Z4972,Z654,Z654⟩,⟨(R u63 Z1560 63),(R Z6086 u108 108),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u12 Z2257 12),Z6899,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3445,Z7390,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4114,(R Z7512 u28 28),(R u65 Z65 65)⟩,⟨Z958,(R Z5165 u84 84),Z958,Z958⟩,⟨(R Z1791 u43 43),Z6622,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2620,Z7050,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z309 7),(R Z4305 u90 90),(R Z7689 u28 28),(R u7 Z309 7)⟩,⟨Z1129,(R Z5356 u90 90),Z1129,Z1129⟩,⟨Z1919,Z6766,Z1919,Z1919⟩,⟨(R u126 Z2818 126),Z7146,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4642,(R Z7804 u108 108),(R Z491 u90 90)⟩,⟨Z1375,Z5615,Z1375,Z1375⟩,⟨Z2078,(R Z6845 u28 28),Z2078,Z2078⟩,⟨(R u126 Z3201 126),(R Z7279 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z701 u80 80),Z5034,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1604 u127 127),Z6166,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2328,(R Z6928 u108 108),Z2328,Z2328⟩,⟨Z3519,(R Z7416 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4150 u84 84),Z7541,(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z5214,Z989,Z989⟩,⟨Z1824,Z6713,Z1824,Z1824⟩,⟨Z2655,(R Z7070 u80 80),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z330 71),Z4372,(R Z7723 u108 108),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z5418,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1957,(R Z6788 u80 80),Z1957,Z1957⟩,⟨(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),Z7176,(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4910 u84 84),(R Z7837 u108 108),(R u12 Z559 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5766,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z6864,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),(R Z7302 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5074 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1653 u80 80),(R Z6342 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u126 Z2388 126),(R Z6949 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3641,(R Z7443 u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,(R Z7468 u80 80),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z5104 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1713,Z6446,Z1713,Z1713⟩,⟨Z2463,Z6987,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4208,(R Z7592 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,Z5296,Z1082,Z1082⟩,⟨Z1848,Z6735,Z1848,Z1848⟩,⟨(R u56 (R u50 Z2679 50) 56),Z7090,(R u56 (R u50 Z2679 50) 56),(R u56 (R u50 Z2679 50) 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4462,(R (R Z7755 u28 28) u108 108),(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5489,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u7 Z1996 7),Z6809,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7211 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z631,(R Z4947 u90 90),Z631,Z631⟩,⟨(R Z1498 u125 125),Z6010,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2234 107),Z6887,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3378,(R (R Z7358 u28 28) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4068,(R Z7491 u28 28),(R u1 Z36 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5131 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1761 u114 114),(R Z6538 u28 28),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7024,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z291,(R Z4263 u90 90),(R Z7633 u28 28),Z291⟩,⟨Z1112,(R Z5335 u90 90),Z1112,Z1112⟩,⟨Z1876,Z6753,Z1876,Z1876⟩,⟨(R u117 Z2755 117),Z7123,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u12 Z441 12),Z4558,(R Z7783 u108 108),(R u12 Z441 12)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5546,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u56 Z2042 56),Z6831,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7253 u28 28) u108 108),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4984,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1574,Z6114,Z1574,Z1574⟩,⟨(R u12 Z2261 12),Z6906,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3469,(R (R Z7401 u28 28) u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4123 u84 84),Z7517,(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R Z5176 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z1796 107),Z6646,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2635 u179 179),Z7055,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u7 Z317 7),Z4316,(R Z7695 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5368 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,Z6773,Z1931,Z1931⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7153,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R Z519 u43 43),Z4666,Z7810,(R Z519 u43 43)⟩,⟨Z1379,Z5636,Z1379,Z1379⟩,⟨(R Z2082 u120 120),Z6849,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3205 126),(R Z7283 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z705,(R (R Z5057 u84 84) u90 90),Z705,Z705⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6190,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2336,(R Z6933 u80 80),Z2336,Z2336⟩,⟨Z3545,(R Z7420 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z164,(R Z4162 u84 84),(R Z7561 u108 108),Z164⟩,⟨Z1028,Z5236,Z1028,Z1028⟩,⟨Z1828,Z6717,Z1828,Z1828⟩,⟨Z2659,(R Z7074 u80 80),Z2659,Z2659⟩⟩,⟨⟨Z334,Z4391,(R Z7734 u28 28),Z334⟩,⟨(R u71 Z1175 71),Z5426,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1963,(R Z6792 u80 80),Z1963,Z1963⟩,⟨(R u57 Z2941 57),(R Z7188 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),(R Z4916 u84 84),(R Z7843 u108 108),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5818,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6869,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3318,Z7314,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5078 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1658 u80 80),Z6370,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u126 Z2394 126),Z6957,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3647,(R (R Z7447 u28 28) u80 80),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R (R Z7452 u28 28) u80 80),(R u1 Z4 1)⟩,⟨Z774,(R Z5088 u84 84),Z774,Z774⟩,⟨(R u65 Z1689 65),Z6394,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2415 63),(R Z6967 u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4181 u84 84),Z7572,(R (R Z191 u76 76) u84 84)⟩,⟨Z1051,Z5248,Z1051,Z1051⟩,⟨Z1833,Z6722,Z1833,Z1833⟩,⟨Z2664,(R Z7079 u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z339 7),Z4416,(R Z7740 u28 28),(R u7 Z339 7)⟩,⟨(R u56 Z1195 56),Z5436,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1975,Z6797,Z1975,Z1975⟩,⟨(R u121 Z2949 121),(R Z7195 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z606,Z4929,(R Z7851 u108 108),Z606⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5962,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2180,(R Z6874 u108 108),Z2180,Z2180⟩,⟨Z3326,(R Z7328 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3907,(R Z7476 u80 80),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z5113 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u50 Z1729 50),Z6486,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6996 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z268,Z4224,Z7599,Z268⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5317 u90 90),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1857,Z6740,Z1857,Z1857⟩,⟨(R u56 Z2685 56),Z7098,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4495,(R (R Z7765 u28 28) u108 108),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),Z5513,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2013 71),(R Z6814 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),(R Z7223 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z646,Z4958,Z646,Z646⟩,⟨(R u126 Z1541 126),Z6046,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6892,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3386,Z7377,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4083,Z7498,(R u1 Z41 1)⟩,⟨Z926,(R Z5141 u84 84),Z926,Z926⟩,⟨Z1766,Z6574,Z1766,Z1766⟩,⟨(R u50 Z2576 50),Z7039,(R u50 Z2576 50),(R u50 Z2576 50)⟩⟩,⟨⟨Z296,(R Z4276 u90 90),(R Z7647 u28 28),Z296⟩,⟨Z1121,(R Z5344 u90 90),Z1121,Z1121⟩,⟨Z1899,Z6758,Z1899,Z1899⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7132 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z459,Z4571,(R Z7791 u108 108),Z459⟩,⟨(R (R Z1364 u28 28) u155 155),Z5570,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2058,Z6837,Z2058,Z2058⟩,⟨Z3106,Z7265,Z3106,Z3106⟩⟩,⟨⟨Z684,Z5007,Z684,Z684⟩,⟨Z1585,Z6134,Z1585,Z1585⟩,⟨Z2313,Z6920,Z2313,Z2313⟩,⟨Z3498,(R (R Z7407 u80 80) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4136 u84 84),(R Z7525 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z974,(R Z5196 u90 90),Z974,Z974⟩,⟨Z1814,Z6670,Z1814,Z1814⟩,⟨Z2645,Z7061,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z322 71),Z4340,(R Z7708 u108 108),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5380 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6780 u80 80),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7161,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z547 12),Z4704,(R Z7823 u108 108),(R u12 Z547 12)⟩,⟨Z1388,Z5685,Z1388,Z1388⟩,⟨(R u121 Z2115 121),Z6856,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7294 u80 80),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5062 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1633,(R Z6294 u80 80),Z1633,Z1633⟩,⟨(R Z2346 u125 125),(R Z6938 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3608,(R (R Z7434 u28 28) u80 80),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z7458 u80 80),(R u1 Z12 1)⟩,⟨Z782,(R Z5092 u84 84),Z782,Z782⟩,⟨(R u65 Z1698 65),(R Z6410 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2434 107),Z6976,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4190 u90 90),Z7583,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),Z5269,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1837,Z6726,Z1837,Z1837⟩,⟨(R u50 Z2668 50),Z7083,(R u50 Z2668 50),(R u50 Z2668 50)⟩⟩,⟨⟨(R u7 Z343 7),Z4431,(R (R Z7744 u28 28) u108 108),(R u7 Z343 7)⟩,⟨Z1203,Z5452,Z1203,Z1203⟩,⟨(R u7 Z1984 7),Z6801,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z7199 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,(R Z4938 u90 90),Z620,Z620⟩,⟨Z1484,Z5982,Z1484,Z1484⟩,⟨Z2187,(R Z6878 u108 108),Z2187,Z2187⟩,⟨Z3353,(R Z7339 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4054,(R Z7481 u80 80),(R u65 Z29 65)⟩,⟨Z864,(R Z5119 u84 84),Z864,Z864⟩,⟨Z1743,Z6506,Z1743,Z1743⟩,⟨(R (R Z2502 u80 80) u108 108),Z7003,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩⟩,⟨⟨Z284,Z4236,(R Z7619 u108 108),Z284⟩,⟨Z1104,(R Z5325 u90 90),Z1104,Z1104⟩,⟨(R Z1866 u108 108),(R Z6744 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7102,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4524,Z7770,(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5521,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2021 71),Z6818,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),Z7242,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z651,Z4966,Z651,Z651⟩,⟨Z1553,Z6074,Z1553,Z1553⟩,⟨Z2254,Z6896,Z2254,Z2254⟩,⟨Z3427,Z7386,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4095,Z7503,(R u65 Z62 65)⟩,⟨Z942,(R Z5150 u84 84),Z942,Z942⟩,⟨Z1788,Z6602,Z1788,Z1788⟩,⟨(R (R (R (R u50 Z2586 50) u54 54) u58 58) u178 178),Z7046,(R (R (R (R u50 Z2586 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2586 50) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4294 u90 90),(R Z7674 u108 108),(R u7 Z306 7)⟩,⟨Z1126,(R Z5352 u90 90),Z1126,Z1126⟩,⟨(R u117 Z1905 117),Z6762,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7136 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z488 u76 76),Z4623,Z7800,(R Z488 u76 76)⟩,⟨Z1372,Z5606,Z1372,Z1372⟩,⟨Z2071,(R Z6842 u28 28),Z2071,Z2071⟩,⟨(R Z3120 u108 108),Z7273,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z696,Z5016,Z696,Z696⟩,⟨(R Z1601 u127 127),Z6150,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6925,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3505,(R Z7412 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4142 u84 84),(R Z7529 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R Z5203 u90 90),Z982,Z982⟩,⟨Z1821,(R Z6698 u108 108),Z1821,Z1821⟩,⟨Z2649,Z7067,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z327 71),Z4362,Z7717,(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5398 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1953,(R Z6785 u80 80),Z1953,Z1953⟩,⟨(R u56 Z2897 56),Z7165,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4907 u84 84),(R Z7828 u108 108),(R u12 Z553 12)⟩,⟨Z1392,Z5725,Z1392,Z1392⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6860,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7299 u80 80),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5068 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1641,(R Z6322 u80 80),Z1641,Z1641⟩,⟨(R u126 Z2382 126),(R (R Z6942 u80 80) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3632,(R Z7439 u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3750,(R Z7463 u80 80),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z5100 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z6430,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,(R Z6982 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4199,(R Z7589 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z5285,Z1076,Z1076⟩,⟨(R Z1844 u164 164),Z6732,(R Z1844 u164 164),(R Z1844 u164 164)⟩,⟨(R u56 Z2673 56),Z7087,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4450,(R Z7752 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5471,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1992 7),Z6806,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z7205 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z626,(R Z4942 u90 90),Z626,Z626⟩,⟨(R Z1495 u125 125),Z5998,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2230 107),Z6884,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3373,(R Z7349 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4060 u90 90),(R (R Z7485 u80 80) u108 108),(R u65 Z33 65)⟩,⟨(R u50 Z882 50),(R Z5127 u84 84),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1756,Z6526,Z1756,Z1756⟩,⟨Z2507,Z7016,Z2507,Z2507⟩⟩,⟨⟨Z288,(R Z4254 u90 90),(R Z7628 u108 108),Z288⟩,⟨Z1108,(R Z5330 u90 90),Z1108,Z1108⟩,⟨(R Z1870 u108 108),(R Z6749 u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u117 Z2749 117),Z7113,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4536,Z7776,(R u65 Z431 65)⟩,⟨(R Z1282 u90 90),Z5535,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2031,Z6824,Z2031,Z2031⟩,⟨(R u121 Z3059 121),(R Z7250 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,Z4977,Z657,Z657⟩,⟨(R u63 Z1562 63),Z6094,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u12 Z2258 12),Z6900,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3446,Z7391,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,Z7513,(R u65 Z66 65)⟩,⟨Z961,(R Z5167 u84 84),Z961,Z961⟩,⟨Z1792,Z6626,Z1792,Z1792⟩,⟨Z2623,Z7051,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z310 7),(R Z4306 u90 90),(R Z7690 u28 28),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R Z5361 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,(R Z6769 u28 28),Z1924,Z1924⟩,⟨Z2825,Z7147,Z2825,Z2825⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4643,Z7806,(R (R Z492 u76 76) u90 90)⟩,⟨Z1376,Z5627,Z1376,Z1376⟩,⟨(R Z2079 u120 120),(R Z6846 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3202 126),Z7280,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z702 u80 80),Z5037,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1605 u127 127),(R Z6174 u80 80),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2330,Z6929,Z2330,Z2330⟩,⟨Z3521,(R Z7417 u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,(R Z4151 u84 84),(R Z7542 u108 108),Z141⟩,⟨(R (R Z996 u28 28) u148 148),Z5220,(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨Z1825,Z6714,Z1825,Z1825⟩,⟨Z2656,(R Z7071 u80 80),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z331 71),Z4376,Z7725,(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5419,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1959,(R (R Z6789 u80 80) u108 108),Z1959,Z1959⟩,⟨(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),(R Z7178 u28 28),(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4911 u84 84),(R Z7838 u108 108),(R u12 Z561 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5769,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2136,(R Z6865 u108 108),Z2136,Z2136⟩,⟨(R u126 Z3306 126),(R (R Z7303 u80 80) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5075 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1655 u80 80),Z6350,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u126 Z2390 126),Z6950,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3642,(R (R Z7444 u28 28) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7469 u80 80),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z5105 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u50 Z1718 50),Z6450,(R u50 Z1718 50),(R u50 Z1718 50)⟩,⟨Z2472,(R Z6988 u108 108),Z2472,Z2472⟩⟩,⟨⟨Z247,Z4211,(R (R Z7593 u28 28) u108 108),Z247⟩,⟨Z1088,Z5305,Z1088,Z1088⟩,⟨Z1850,Z6736,Z1850,Z1850⟩,⟨(R u50 Z2680 50),(R Z7091 u108 108),(R u50 Z2680 50),(R u50 Z2680 50)⟩⟩,⟨⟨(R Z386 u80 80),Z4463,(R (R Z7759 u28 28) u108 108),(R Z386 u80 80)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5492,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u7 Z1997 7),Z6810,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7213,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z632,(R Z4950 u90 90),Z632,Z632⟩,⟨(R Z1499 u125 125),(R Z6014 u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2235 107),Z6888,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3380,Z7364,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4071,Z7494,(R u1 Z37 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5133 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1762 u114 114),(R Z6542 u28 28),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u121 Z2547 121),Z7026,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z292,(R Z4264 u90 90),Z7634,Z292⟩,⟨Z1114,(R Z5338 u90 90),Z1114,Z1114⟩,⟨Z1893,(R Z6754 u28 28),Z1893,Z1893⟩,⟨(R u117 Z2757 117),(R Z7124 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z446,Z4559,Z7784,Z446⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5549,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u56 Z2044 56),Z6832,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7255 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4989,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1580,Z6118,Z1580,Z1580⟩,⟨(R u12 Z2262 12),Z6911,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3470,(R Z7402 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4124 u84 84),(R Z7518 u108 108),(R u65 Z70 65)⟩,⟨(R Z968 u84 84),(R Z5185 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z1799 107),Z6650,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2640,Z7056,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z318 71),Z4328,(R Z7696 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5371 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1937,Z6774,Z1937,Z1937⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7154 u108 108),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u107 Z532 107),Z4667,(R Z7812 u108 108),(R u107 Z532 107)⟩,⟨Z1381,Z5645,Z1381,Z1381⟩,⟨Z2083,Z6850,Z2083,Z2083⟩,⟨(R u126 Z3206 126),Z7286,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5058 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6194 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2339,(R Z6934 u80 80),Z2339,Z2339⟩,⟨Z3546,(R Z7421 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z180,(R Z4163 u84 84),(R Z7562 u108 108),Z180⟩,⟨Z1044,Z5239,Z1044,Z1044⟩,⟨Z1829,Z6718,Z1829,Z1829⟩,⟨Z2660,(R Z7075 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z335 7),Z4396,(R Z7735 u28 28),(R u7 Z335 7)⟩,⟨Z1182,Z5429,Z1182,Z1182⟩,⟨Z1965,Z6793,Z1965,Z1965⟩,⟨(R u57 Z2945 57),(R Z7189 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,(R Z4919 u84 84),(R Z7844 u108 108),Z599⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5830,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6870 u108 108),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3319,(R Z7316 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5080 u84 84) u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1659,Z6374,Z1659,Z1659⟩,⟨Z2401,Z6959,Z2401,Z2401⟩,⟨Z3649,(R (R Z7448 u28 28) u80 80),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R Z7455 u80 80),(R u1 Z5 1)⟩,⟨(R u12 Z775 12),(R Z5089 u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1692 65),Z6398,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2423 u43 43),Z6969,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4182 u84 84),(R Z7578 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u117 Z1053 117),Z5251,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1834,Z6723,Z1834,Z1834⟩,⟨Z2665,(R Z7080 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z340 7),Z4422,(R Z7741 u28 28),(R u7 Z340 7)⟩,⟨(R u56 Z1197 56),Z5438,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1976,Z6798,Z1976,Z1976⟩,⟨(R u121 Z2951 121),(R Z7196 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z609,Z4930,Z609,Z609⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5970 u80 80),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2183 u108 108),Z6875,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3328,(R Z7333 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3966,(R Z7477 u80 80),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z5115 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,(R Z6494 u28 28),Z1734,Z1734⟩,⟨Z2482,(R (R Z6997 u28 28) u108 108),Z2482,Z2482⟩⟩,⟨⟨Z269,Z4227,Z7607,Z269⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5319 u90 90),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1860,Z6741,Z1860,Z1860⟩,⟨Z2700,Z7099,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z418 65),Z4508,(R Z7766 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),Z5514,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2016 71),Z6815,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7232,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z647,Z4959,Z647,Z647⟩,⟨(R u126 Z1542 126),Z6050,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6893,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3388,(R Z7379 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4084,Z7499,(R u1 Z42 1)⟩,⟨Z938,(R Z5143 u84 84),Z938,Z938⟩,⟨Z1768,Z6582,Z1768,Z1768⟩,⟨(R (R (R (R u50 Z2581 50) u54 54) u58 58) u178 178),Z7040,(R (R (R (R u50 Z2581 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2581 50) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z297,(R Z4282 u90 90),(R (R Z7648 u28 28) u108 108),Z297⟩,⟨Z1123,(R Z5345 u90 90),Z1123,Z1123⟩,⟨(R u117 Z1900 117),Z6759,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7133 u28 28) u108 108),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z473,Z4582,(R Z7792 u108 108),Z473⟩,⟨Z1368,Z5579,Z1368,Z1368⟩,⟨Z2061,(R Z6839 u28 28),Z2061,Z2061⟩,⟨Z3115,Z7266,Z3115,Z3115⟩⟩,⟨⟨Z685,Z5010,Z685,Z685⟩,⟨Z1590,Z6138,Z1590,Z1590⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6922 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3500,(R Z7408 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4138 u84 84),(R Z7526 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,(R Z5198 u90 90),Z976,Z976⟩,⟨Z1818,Z6682,Z1818,Z1818⟩,⟨Z2646,Z7062,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z324 71),Z4343,Z7713,(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z5390 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6782 u80 80),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u56 Z2884 56),Z7162,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4904 u84 84),Z7824,(R u12 Z548 12)⟩,⟨Z1389,Z5691,Z1389,Z1389⟩,⟨(R u121 Z2117 121),Z6857,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z3231 63),(R Z7295 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5063 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1634,(R Z6298 u80 80),Z1634,Z1634⟩,⟨(R Z2347 u125 125),(R Z6939 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3609,(R Z7436 u80 80),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R Z7459 u80 80),(R u1 Z13 1)⟩,⟨Z811,(R Z5094 u84 84),Z811,Z811⟩,⟨(R u65 Z1700 65),Z6418,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2438 107),Z6977,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4191 u90 90),(R Z7584 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1064 117),Z5270,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1838,(R Z6727 u108 108),Z1838,Z1838⟩,⟨(R u50 Z2669 50),Z7084,(R u50 Z2669 50),(R u50 Z2669 50)⟩⟩,⟨⟨(R u7 Z344 7),Z4439,(R Z7748 u28 28),(R u7 Z344 7)⟩,⟨Z1210,Z5457,Z1210,Z1210⟩,⟨(R u7 Z1986 7),(R Z6802 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z7200 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,(R Z4939 u90 90),Z621,Z621⟩,⟨Z1485,Z5986,Z1485,Z1485⟩,⟨(R Z2188 u108 108),(R Z6879 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3357,Z7340,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4055,(R Z7482 u80 80),(R u65 Z30 65)⟩,⟨Z875,(R Z5120 u84 84),Z875,Z875⟩,⟨Z1749,Z6510,Z1749,Z1749⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z7005 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩⟩,⟨⟨Z285,Z4246,(R Z7623 u108 108),Z285⟩,⟨Z1105,(R Z5327 u90 90),Z1105,Z1105⟩,⟨Z1867,Z6745,Z1867,Z1867⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7103 u108 108),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z427 65),Z4527,Z7771,(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5522,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2022 71),Z6820,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7243,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z652,Z4969,Z652,Z652⟩,⟨Z1554,Z6078,Z1554,Z1554⟩,⟨(R u12 Z2255 12),(R Z6897 u108 108),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3441,Z7387,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4096,Z7506,(R u65 Z63 65)⟩,⟨Z943,(R Z5152 u84 84),Z943,Z943⟩,⟨(R Z1789 u43 43),Z6610,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2613,Z7047,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z307 7),(R Z4295 u90 90),(R Z7678 u108 108),(R u7 Z307 7)⟩,⟨Z1127,(R Z5353 u90 90),Z1127,Z1127⟩,⟨(R u117 Z1911 117),(R Z6764 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7141 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4624,Z7801,(R (R Z489 u76 76) u90 90)⟩,⟨Z1373,Z5609,Z1373,Z1373⟩,⟨Z2074,(R Z6843 u28 28),Z2074,Z2074⟩,⟨(R Z3121 u108 108),(R Z7274 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z699 u80 80),Z5019,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1602 u127 127),Z6158,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2323,Z6926,Z2323,Z2323⟩,⟨Z3506,(R (R Z7413 u28 28) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4143 u84 84),(R Z7530 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,(R Z5206 u90 90),Z983,Z983⟩,⟨Z1822,Z6702,Z1822,Z1822⟩,⟨Z2651,(R Z7068 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z328 71),Z4364,(R Z7719 u108 108),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5401 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1954,(R Z6786 u80 80),Z1954,Z1954⟩,⟨(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R Z7168 u108 108),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4908 u84 84),(R Z7833 u108 108),(R u12 Z555 12)⟩,⟨Z1393,Z5736,Z1393,Z1393⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6861,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7300 u80 80),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5071 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1643,(R Z6326 u80 80),Z1643,Z1643⟩,⟨(R u126 Z2384 126),Z6946,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3633,(R (R Z7440 u80 80) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R (R Z7464 u80 80) u108 108),(R u1 Z18 1)⟩,⟨(R u1 Z828 1),(R Z5102 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1706,(R Z6434 u108 108),Z1706,Z1706⟩,⟨Z2459,Z6983,Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4203,(R Z7590 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z5287,Z1077,Z1077⟩,⟨Z1845,(R Z6733 u80 80),Z1845,Z1845⟩,⟨(R u56 (R u50 Z2677 50) 56),Z7088,(R u56 (R u50 Z2677 50) 56),(R u56 (R u50 Z2677 50) 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4451,(R Z7753 u28 28),(R u71 Z366 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5481,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1993 7),Z6807,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z7209,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z628,(R Z4944 u90 90),Z628,Z628⟩,⟨(R Z1496 u125 125),Z6002,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2232 107),Z6885,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3375,(R Z7356 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4064,(R Z7488 u80 80),(R u65 Z34 65)⟩,⟨Z885,(R Z5128 u84 84),Z885,Z885⟩,⟨(R Z1759 u114 114),Z6530,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7022,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩⟩,⟨⟨Z289,(R Z4256 u90 90),(R Z7629 u108 108),Z289⟩,⟨Z1109,(R Z5332 u90 90),Z1109,Z1109⟩,⟨Z1871,Z6750,Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R Z7114 u108 108),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z436,Z4547,(R Z7778 u108 108),Z436⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5540,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u56 Z2036 56),(R Z6829 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7251 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z663,Z4981,Z663,Z663⟩,⟨(R u63 Z1563 63),Z6098,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2259,Z6901,Z2259,Z2259⟩,⟨Z3447,(R Z7398 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,Z7515,(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R Z5170 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u107 Z1793 107),Z6634,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2632,(R Z7053 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),(R Z4307 u90 90),(R Z7691 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R Z5363 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,Z6771,Z1925,Z1925⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7148 u108 108),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z493,Z4644,(R Z7808 u108 108),Z493⟩,⟨Z1377,Z5630,Z1377,Z1377⟩,⟨(R Z2080 u120 120),(R Z6847 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3203 126),Z7281,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z703,Z5040,Z703,Z703⟩,⟨Z1606,Z6178,Z1606,Z1606⟩,⟨Z2332,Z6931,Z2332,Z2332⟩,⟨Z3522,(R Z7418 u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4159 u84 84),(R Z7557 u108 108),(R u12 Z158 12)⟩,⟨Z1023,Z5227,Z1023,Z1023⟩,⟨Z1826,Z6715,Z1826,Z1826⟩,⟨Z2657,(R (R Z7072 u28 28) u80 80),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z332 71),Z4379,(R Z7727 u108 108),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5421,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1961,(R Z6790 u80 80),Z1961,Z1961⟩,⟨(R u57 Z2939 57),Z7182,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4913 u84 84),(R Z7839 u108 108),(R u12 Z564 12)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5772,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2145,Z6866,Z2145,Z2145⟩,⟨(R (R Z3315 u120 120) u127 127),Z7309,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5076 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1656 u80 80),Z6358,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u126 Z2391 126),Z6953,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3644,(R (R Z7445 u28 28) u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R (R Z7470 u80 80) u108 108),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z5107 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,Z6462,Z1723,Z1723⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6990,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z263,Z4212,(R Z7594 u28 28),Z263⟩,⟨(R (R Z1097 u30 30) u150 150),(R Z5313 u90 90),(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩,⟨Z1851,Z6737,Z1851,Z1851⟩,⟨(R u50 Z2681 50),Z7093,(R u50 Z2681 50),(R u50 Z2681 50)⟩⟩,⟨⟨Z387,Z4475,(R Z7761 u28 28),Z387⟩,⟨Z1235,Z5501,Z1235,Z1235⟩,⟨(R u71 Z2007 71),Z6811,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z7216,Z3018,Z3018⟩⟩,⟨⟨Z635,Z4952,Z635,Z635⟩,⟨(R u126 Z1530 126),Z6022,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6889,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3382,Z7365,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4072,Z7495,(R u1 Z38 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5136 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1763 u114 114),(R Z6550 u28 28),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2548 121),(R Z7027 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z293,(R Z4266 u90 90),Z7637,Z293⟩,⟨Z1116,(R Z5340 u90 90),Z1116,Z1116⟩,⟨(R Z1894 u53 53),Z6755,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2758 117),(R Z7128 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u12 Z452 12),Z4560,Z7785,(R u12 Z452 12)⟩,⟨Z1341,Z5559,Z1341,Z1341⟩,⟨(R u56 Z2047 56),Z6833,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7256 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4992,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1581,Z6122,Z1581,Z1581⟩,⟨(R Z2263 u43 43),(R Z6913 u108 108),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3472,(R Z7403 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4126 u84 84) u90 90),Z7520,(R u65 Z71 65)⟩,⟨Z969,(R Z5193 u90 90),Z969,Z969⟩,⟨(R u107 Z1802 107),Z6654,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2642,(R Z7058 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z319 71),Z4330,Z7699,(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5374 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6775 u108 108),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u63 Z2842 63),Z7158,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u107 Z535 107),Z4668,(R Z7813 u108 108),(R u107 Z535 107)⟩,⟨Z1384,Z5661,Z1384,Z1384⟩,⟨(R u57 Z2089 57),Z6851,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),(R Z7287 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z5059 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6214,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2342 u125 125),(R Z6935 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3547,(R Z7422 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4170 u84 84),(R Z7563 u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1046 u53 53),Z5240,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1830,Z6719,Z1830,Z1830⟩,⟨Z2661,(R Z7076 u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z336 7),Z4403,(R Z7736 u28 28),(R u7 Z336 7)⟩,⟨Z1184,Z5431,Z1184,Z1184⟩,⟨Z1966,Z6794,Z1966,Z1966⟩,⟨(R u57 Z2946 57),(R (R Z7192 u28 28) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z602,(R Z4921 u90 90),(R Z7845 u108 108),Z602⟩,⟨Z1447,Z5845,Z1447,Z1447⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6871,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3321,Z7318,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5081 u84 84) u90 90),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u1 Z1663 1),Z6378,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2404 63),Z6960,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3651,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R Z7456 u80 80),(R u1 Z6 1)⟩,⟨(R u12 Z777 12),(R Z5090 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1694 65),Z6402,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2428 107),(R Z6972 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4183 u84 84),Z7581,(R (R Z193 u76 76) u84 84)⟩,⟨Z1054,Z5256,Z1054,Z1054⟩,⟨Z1835,Z6724,Z1835,Z1835⟩,⟨Z2666,(R Z7081 u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z341 7),Z4423,(R Z7742 u28 28),(R u7 Z341 7)⟩,⟨(R u56 Z1200 56),Z5441,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1977,Z6799,Z1977,Z1977⟩,⟨(R u121 Z2952 121),(R Z7197 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z615,Z4935,Z615,Z615⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5974,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2185 u108 108),Z6876,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3351,Z7337,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4050 u84 84),(R Z7478 u80 80),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z5116 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1739,Z6498,Z1739,Z1739⟩,⟨Z2488,(R Z6998 u28 28),Z2488,Z2488⟩⟩,⟨⟨Z270,Z4228,(R Z7608 u108 108),Z270⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5320 u90 90),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1863,Z6742,Z1863,Z1863⟩,⟨(R (R Z2713 u114 114) u120 120),Z7100,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4516,(R Z7768 u28 28),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5516,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2018 71),Z6816,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7240,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z649,Z4961,Z649,Z649⟩,⟨(R u126 Z1546 126),Z6058,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2241 107),Z6894,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3390,Z7383,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4091,Z7501,(R u1 Z43 1)⟩,⟨Z940,(R Z5146 u84 84),Z940,Z940⟩,⟨Z1771,(R Z6586 u108 108),Z1771,Z1771⟩,⟨(R (R (R (R u50 Z2582 50) u54 54) u58 58) u178 178),Z7042,(R (R (R (R u50 Z2582 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2582 50) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z298,(R Z4284 u90 90),(R Z7649 u28 28),Z298⟩,⟨Z1124,(R Z5347 u90 90),Z1124,Z1124⟩,⟨Z1902,(R Z6760 u108 108),Z1902,Z1902⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7134 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z484,Z4583,Z7798,Z484⟩,⟨Z1369,Z5590,Z1369,Z1369⟩,⟨Z2067,(R Z6840 u28 28),Z2067,Z2067⟩,⟨(R Z3118 u108 108),(R Z7268 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z687,Z5013,Z687,Z687⟩,⟨Z1591,Z6142,Z1591,Z1591⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6923,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3501,(R Z7409 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4140 u84 84),(R (R Z7527 u28 28) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,(R Z5200 u90 90),Z977,Z977⟩,⟨Z1819,Z6686,Z1819,Z1819⟩,⟨Z2647,Z7063,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z325 71),Z4344,(R Z7714 u108 108),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z5392 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1951,(R (R Z6783 u28 28) u80 80),Z1951,Z1951⟩,⟨(R u56 Z2885 56),(R Z7163 u108 108),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4905 u84 84) u90 90),Z7825,(R u12 Z550 12)⟩,⟨Z1390,Z5700,Z1390,Z1390⟩,⟨(R u121 Z2119 121),Z6858,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z7297 u28 28) u80 80),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5065 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R Z6306 u80 80),Z1637,Z1637⟩,⟨(R u126 Z2377 126),(R Z6940 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3610,(R Z7437 u80 80),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R Z7461 u80 80),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z5095 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z6422,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2440 107),(R Z6978 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4192 u90 90),Z7586,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1067 117),Z5272,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1839 u164 164),Z6729,(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨(R u50 Z2670 50),(R Z7085 u28 28),(R u50 Z2670 50),(R u50 Z2670 50)⟩⟩,⟨⟨(R u71 Z361 71),Z4440,(R Z7749 u28 28),(R u71 Z361 71)⟩,⟨Z1222,Z5462,Z1222,Z1222⟩,⟨(R u7 Z1987 7),Z6803,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z7201 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z623,(R Z4940 u90 90),Z623,Z623⟩,⟨Z1487,(R Z5990 u28 28),Z1487,Z1487⟩,⟨(R u107 Z2226 107),(R Z6880 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3359,Z7347,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4056,(R (R Z7483 u80 80) u108 108),(R u65 Z31 65)⟩,⟨(R u50 Z877 50),(R Z5122 u84 84),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1751,Z6514,Z1751,Z1751⟩,⟨(R (R Z2505 u80 80) u108 108),Z7011,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩⟩,⟨⟨Z286,Z4247,Z7625,Z286⟩,⟨Z1106,(R Z5328 u90 90),Z1106,Z1106⟩,⟨(R Z1868 u108 108),Z6746,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7108 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4528,(R Z7772 u108 108),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5525,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2023 71),Z6822,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),(R Z7244 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,Z4971,Z653,Z653⟩,⟨(R u63 Z1557 63),Z6082,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2256,Z6898,Z2256,Z2256⟩,⟨Z3443,(R Z7388 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R Z7508 u108 108),(R u65 Z64 65)⟩,⟨Z954,(R Z5155 u84 84),Z954,Z954⟩,⟨(R Z1790 u43 43),(R Z6614 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2619,(R Z7049 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z308 7),(R Z4296 u90 90),(R Z7688 u28 28),(R u7 Z308 7)⟩,⟨Z1128,(R Z5355 u90 90),Z1128,Z1128⟩,⟨(R u117 Z1914 117),Z6765,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7143,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4631,Z7803,(R (R Z490 u76 76) u90 90)⟩,⟨Z1374,Z5610,Z1374,Z1374⟩,⟨(R Z2077 u120 120),(R (R Z6844 u28 28) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3200 126),Z7275,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z700 u80 80),Z5031,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1603 u127 127),Z6162,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2325,Z6927,Z2325,Z2325⟩,⟨Z3517,(R Z7415 u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4144 u84 84),Z7533,(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,Z5212,Z986,Z986⟩,⟨Z1823,Z6710,Z1823,Z1823⟩,⟨Z2652,(R Z7069 u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z329 71),Z4371,Z7721,(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5410 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1955,(R Z6787 u80 80),Z1955,Z1955⟩,⟨(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),(R Z7169 u108 108),(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4909 u84 84),Z7835,(R u12 Z557 12)⟩,⟨Z1427,Z5745,Z1427,Z1427⟩,⟨(R u121 Z2126 121),Z6863,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),(R Z7301 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5073 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1650,(R (R Z6334 u80 80) u108 108),Z1650,Z1650⟩,⟨(R u126 Z2386 126),Z6948,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3635,(R Z7442 u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7466 u80 80),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z5103 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z6442,Z1712,Z1712⟩,⟨Z2461,Z6986,Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4207,(R Z7591 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z5290,Z1079,Z1079⟩,⟨Z1847,Z6734,Z1847,Z1847⟩,⟨(R u56 (R u50 Z2678 50) 56),Z7089,(R u56 (R u50 Z2678 50) 56),(R u56 (R u50 Z2678 50) 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4452,(R Z7754 u28 28),(R u71 Z367 71)⟩,⟨(R Z1232 u120 120),Z5486,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1995 7),(R Z6808 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7210,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z629,(R Z4945 u90 90),Z629,Z629⟩,⟨(R Z1497 u125 125),Z6006,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2233 107),(R Z6886 u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3376,(R Z7357 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z4067,Z7490,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5130 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1760,(R Z6534 u28 28),Z1760,Z1760⟩,⟨(R u57 (R u50 Z2515 50) 57),(R Z7023 u108 108),(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩⟩,⟨⟨Z290,(R Z4260 u90 90),Z7630,Z290⟩,⟨Z1110,(R Z5333 u90 90),Z1110,Z1110⟩,⟨Z1873,Z6751,Z1873,Z1873⟩,⟨(R u117 Z2752 117),Z7122,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z440,Z4548,Z7782,Z440⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5544,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2041,Z6830,Z2041,Z2041⟩,⟨Z3071,(R Z7252 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4983,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u63 Z1566 63),Z6102,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u12 Z2260 12),Z6905,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3449,(R Z7400 u80 80),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4122 u84 84),Z7516,(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z5173 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1794,(R Z6638 u108 108),Z1794,Z1794⟩,⟨(R Z2634 u179 179),Z7054,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4308 u90 90),(R (R Z7693 u28 28) u108 108),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z5366 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,Z6772,Z1928,Z1928⟩,⟨(R u56 Z2831 56),Z7150,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u12 Z499 12),Z4655,Z7809,(R u12 Z499 12)⟩,⟨Z1378,Z5633,Z1378,Z1378⟩,⟨(R Z2081 u120 120),Z6848,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3204 126),Z7282,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z704 u80 80),Z5049,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1614,Z6182,Z1614,Z1614⟩,⟨Z2334,(R Z6932 u80 80),Z2334,Z2334⟩,⟨Z3524,(R (R Z7419 u80 80) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4161 u84 84),Z7559,(R u12 Z161 12)⟩,⟨Z1025,Z5233,Z1025,Z1025⟩,⟨Z1827,(R Z6716 u80 80),Z1827,Z1827⟩,⟨Z2658,(R Z7073 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z333 71),Z4383,(R Z7728 u108 108),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),Z5424,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1962,(R Z6791 u80 80),Z1962,Z1962⟩,⟨(R u57 Z2940 57),(R Z7184 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),(R Z4914 u84 84),Z7841,(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5781,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2151,Z6867,Z2151,Z2151⟩,⟨Z3317,(R Z7310 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5077 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1657 u80 80),(R Z6362 u28 28),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u126 Z2393 126),(R Z6955 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3645,(R (R Z7446 u28 28) u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7474 u80 80),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z5108 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u50 Z1724 50),Z6466,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6993 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z266,Z4216,(R Z7595 u28 28),Z266⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5314 u90 90),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1854,(R Z6738 u28 28),Z1854,Z1854⟩,⟨(R u50 Z2682 50),Z7096,(R u50 Z2682 50),(R u50 Z2682 50)⟩⟩,⟨⟨(R u1 Z392 1),Z4485,(R (R Z7763 u28 28) u108 108),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z5509,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2010 71),Z6812,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7217 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z641,Z4953,Z641,Z641⟩,⟨(R u126 Z1535 126),Z6026,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6890,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3384,Z7372,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4079,Z7496,(R u1 Z39 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5138 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1764 u114 114),(R (R Z6554 u28 28) u108 108),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7031 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z294,(R Z4268 u90 90),(R Z7639 u108 108),Z294⟩,⟨Z1118,(R Z5341 u90 90),Z1118,Z1118⟩,⟨(R Z1895 u53 53),Z6756,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2761 117),(R Z7130 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u12 Z453 12),Z4564,(R Z7787 u108 108),(R u12 Z453 12)⟩,⟨Z1358,Z5564,Z1358,Z1358⟩,⟨Z2052,Z6834,Z2052,Z2052⟩,⟨Z3102,Z7259,Z3102,Z3102⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5000,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1582,Z6126,Z1582,Z1582⟩,⟨Z2295,Z6918,Z2295,Z2295⟩,⟨Z3475,(R Z7405 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4127 u84 84) u90 90),(R Z7522 u28 28),Z87⟩,⟨Z971,(R Z5194 u90 90),Z971,Z971⟩,⟨(R u107 Z1805 107),(R Z6658 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2643,Z7059,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z320 71),Z4332,Z7705,(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5375 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1946 u46 46) u166 166),Z6777,(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R u117 Z2863 117),(R Z7159 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u107 Z538 107),Z4702,Z7815,(R u107 Z538 107)⟩,⟨Z1386,Z5665,Z1386,Z1386⟩,⟨(R u57 Z2093 57),(R Z6852 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3208 126),(R Z7288 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5060 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z6226,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R Z2344 u125 125),(R (R Z6936 u28 28) u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3548,(R (R Z7424 u28 28) u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4171 u84 84),Z7564,(R Z189 u76 76)⟩,⟨(R Z1047 u53 53),Z5242,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1831,Z6720,Z1831,Z1831⟩,⟨Z2662,(R Z7077 u80 80),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z337 7),Z4404,(R (R Z7737 u28 28) u108 108),(R u7 Z337 7)⟩,⟨(R u56 Z1191 56),Z5433,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1971,Z6795,Z1971,Z1971⟩,⟨(R u57 Z2947 57),(R Z7193 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z603,Z4924,Z7846,Z603⟩,⟨Z1461,Z5954,Z1461,Z1461⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6872,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3322,(R Z7322 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5083 u84 84) u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u1 Z1666 1),Z6382,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2409 63),(R Z6961 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3661,(R (R Z7450 u28 28) u80 80),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36893 ok36893)
