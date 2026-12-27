import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s39558 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 7969849206241004863510) (lf 90117)) (node (lf 32438747504683) (lf 1008922871206674443) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564335817) (lf 109957874253876) (lf 14564335817) (lf 14564335817)) (node (lf 15638257831) (lf 1130514568150859812) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155211) (lf 3473761) (lf 7969876236634862157862) (lf 1155211)) (node (lf 11745452199) (lf 981890277923356696) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 1035927976699265078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909415) (lf 1130514570298343492) (lf 909415) (lf 909415))) (node (node (lf 12013707411) (lf 112159514787864) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 136351656640566) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510330671253) (lf 1035940071327170636) (lf 121510330671253) (lf 121510330671253)) (node (lf 974903) (lf 909828288926007304) (lf 974903) (lf 974903))) (node (node (lf 6375596059) (lf 105557411659787) (lf 6375596059) (lf 6375596059)) (node (lf 12953526449) (lf 1116987273641361452) (lf 12953526449) (lf 12953526449)) (node (lf 15101305045) (lf 1103478675124649996) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 8191120057635816423436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3506497) (lf 7674638252865355120666) (lf 1204363)) (node (lf 129205167055019) (lf 1053965465221333003) (lf 129205167055019) (lf 129205167055019)) (node (lf 50032947060803) (lf 1117012562409111604) (lf 50032947060803) (lf 50032947060803)) (node (lf 136904835915977) (lf 1103496269055787046) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13758734477) (lf 3539307) (lf 972878686393663536) (lf 13758734477)) (node (lf 97318457409680) (lf 1035944469373550616) (lf 97318457409680) (lf 97318457409680)) (node (lf 1827023) (lf 8043681241621995257920) (lf 1827023) (lf 1827023)) (node (lf 7449944113) (lf 1130534362313244752) (lf 7449944113) (lf 7449944113))) (node (node (lf 116558232961156) (lf 12483387450) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224218816401005428890) (lf 126456722931776) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826967) (lf 1053962166686482522) (lf 1826967) (lf 1826967)) (node (lf 136904835801273) (lf 8560199052099731406856) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1843345) (lf 954863185889493046) (lf 1843345) (lf 1843345)) (node (lf 14161633475) (lf 864785693166534700) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195727) (lf 1130500273425743892) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 7674728317161321299980) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 7010528450110397169700) (lf 4630814725)) (node (lf 11068532859376786243596) (lf 12482723864) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8043708269824413548682) (lf 8633913996089433210934) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407546245347) (lf 1103509463463952426) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1433745) (lf 3424633) (lf 909834889216999492) (lf 1433745)) (node (lf 837769598262853778) (lf 102266124582956) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085556881) (lf 8634085138372831739968) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 8781280757807751200776) (lf 974899) (lf 974899))) (node (node (lf 1261056275853262856) (lf 15435874315) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4228309023) (lf 128656551526476) (lf 4228309023) (lf 4228309023)) (node (lf 15101272277) (lf 1130480481410842632) (lf 15101272277) (lf 15101272277)) (node (lf 2105565) (lf 7010429357724455305228) (lf 2105565) (lf 2105565))) (node (node (lf 12013854883) (lf 981886982677020730) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853765) (lf 954857685714108460) (lf 117111478853765) (lf 117111478853765)) (node (lf 17248821471) (lf 1130500273559961622) (lf 17248821471) (lf 17248821471)) (node (lf 3522841) (lf 7674611227969055965204) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133852274697) (lf 3277145) (lf 1044936279626416164) (lf 40133852274697)) (node (lf 8707709976289488437388) (lf 94564711235608) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124497688531337228) (lf 8486421108292781178934) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315742797) (lf 1130534360165761072) (lf 7315742797) (lf 7315742797))) (node (node (lf 9731940489) (lf 3408255) (lf 7674755369545411149892) (lf 9731940489)) (node (lf 135802102669463) (lf 14227767348) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728707) (lf 9150593976835685220424) (lf 1728707) (lf 1728707)) (node (lf 2056371) (lf 6493992579054663139336) (lf 2056371) (lf 2056371))) (node (node (lf 8043618172539877081226) (lf 954857684640038923) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 136354475212896) (lf 175926223028272) (lf 175926223028272)) (node (lf 1558297154224209946) (lf 1103496267042521096) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17249018081) (lf 7674539165976971395084) (lf 17249018081) (lf 17249018081))) (node (node (lf 11544076420) (lf 981894675969933323) (lf 11544076420) (lf 11544076420)) (node (lf 1646665) (lf 981884780365135924) (lf 1646665) (lf 1646665)) (node (lf 15772442787) (lf 1130511268944838682) (lf 15772442787) (lf 15772442787)) (node (lf 3162411) (lf 8560262109091584475156) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 7969930271034297679894) (lf 155655)) (node (lf 58827831861283) (lf 1053958868151468043) (lf 58827831861283) (lf 58827831861283)) (node (lf 14564270217) (lf 112156897542196) (lf 14564270217) (lf 14564270217)) (node (lf 16040911015) (lf 1130525563267301412) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3391845) (lf 8560226090190170095654) (lf 1155085)) (node (lf 16040452263) (lf 1116998268757737496) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 9150639002936354357302) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994831) (lf 1103512763743715396) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161207443) (lf 123151744958475) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 119859250413626) (lf 32439015923739) (lf 32439015923739)) (node (lf 9003002017000365523092) (lf 9150639015030982262860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 1044936277747367944) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302683) (lf 116553870114827) (lf 1302683) (lf 1302683)) (node (lf 9445602264933595545776) (lf 8043600165833586163756) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1810645) (lf 1130507969470382092) (lf 1810645) (lf 1810645)) (node (lf 3260681) (lf 7453277316283856453644) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3227973) (lf 1044936278955327514) (lf 1597587)) (node (lf 8633913991695816810634) (lf 126453166162020) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99739700883462732043010058) (lf 1117015860944044084) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093896) (lf 1103509463195516966) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385041) (lf 3441009) (lf 7674728336952530599984) (lf 385041)) (node (lf 3691421747) (lf 1053962166686400536) (lf 3691421747) (lf 3691421747)) (node (lf 44535523156041) (lf 9150485886046581620800) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315529777) (lf 1103509466953613406) (lf 7315529777) (lf 7315529777))) (node (node (lf 10256524826167014998022) (lf 13422911560) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1548475) (lf 116561655005256) (lf 1548475) (lf 1548475)) (node (lf 53332287332425) (lf 1035951066443448416) (lf 53332287332425) (lf 53332287332425)) (node (lf 9187586568371679461560) (lf 8781587002582412951560) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2617548835) (lf 100064887078966) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 8265042159511796252716) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 936830094205911060) (lf 14967070879) (lf 14967070879)) (node (lf 3195157) (lf 8560226075896518934540) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 7010555471708161441828) (lf 13221568645)) (node (lf 95119232770189) (lf 14227767320) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478159274122) (lf 8265006136212335362102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 138001058758704) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695883) (lf 3539321) (lf 1044942878038360132) (lf 1695883)) (node (lf 1387172460461588500) (lf 116559775957036) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 941365585509941392) (lf 1116998268758032448) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13651122103079349665842) (lf 7674512142180183867400) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 50031738707987) (lf 16644137080) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691405471) (lf 14227898452) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711950553) (lf 1103472077786349576) (lf 16711950553) (lf 16711950553)) (node (lf 2007229) (lf 7969660049559096819724) (lf 2007229) (lf 2007229))) (node (node (lf 8338730055520019054755) (lf 1053944576715079738) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 981879283478380588) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17248821457) (lf 1130517865746268182) (lf 17248821457) (lf 17248821457)) (node (lf 3277083) (lf 936849887495585812) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205143286557491204) (lf 3473755) (lf 828755801064947750) (lf 9740205143286557491204)) (node (lf 4228259887) (lf 116553870114840) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082829) (lf 8265096208204882935862) (lf 114912724082829) (lf 114912724082829)) (node (lf 892973) (lf 138002669437008) (lf 892973) (lf 892973))) (node (node (lf 1187977) (lf 3539327) (lf 8191291225207982391364) (lf 1187977)) (node (lf 135802505322647) (lf 15435874356) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 8043735291414593568844) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 7969741112153366380552) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1810587) (lf 981879286095626284) (lf 1810587) (lf 1810587)) (node (lf 106115691421881) (lf 128658296356966) (lf 106115691421881) (lf 106115691421881)) (node (lf 122610245066955) (lf 1103509461182251016) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 828752500785184780) (lf 3187075) (lf 3187075))) (node (node (lf 10847144907794593103878) (lf 954875276826345483) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 1053942375476805684) (lf 48933166948361) (lf 48933166948361)) (node (lf 107598678076773038304280612) (lf 1130522264061280282) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 6493992586751244533782) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 8560262110191096102934) (lf 286739)) (node (lf 90068884532267569981440010) (lf 1117009265149542484) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119310502109321) (lf 1008922871206674484) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274597) (lf 1103475378334548006) (lf 7047274597) (lf 7047274597))) (node (node (lf 9887797105876965343236) (lf 3539301) (lf 7969786166841337839658) (lf 9887797105876965343236)) (node (lf 4362477615) (lf 109957874253848) (lf 4362477615) (lf 4362477615)) (node (lf 7449862223) (lf 8043681238323460374586) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 1130525565817438282) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1220629) (lf 128649974185995) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 128655343566906) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1827033) (lf 1008922871475208276) (lf 1827033) (lf 1827033)) (node (lf 2039929) (lf 7969849198544423469064) (lf 2039929) (lf 2039929))) (node (node (lf 10671579287) (lf 9328951348) (lf 10671579287) (lf 10671579287)) (node (lf 6644392003) (lf 7379535393577343860780) (lf 6644392003) (lf 6644392003)) (node (lf 6510338139) (lf 1103509461450686476) (lf 6510338139) (lf 6510338139)) (node (lf 3195149) (lf 909828289194442764) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3424585) (lf 8560172040397571784730) (lf 872488965)) (node (lf 26941055131685) (lf 136348770959460) (lf 26941055131685) (lf 26941055131685)) (node (lf 113813212455107) (lf 1117019159478976564) (lf 113813212455107) (lf 113813212455107)) (node (lf 59930565173323) (lf 1103478677137915946) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 385035) (lf 3539313) (lf 8560226095687728234544) (lf 385035)) (node (lf 3959873587) (lf 1117015860944044056) (lf 3959873587) (lf 3959873587)) (node (lf 6510223433) (lf 9150503900445091135552) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260282928) (lf 1130534363923857512) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12282159251) (lf 14227767307) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 126457259802696) (lf 1564735) (lf 1564735)) (node (lf 48933972287513) (lf 9150639026026098540640) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056379) (lf 8781695088973470040072) (lf 2056379) (lf 2056379))) (node (node (lf 6644097059) (lf 864793387331960843) (lf 6644097059) (lf 6644097059)) (node (lf 55531042021381) (lf 7822338316140471222316) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401457315920) (lf 1103509461987557396) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162391) (lf 8781325800401094754324) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 7969786163542802956324) (lf 11074183301)) (node (lf 97318390243469) (lf 15435874328) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 8043681236124437119030) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234498250) (lf 1130514568956166192) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 927837191354318986) (lf 3391869) (lf 999913478834339920) (lf 927837191354318986)) (node (lf 11437512784544503578646) (lf 126455380754476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728595) (lf 7822338331533634011208) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 7231799291609604079624) (lf 2007251) (lf 2007251))) (node (node (lf 10404369013426299748362) (lf 819749693805658123) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105015911309471) (lf 123159932829786) (lf 105015911309471) (lf 105015911309471)) (node (lf 136904298930377) (lf 1103478674856214536) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445858999802391134396) (lf 6051207673089068548108) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 55528894275589) (lf 954868679756480523) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646787) (lf 8486511174787770613804) (lf 1646787) (lf 1646787)) (node (lf 7181475939) (lf 1130534358420930582) (lf 7181475939) (lf 7181475939)) (node (lf 3195173) (lf 7674728321559367811092) (lf 3195173) (lf 3195173)))) (node (node (node (lf 109960827576452) (lf 3211615) (lf 882806693175001126) (lf 109960827576452)) (node (lf 7449468971) (lf 128649974415384) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323589) (lf 8265123229802647207990) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 1130511271360757822) (lf 15906726093) (lf 15906726093))) (node (node (lf 1712273) (lf 1138712) (lf 8560289157077627813956) (lf 1712273)) (node (lf 9076626847213796245654) (lf 105565330604086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308436063486623812) (lf 8634031101774372962380) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958549) (lf 7969759126551875895304) (lf 958549) (lf 958549))) (node (node (lf 1810581) (lf 1053936877918584839) (lf 1810581) (lf 1810581)) (node (lf 12953575609) (lf 864785690750517292) (lf 12953575609) (lf 12953575609)) (node (lf 9224371956933029675162) (lf 1103463281961631756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 828753600296828940) (lf 3252619) (lf 3252619))) (node (node (lf 127005875298467) (lf 1008918473160097803) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874249) (lf 981890277923356724) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029942616103) (lf 1130534358689366042) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506477) (lf 6494019608349008805910) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7453223280784909303834) (lf 1138821)) (node (lf 129204227498147) (lf 1053962168901124186) (lf 129204227498147) (lf 129204227498147)) (node (lf 128107132035209) (lf 1117009263874179124) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032805) (lf 134702523793446) (lf 8121032805) (lf 8121032805))) (node (node (lf 112711552868493) (lf 3391851) (lf 7969876238833885413418) (lf 112711552868493)) (node (lf 106114751783085) (lf 1008918473160097816) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730831) (lf 8043699252721969889338) (lf 16040730831) (lf 16040730831)) (node (lf 7449976937) (lf 1130522267685158992) (lf 7449976937) (lf 7449976937))) (node (node (lf 46732801155093) (lf 11543863340) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 116561118134336) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827027) (lf 1117009263874310228) (lf 1827027) (lf 1827027)) (node (lf 1693419988130267224) (lf 8191237149027105013768) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14966841503) (lf 837769595577647158) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 9150422824656682041388) (lf 15235326147) (lf 15235326147)) (node (lf 6376087631) (lf 1103472078591655956) (lf 6376087631) (lf 6376087631)) (node (lf 3326221) (lf 1071957875780075532) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 8781587012478017601562) (lf 1409392645)) (node (lf 26941055082509) (lf 1117021359777448042) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 7527109351664846848054) (lf 129206375243971) (lf 129206375243971)) (node (lf 13355938164705535475786) (lf 1130514568553513002) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 647199) (lf 3506547) (lf 936853188446388286) (lf 647199)) (node (lf 12282388643) (lf 1053968763756265496) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 981890278594658368) (lf 123709085573325) (lf 123709085573325)) (node (lf 958563) (lf 6493884492663606050824) (lf 958563) (lf 958563))) (node (node (lf 48929945346069) (lf 15033171979) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592303) (lf 119860458373196) (lf 4362592303) (lf 4362592303)) (node (lf 66526963769369) (lf 9150639029324633423974) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056413) (lf 6124985642184786214924) (lf 2056413) (lf 2056413))) (node (node (lf 11476967587) (lf 918836587893719098) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853827) (lf 8633995055385167888428) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025212113) (lf 1130488178931875862) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293463) (lf 7674584206371291693076) (lf 3293463) (lf 3293463)))) (node (node (node (lf 73735) (lf 3424597) (lf 855785095276511268) (lf 73735)) (node (lf 8707709976289488486564) (lf 900814488306286616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531386436) (lf 9150485880549023481910) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224444022773874507946) (lf 1130522265537675312) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5435957261) (lf 3506557) (lf 1071975470918910040) (lf 5435957261)) (node (lf 105015777091751) (lf 12482723892) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 9150539933640156676168) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 7453178234893030866952) (lf 2023635) (lf 2023635))) (node (node (lf 12550627475) (lf 837764098019508268) (lf 12550627475) (lf 12550627475)) (node (lf 864796144299262110) (lf 136354072559706) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 52232909840411) (lf 1130507969201946632) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014640652382) (lf 7453160222693544607756) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11544076450) (lf 1053947873035026443) (lf 11544076450) (lf 11544076450)) (node (lf 1695939) (lf 1116987273641754668) (lf 1695939) (lf 1695939)) (node (lf 15772475619) (lf 1130496975293464602) (lf 15772475619) (lf 15772475619)) (node (lf 3211559) (lf 7969930269934786052116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 106507) (lf 3342687) (lf 999900283486847014) (lf 106507)) (node (lf 11879702699) (lf 1053942375476805656) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132676) (lf 9150566945342316298294) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1130525565012131902) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 100064886702104) (lf 8560289163674697580624) (lf 1812111379)) (node (lf 12886417590) (lf 123157516910646) (lf 12886417590) (lf 12886417590)) (node (lf 12544308436063486509076) (lf 9150566957436944203852) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 991351) (lf 7969786148149640167432) (lf 991351) (lf 991351))) (node (node (lf 990895282450497676) (lf 1116987274916986924) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 17248559295) (lf 981879282806980652) (lf 17248559295) (lf 17248559295)) (node (lf 15101305051) (lf 1103472078054785036) (lf 15101305051) (lf 15101305051)) (node (lf 3326211) (lf 828755799320117260) (lf 3326211) (lf 3326211))) (node (node (lf 126456052375714) (lf 1053954470104891403) (lf 126456052375714) (lf 126456052375714)) (node (lf 14027399365) (lf 1116998268757737524) (lf 14027399365) (lf 14027399365)) (node (lf 128108608643239) (lf 134702523777060) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244337) (lf 855785094336987158) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 7674728322658879438870) (lf 155653)) (node (lf 32438613270563) (lf 1008922874092453972) (lf 32438613270563) (lf 32438613270563)) (node (lf 15638077641) (lf 1053952271081603124) (lf 15638077641) (lf 15638077641)) (node (lf 16040911075) (lf 1103496268921569316) (lf 16040911075) (lf 16040911075))) (node (node (lf 1269899) (lf 3490145) (lf 7969903258232626429990) (lf 1269899)) (node (lf 12819226795) (lf 1008911876090232856) (lf 12819226795) (lf 12819226795)) (node (lf 8707854109071898083468) (lf 1053942375477182518) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909391) (lf 1103496271069052996) (lf 909391) (lf 909391))) (node (node (lf 14161191059) (lf 116557561364504) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 105565599039546) (lf 16644571321) (lf 16644571321)) (node (lf 9003002018649834406084) (lf 1053954470105088076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798647) (lf 936849886690279432) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112407) (lf 105562444922932) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695665) (lf 7084369473998944649260) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305037) (lf 1130500272888872972) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 8781415867995595816972) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3522881) (lf 882806692369694746) (lf 1335435)) (node (lf 129205167022243) (lf 1053965467436007520) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979623499) (lf 123152013983796) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355080093896) (lf 1130517866820010022) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7527046280383705464964) (lf 3285391) (lf 1044936280431722544) (lf 7527046280383705464964)) (node (lf 105564995960976) (lf 1117009263874179096) (lf 105564995960976) (lf 105564995960976)) (node (lf 1958095) (lf 900825485301841984) (lf 1958095) (lf 1958095)) (node (lf 7449747505) (lf 1130525566756962392) (lf 7449747505) (lf 7449747505))) (node (node (lf 1237015) (lf 12885426187) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 128655746220096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023575) (lf 1117012562409193562) (lf 2023575) (lf 2023575)) (node (lf 9445854497302812360920) (lf 7969930263337716285448) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1843393) (lf 981884783653765174) (lf 1843393) (lf 1843393)) (node (lf 15235375299) (lf 8633941012189639344172) (lf 15235375299) (lf 15235375299)) (node (lf 15101321423) (lf 134702523645972) (lf 15101321423) (lf 15101321423)) (node (lf 3293455) (lf 7969903243938975268876) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 7674611236765148987428) (lf 9463472261)) (node (lf 97318390292645) (lf 12885426200) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 9150422830154240180278) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407546245291) (lf 1130531061228175402) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695889) (lf 3449251) (lf 936856486981271620) (lf 1695889)) (node (lf 1387172460461703204) (lf 105564659515436) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709085524113) (lf 9150593972437638709312) (lf 123709085524113) (lf 123709085524113)) (node (lf 811091) (lf 6272559592575707807752) (lf 811091) (lf 811091))) (node (node (lf 1261056275853246472) (lf 15436177510) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 96111964126363120197550110) (lf 136353133035596) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14564368585) (lf 1130484879457419272) (lf 14564368585) (lf 14564368585)) (node (lf 2105533) (lf 7231790286609372577804) (lf 2105533) (lf 2105533))) (node (node (lf 15235080355) (lf 1008908580441292858) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 8634031084182186917932) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305041) (lf 138001058545686) (lf 15101305041) (lf 15101305041)) (node (lf 3162395) (lf 7969759133148945661972) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9739988966106397196292) (lf 3359067) (lf 7674728330355460833316) (lf 9739988966106397196292)) (node (lf 1433647) (lf 1053936877918584856) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 8633995060882726027318) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742765) (lf 138001461477438) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187981) (lf 3441023) (lf 7969903274725300846660) (lf 1187981)) (node (lf 105015642841255) (lf 14630469684) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 1117002666804543560) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 828752500516749320) (lf 1859795) (lf 1859795))) (node (node (lf 1269909) (lf 954857688331354156) (lf 1269909) (lf 1269909)) (node (lf 21475369022) (lf 15435874404) (lf 21475369022) (lf 21475369022)) (node (lf 1558295504352788506) (lf 1130517864806744072) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17249018049) (lf 8191048000041778364428) (lf 17249018049) (lf 17249018049))) (node (node (lf 1368103) (lf 109957874253835) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 1008906378532012084) (lf 48933703852101) (lf 48933703852101)) (node (lf 1053968771877191842) (lf 909811794976522266) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3195179) (lf 8781623037976501747732) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548871) (lf 3359035) (lf 8191291199919214952470) (lf 548871)) (node (lf 90067113590792198824411146) (lf 1053958870366240852) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638012041) (lf 1053954470104891444) (lf 15638012041) (lf 15638012041)) (node (lf 16577781927) (lf 1103509463061299236) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 3424613) (lf 828759099868315690) (lf 42334217707533)) (node (lf 16040583343) (lf 918844280247222296) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 8043645209526441345082) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 1130534361507938372) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013756563) (lf 123154631229464) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629418) (lf 123157785346106) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9003002018649834291348) (lf 8265123246295321624660) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023655) (lf 1071957875511640072) (lf 2023655) (lf 2023655))) (node (node (lf 1302679) (lf 119852807651339) (lf 1302679) (lf 1302679)) (node (lf 1597507) (lf 819749696892747820) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 1130514566540247052) (lf 1810637) (lf 1810637)) (node (lf 3293449) (lf 7674638245168773726220) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3260741) (lf 7674701303260138422298) (lf 1597603)) (node (lf 8633913990596238000266) (lf 128649974808587) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291179273090748661770) (lf 126450683117620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093896) (lf 1130531060959739942) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647185) (lf 3457393) (lf 7969876242132420296752) (lf 647185)) (node (lf 3959857203) (lf 1117012562409111576) (lf 3959857203) (lf 3959857203)) (node (lf 53331750395977) (lf 8043699256020504772672) (lf 53331750395977) (lf 53331750395977)) (node (lf 7047094321) (lf 1130531064717836382) (lf 7047094321) (lf 7047094321))) (node (node (lf 10256632912558071889926) (lf 13690830855) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953559213) (lf 119860189937736) (lf 12953559213) (lf 12953559213)) (node (lf 66526963769429) (lf 1053965465221365856) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854496202495295672) (lf 8560262102494514708488) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 2885984291) (lf 1053942375476805643) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 900814490185564204) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926708908190) (lf 1103496267847827476) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227925) (lf 6272568606372032331796) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 7231916400593078714404) (lf 10000375941)) (node (lf 130303739125925) (lf 14630469656) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 864791190724673590) (lf 1679437) (lf 1679437)) (node (lf 131407411962027) (lf 1130507971886301232) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433759) (lf 3187075) (lf 972888582535184458) (lf 1433759)) (node (lf 1499191) (lf 119858310889516) (lf 1499191) (lf 1499191)) (node (lf 1008921229322190992) (lf 8634112159970596012096) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023669) (lf 6272568599774962565128) (lf 2023669) (lf 2023669))) (node (node (lf 10404224882845061103626) (lf 94561490010119) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691372719) (lf 126458065109076) (lf 106115691372719) (lf 106115691372719)) (node (lf 16711885001) (lf 1130493675550572552) (lf 16711885001) (lf 16711885001)) (node (lf 1941725) (lf 8191020978444014092300) (lf 1941725) (lf 1941725))) (node (node (lf 1351717) (lf 1116994970222805003) (lf 1351717) (lf 1351717)) (node (lf 954873085387358340) (lf 8634058105779951190060) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9445746397716005191888) (lf 1130522263792844822) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293467) (lf 1044936278552674324) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205143287027277830) (lf 3490139) (lf 828759099599880230) (lf 9740205143287027277830)) (node (lf 7449485359) (lf 119852807651352) (lf 7449485359) (lf 7449485359)) (node (lf 130305886871749) (lf 954863183272247350) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693645) (lf 138003608961118) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456905) (lf 136348770959367) (lf 8560226106682844512324) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 15704342580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972369429) (lf 8265096220299510841420) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 6494019600652427411464) (lf 2007157) (lf 2007157))) (node (node (lf 10403094669) (lf 1008900880973791243) (lf 10403094669) (lf 10403094669)) (node (lf 106115691421873) (lf 136354877866086) (lf 106115691421873) (lf 106115691421873)) (node (lf 122610245001371) (lf 1130531058946473992) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 7010501415318493364236) (lf 3195139) (lf 3195139))) (node (node (lf 10847144912193109417990) (lf 954875280517398604) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259970569) (lf 1116992771199516724) (lf 57729259970569) (lf 57729259970569)) (node (lf 107598678076771388835266596) (lf 1130525562596212762) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391789) (lf 7674584207470803320854) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 8781623039076013375510) (lf 548883)) (node (lf 102816082665643) (lf 1008926169741606923) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595131529) (lf 116554944118836) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755045) (lf 1130496976098770982) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 3408231) (lf 909828291207708714) (lf 81000834017446539126980612)) (node (lf 4362477613) (lf 1053952271081603096) (lf 4362477613) (lf 4362477613)) (node (lf 14027448523) (lf 900822186766958650) (lf 14027448523) (lf 14027448523)) (node (lf 131407344681134) (lf 1103509465611436106) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 46730922074131) (lf 128652189450264) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015911276715) (lf 136351925076026) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967054487) (lf 9150593983432754987092) (lf 14967054487) (lf 14967054487)) (node (lf 13872496543863466164312) (lf 7453367386077380771848) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12819095707) (lf 136347495333899) (lf 12819095707) (lf 12819095707)) (node (lf 1614019) (lf 7527109346167288709164) (lf 1614019) (lf 1614019)) (node (lf 53332690034719) (lf 1103512759985618956) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244301) (lf 936849886958714892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 7674755346455666966554) (lf 1409359877)) (node (lf 26941055131661) (lf 1053968765970890854) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416455883) (lf 1117021358502264884) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076801099) (lf 1130500274902138922) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647179) (lf 3359091) (lf 8560262124484747264048) (lf 647179)) (node (lf 3691405347) (lf 126450683117592) (lf 3691405347) (lf 3691405347)) (node (lf 53331750363153) (lf 8043735284817523802176) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657385142991847472) (lf 5460866824533992112136) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 12282224791) (lf 14228217940) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 128656283091016) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426865689) (lf 1053968763756265572) (lf 66526426865689) (lf 66526426865689)) (node (lf 25502318700) (lf 5534689831825006821388) (lf 25502318700) (lf 25502318700))) (node (node (lf 3422904355) (lf 864793392365174842) (lf 3422904355) (lf 3422904355)) (node (lf 97926090784102505085681668) (lf 8043699245025388494892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556818520) (lf 1130531059751780372) (lf 193520556818520) (lf 193520556818520)) (node (lf 3211543) (lf 7453178241490100633620) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 8191147092427720228900) (lf 13221666949)) (node (lf 130304007577765) (lf 15704342552) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 8265042165009354391606) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234498218) (lf 936845487368699952) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1187857) (lf 3416479) (lf 1044949475108126800) (lf 1187857)) (node (lf 105015777091763) (lf 128654404042796) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107603027) (lf 9150503904843137646664) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 8559964864919107715080) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 819749699509993516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7084410014100092207262) (lf 14630551642) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1117015867454554312) (lf 1130500272620437512) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 7986864223) (lf 6272568601973985820684) (lf 7986864223) (lf 7986864223))) (node (node (lf 10773132750418740527108) (lf 981890277923356683) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1695945) (lf 8634085127377715462188) (lf 1695945) (lf 1695945)) (node (lf 6778806339) (lf 1130493676758532122) (lf 6778806339) (lf 6778806339)) (node (lf 3227941) (lf 8560172037099036901396) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13422952585) (lf 3277151) (lf 909828290939273254) (lf 13422952585)) (node (lf 4228243495) (lf 837769590141796376) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 981884781036519478) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 1130514569895690302) (lf 15906726061) (lf 15906726061))) (node (node (lf 14027202705) (lf 94560952975371) (lf 8560226109981379395658) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 109963377180726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308436063486623764) (lf 9150539935839179931724) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958517) (lf 828759097586614280) (lf 958517) (lf 958517))) (node (node (lf 1548429) (lf 1053936877918584843) (lf 1548429) (lf 1548429)) (node (lf 141300197744825) (lf 900814488306352172) (lf 141300197744825) (lf 141300197744825)) (node (lf 9224371956933029609626) (lf 1130484879725854732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260675) (lf 7453232280287582666764) (lf 3260675) (lf 3260675))) (node (node (lf 127005875364007) (lf 1008918476045942860) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 105559827677236) (lf 57730333745161) (lf 57730333745161)) (node (lf 13208400242012188368994) (lf 1130496975964553252) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3522861) (lf 7674611229068567592982) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 828753601236353050) (lf 1204357)) (node (lf 129205167038635) (lf 1117012563684425818) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443753096) (lf 1008926169741606964) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047258185) (lf 138001058676774) (lf 7047258185) (lf 7047258185))) (node (node (lf 11610988677) (lf 3441003) (lf 8781559999676346351658) (lf 11610988677)) (node (lf 106114751766673) (lf 112156897542168) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695947) (lf 8043735281518988918842) (lf 1695947) (lf 1695947)) (node (lf 7449976913) (lf 1130525566220091472) (lf 7449976913) (lf 7449976913))) (node (node (lf 10182981044251920580612) (lf 425995) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029098) (lf 119859653066816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967005335) (lf 9150621005030519259220) (lf 14967005335) (lf 14967005335)) (node (lf 136905775456441) (lf 8781532959386884407304) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1581215) (lf 900819990360948790) (lf 1581215) (lf 1581215)) (node (lf 1663171) (lf 7379562415175108132908) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 1130494775867523092) (lf 6376087583) (lf 6376087583)) (node (lf 3162383) (lf 7453340366678639755276) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 828753601907441700) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 11543085080) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 129207314784459) (lf 8043618185729653817398) (lf 129207314784459) (lf 129207314784459)) (node (lf 13355938164705535475754) (lf 1130517867088445482) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 81605370723245044590002182) (lf 3252619) (lf 972881985465417790) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 1117021358502264856) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 8634058116775067467840) (lf 123709085573321) (lf 123709085573321)) (node (lf 958547) (lf 828739306377019400) (lf 958547) (lf 958547))) (node (node (lf 48929945346057) (lf 15033524320) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592287) (lf 123158993305676) (lf 4362592287) (lf 4362592287)) (node (lf 66526426767385) (lf 137998776573974) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056381) (lf 6272559594774731063308) (lf 2056381) (lf 2056381))) (node (node (lf 12013838499) (lf 954865381221548043) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 9150503889449974857772) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321433) (lf 1130493676490096662) (lf 15101321433) (lf 15101321433)) (node (lf 3326231) (lf 828753600833699860) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3473749) (lf 909828290805055524) (lf 188423)) (node (lf 8707655931444491223180) (lf 954857684640038936) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12248998395249496195084) (lf 8043699250522946633782) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941613) (lf 1130525564072607792) (lf 1941613) (lf 1941613))) (node (node (lf 3288473609) (lf 3539325) (lf 1071984267011932264) (lf 3288473609)) (node (lf 105015777091735) (lf 12885426228) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916739) (lf 8265123239698251857992) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 7674539163777948139528) (lf 2023603) (lf 2023603))) (node (node (lf 14698111123) (lf 864785690750451723) (lf 14698111123) (lf 14698111123)) (node (lf 864796144030826654) (lf 15033204832) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 50033349713947) (lf 1103489669972656136) (lf 50033349713947) (lf 50033349713947)) (node (lf 210014640652350) (lf 6272586616372495335436) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 94569074278532) (lf 918844280247222283) (lf 94569074278532) (lf 94569074278532)) (node (lf 1892547) (lf 9150638997438796218412) (lf 1892547) (lf 1892547)) (node (lf 15504007363) (lf 1130500273828397082) (lf 15504007363) (lf 15504007363)) (node (lf 3227943) (lf 8191291198819703324692) (lf 3227943) (lf 3227943)))) (node (node (node (lf 221195) (lf 3375457) (lf 1044936279760633894) (lf 221195)) (node (lf 11879702695) (lf 1116992771199516696) (lf 11879702695) (lf 11879702695)) (node (lf 8117504253868195217548) (lf 1008906378800791606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960551) (lf 1103509464806129726) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812127763) (lf 102258473893899) (lf 8781695128555888640080) (lf 1812127763)) (node (lf 136352328261814) (lf 12214632502) (lf 136352328261814) (lf 136352328261814)) (node (lf 117112149942421) (lf 1008918473428697164) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 8560081958509419560968) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302559) (lf 100059182432267) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 94564711301164) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832853205) (lf 1130493675819008012) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 7010528436916257636364) (lf 3449251) (lf 3449251))) (node (node (lf 126456052433063) (lf 1117004865827602443) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564270277) (lf 918844280247222324) (lf 14564270277) (lf 14564270277)) (node (lf 16040927463) (lf 138001058660388) (lf 16040927463) (lf 16040927463)) (node (lf 3309873) (lf 936849887629803542) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 8560172038198548529174) (lf 286725)) (node (lf 58827831877675) (lf 116554944118795) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399305) (lf 1117002666804314164) (lf 14027399305) (lf 14027399305)) (node (lf 15504007335) (lf 1130517866685792292) (lf 15504007335) (lf 15504007335))) (node (node (lf 1400971) (lf 3514795) (lf 8781559997477323096102) (lf 1400971)) (node (lf 16040452267) (lf 105559827677208) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 1116992771199893558) (lf 1695823) (lf 1695823)) (node (lf 7449960551) (lf 1103500669115629636) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403111059) (lf 119852807421963) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 109963645616186) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406036) (lf 1117004865827799116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 972878683709308936) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375596055) (lf 109955995041803) (lf 6375596055) (lf 6375596055)) (node (lf 17248559289) (lf 7379517379178834346028) (lf 17248559289) (lf 17248559289)) (node (lf 1843421) (lf 134702523580428) (lf 1843421) (lf 1843421)) (node (lf 3211529) (lf 828759097855049740) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3547567) (lf 909828290133966874) (lf 1597579)) (node (lf 6862972516324592599178) (lf 1117015860944044043) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979639883) (lf 1035951066443415604) (lf 58829979639883) (lf 58829979639883)) (node (lf 16644907238) (lf 1130522264866586662) (lf 16644907238) (lf 16644907238))) (node (node (lf 139275) (lf 3375473) (lf 1071957878195994672) (lf 139275)) (node (lf 105564995944592) (lf 1008926169741606936) (lf 105564995944592) (lf 105564995944592)) (node (lf 16040845519) (lf 8486403099391829803072) (lf 16040845519) (lf 16040845519)) (node (lf 7315726417) (lf 1103509466550960216) (lf 7315726417) (lf 7315726417))) (node (node (lf 30238650343447) (lf 13422362631) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559227) (lf 136352327729216) (lf 12953559227) (lf 12953559227)) (node (lf 1108007568621060246) (lf 9150621008329054142554) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 9445854497302812360888) (lf 8191291192222633558024) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 123158188507280) (lf 1008906378532012043) (lf 123158188507280) (lf 123158188507280)) (node (lf 1613893) (lf 9150449846254446313516) (lf 1613893) (lf 1613893)) (node (lf 15101321375) (lf 1130507970007253012) (lf 15101321375) (lf 15101321375)) (node (lf 3326223) (lf 8191264172823892541452) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 7969759141945038684196) (lf 10000343173)) (node (lf 97318390292621) (lf 13422362648) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478226456714) (lf 7527136373262611120182) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130307900334251) (lf 1130534359763107882) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1302667) (lf 3473785) (lf 972885284000301124) (lf 1302667)) (node (lf 1387172460461703188) (lf 109962706092076) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008921229322191048) (lf 1035933474257403968) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 811059) (lf 828743704423596040) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 15704612970) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 119860995244116) (lf 106115691405495) (lf 106115691405495)) (node (lf 16711885013) (lf 1130485978969063432) (lf 16711885013) (lf 16711885013)) (node (lf 2007277) (lf 7453151215494289850380) (lf 2007277) (lf 2007277))) (node (node (lf 12013887651) (lf 102263910334522) (lf 12013887651) (lf 12013887651)) (node (lf 954875284611965122) (lf 9150539918246993887276) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15101272273) (lf 1130507970141470742) (lf 15101272273) (lf 15101272273)) (node (lf 3195163) (lf 7674638249566820237332) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79791760533807327459983364) (lf 3391835) (lf 7969930278730879074340) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 1116987273641295896) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301387) (lf 9150503894947532996662) (lf 121510062301387) (lf 121510062301387)) (node (lf 893029) (lf 134703329247300) (lf 893029) (lf 893029))) (node (node (lf 11879456909) (lf 3473791) (lf 8560199085085080240196) (lf 11879456909)) (node (lf 105015642841239) (lf 15033172020) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569923) (lf 8634112164368642523208) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 828753600028393480) (lf 1859763) (lf 1859763))) (node (node (lf 1269901) (lf 981879282806915079) (lf 1269901) (lf 1269901)) (node (lf 175926223028272) (lf 15704342628) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610379350219) (lf 1130522262853320712) (lf 122610379350219) (lf 122610379350219)) (node (lf 17248821441) (lf 8781343810401557757964) (lf 17248821441) (lf 17248821441))) (node (node (lf 56628540203047) (lf 109960491728968) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 100062269456436) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731139018789) (lf 1130514567479771162) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244331) (lf 7453178242589612261398) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 8560226081394077073430) (lf 155659)) (node (lf 90068884478223274941366282) (lf 1117009263874179079) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 1117004865827602484) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266394278) (lf 1103512761596231716) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 42334217674757) (lf 3457381) (lf 7010555475006696325162) (lf 42334217674757)) (node (lf 8781505959783715651750) (lf 954873077803057176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6375989323) (lf 8633941019886220738618) (lf 6375989323) (lf 6375989323)) (node (lf 131407344877774) (lf 1130517869235929162) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14161240211) (lf 6711083019) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629402) (lf 12483067962) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1777875) (lf 981901273710936148) (lf 1777875) (lf 1777875)) (node (lf 16577781943) (lf 7231979435594699227144) (lf 16577781943) (lf 16577781943))) (node (node (lf 1564831) (lf 123154631229492) (lf 1564831) (lf 1564831)) (node (lf 5033730115) (lf 8633895976193365557292) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 1130517865075179532) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 7969786150348663422988) (lf 3326217) (lf 3326217)))) (node (node (node (lf 873787397950750852) (lf 3342661) (lf 7969849208440028119066) (lf 873787397950750852)) (node (lf 8633913991695749628042) (lf 128652189450340) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291233317385855918090) (lf 128649974808628) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16644907208) (lf 1103512761730449446) (lf 16644907208) (lf 16644907208))) (node (node (lf 90119) (lf 3482023) (lf 8781560002974881234992) (lf 90119)) (node (lf 3557187619) (lf 123152013983768) (lf 3557187619) (lf 3557187619)) (node (lf 5436448841) (lf 918839883811356736) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260479568) (lf 1130534363252768862) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10256632915856673923078) (lf 13690830859) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1581245) (lf 123158724870216) (lf 1581245) (lf 1581245)) (node (lf 53332287332377) (lf 1117015860944076896) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056427) (lf 8781623031379431981064) (lf 2056427) (lf 2056427))) (node (node (lf 2886000675) (lf 1053942377691824182) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 8633977040986658373676) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 1130517865612050452) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 7010438369321756573716) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 7453277329477995986980) (lf 11074117765)) (node (lf 130303739125901) (lf 15033171992) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921925) (lf 8633941017687197483062) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411765419) (lf 1103489672657010736) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695903) (lf 3219847) (lf 1044946176573243466) (lf 1695903)) (node (lf 34638307581975) (lf 123156845821996) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322158224) (lf 9150620994035402981440) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056437) (lf 828744803935240200) (lf 2056437) (lf 2056437))) (node (node (lf 10404368998033136959498) (lf 94561490010123) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691372703) (lf 128657088397396) (lf 106115691372703) (lf 106115691372703)) (node (lf 136904298930389) (lf 1130494775062216712) (lf 136904298930389) (lf 136904298930389)) (node (lf 1941693) (lf 8559955859918876213260) (lf 1941693) (lf 1941693))) (node (node (lf 55528894275619) (lf 1116994971498381370) (lf 55528894275619) (lf 55528894275619)) (node (lf 954875284410613892) (lf 9150566939844758159404) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859683) (lf 1130525562327777302) (lf 1859683) (lf 1859683)) (node (lf 3326235) (lf 7674701299961603538964) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9664798852) (lf 3539291) (lf 7674638259462424887334) (lf 9664798852)) (node (lf 3154468903) (lf 123151745187864) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 8634031089679745056822) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 134705745166440) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940553) (lf 196615) (lf 8781587035567761784900) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 16643981364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 46734814781461) (lf 954875277900152908) (lf 46734814781461) (lf 46734814781461)) (node (lf 991349) (lf 828755799051681800) (lf 991349) (lf 991349))) (node (node (lf 1220749) (lf 1008900883859898412) (lf 1220749) (lf 1220749)) (node (lf 12953575613) (lf 136355146301546) (lf 12953575613) (lf 12953575613)) (node (lf 120410684874907) (lf 1103512759717183496) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 7674584201973245181964) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952352403462) (lf 981896874993221643) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 900825483422728244) (lf 57730333810761) (lf 57730333810761)) (node (lf 107598678076773038304034852) (lf 1103509462390210586) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440941) (lf 828753600967917590) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548899) (lf 3522875) (lf 6493992588950267789338) (lf 548899)) (node (lf 129204361732267) (lf 1008926172627337306) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107668971721) (lf 1035944469373550644) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121032807) (lf 1103478676869480486) (lf 8121032807) (lf 8121032807))) (node (node (lf 11611021453) (lf 3457383) (lf 1044936280029069354) (lf 11611021453)) (node (lf 4362477585) (lf 1117002666804314136) (lf 4362477585) (lf 4362477585)) (node (lf 1712335) (lf 9150485882748046737466) (lf 1712335) (lf 1712335)) (node (lf 131407076245678) (lf 1130531063375659082) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801122323) (lf 11543085063) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911276699) (lf 109964048269376) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023641) (lf 1035944469373681748) (lf 2023641) (lf 2023641)) (node (lf 1693419988264583272) (lf 7674728314962298044424) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14966579355) (lf 136348770959412) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 8043618180232095678508) (lf 13624713411) (lf 13624713411)) (node (lf 6510338127) (lf 1130534357749841932) (lf 6510338127) (lf 6510338127)) (node (lf 3260685) (lf 972878683977744396) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3490121) (lf 7969930273233320935450) (lf 2483101701)) (node (lf 24741897609229) (lf 1117019160754192486) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509478091) (lf 7084387493895012302902) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 138001058709546) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253959) (lf 3391859) (lf 8781623053369664536624) (lf 253959)) (node (lf 3691405331) (lf 128649974808600) (lf 3691405331) (lf 3691405331)) (node (lf 101553310987325458780586000) (lf 954868680830386240) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657384043480219696) (lf 6051162634893771505672) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 100066162565266) (lf 14630469643) (lf 100066162565266) (lf 100066162565266)) (node (lf 4362592315) (lf 136352864600136) (lf 4362592315) (lf 4362592315)) (node (lf 66526963769417) (lf 1117019159478976612) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105595) (lf 5682263784414951669772) (lf 2105595) (lf 2105595))) (node (node (lf 6644129827) (lf 900822184887795723) (lf 6644129827) (lf 6644129827)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556818512) (lf 1103512760522489876) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227927) (lf 6272631656766815633428) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 8560081973902582349860) (lf 13221798021)) (node (lf 130303739076749) (lf 16643981336) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 900819987743703094) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1103496269726875696) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 3441021) (lf 1071971072872398928) (lf 1140957193)) (node (lf 101717107957927) (lf 136350985551916) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933395) (lf 8265096218100487585864) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 828747002958528520) (lf 2056439) (lf 2056439))) (node (node (lf 12550660251) (lf 837764092583575559) (lf 12550660251) (lf 12550660251)) (node (lf 864796144299327662) (lf 126458467762266) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1794139) (lf 134702523547656) (lf 1794139) (lf 1794139)) (node (lf 7986864191) (lf 6493929530858903093260) (lf 7986864191) (lf 7986864191))) (node (node (lf 10773348923200854310916) (lf 1008911876090232843) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503843529) (lf 9150593961442522431532) (lf 15503843529) (lf 15503843529)) (node (lf 6778806307) (lf 1130494776270176282) (lf 6778806307) (lf 6778806307)) (node (lf 3309861) (lf 7674755343157132083220) (lf 3309861) (lf 3309861)))) (node (node (node (lf 109960827576452) (lf 3293535) (lf 936849888703545382) (lf 109960827576452)) (node (lf 7449468967) (lf 981884780365135896) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 8486484158687564480566) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 1130517868430622782) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 94567328481304) (lf 8560262142076933308496) (lf 1204243)) (node (lf 9076653868811560468630) (lf 112162400469046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974708232082422267924) (lf 8265123241897275113548) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2040053) (lf 7231916385199915925512) (lf 2040053) (lf 2040053))) (node (node (lf 1810573) (lf 1053936880133685292) (lf 1810573) (lf 1810573)) (node (lf 12953575601) (lf 918828887084269612) (lf 12953575601) (lf 12953575601)) (node (lf 9224362949183415074970) (lf 1130485979237498892) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3285391) (lf 7674593209172499939340) (lf 3285391) (lf 3285391))) (node (node (lf 100067236438178) (lf 112156897542155) (lf 100067236438178) (lf 100067236438178)) (node (lf 12101532535098593321028) (lf 1035933474257109044) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 108203214782563847118798886) (lf 1103478676735262756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178801) (lf 7969759134248457289750) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 7453232287984164061210) (lf 1335429)) (node (lf 102816082649251) (lf 123152013983755) (lf 102816082649251) (lf 102816082649251)) (node (lf 1663051) (lf 119853479051316) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 1130507971215212582) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13758472325) (lf 3457387) (lf 7969930282029413957674) (lf 13758472325)) (node (lf 864788446912544912) (lf 1008922871206674456) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966972619) (lf 954865382295502906) (lf 14966972619) (lf 14966972619)) (node (lf 7449976881) (lf 1103509466014089296) (lf 7449976881) (lf 7449976881))) (node (node (lf 14295408787) (lf 1138740) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150620029082) (lf 123158187999296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728663) (lf 9150639019429028773972) (lf 1728663) (lf 1728663)) (node (lf 141303956185273) (lf 7674755336560062316552) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1843359) (lf 918834384642424843) (lf 1843359) (lf 1843359)) (node (lf 1728707) (lf 7822284272944942678060) (lf 1728707) (lf 1728707)) (node (lf 12913153249393756454942) (lf 1130496974890811412) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211535) (lf 7969849200743446724620) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 7674593222366639472676) (lf 4630618117)) (node (lf 11068532859376786292748) (lf 426008) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 129207314800843) (lf 8264979114614571089974) (lf 129207314800843) (lf 129207314800843)) (node (lf 13355938164705535279146) (lf 1130522265135022122) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1187979) (lf 3375481) (lf 999903583229689918) (lf 1187979)) (node (lf 12550824099) (lf 11543150636) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 9150566950839874437184) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 7453115184498247565320) (lf 974947) (lf 974947))) (node (node (lf 48929945329673) (lf 819211) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228341815) (lf 13691027532) (lf 4228341815) (lf 4228341815)) (node (lf 12691792317210304249880) (lf 138001460928574) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2105589) (lf 6493920523659648335884) (lf 2105589) (lf 2105589))) (node (node (lf 15235063971) (lf 954865384912748602) (lf 15235063971) (lf 15235063971)) (node (lf 117111747322053) (lf 8043735273822407524396) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490641) (lf 1130494776001740822) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408153) (lf 7674593213570546450452) (lf 3408153) (lf 3408153)))) (node (node (node (lf 319495) (lf 3490133) (lf 936849888569327652) (lf 319495)) (node (lf 8707709976289488486540) (lf 981879282806915096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124497688531386380) (lf 8265060179407863906358) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893035) (lf 1103509463866605616) (lf 893035) (lf 893035))) (node (node (lf 5435957257) (lf 3359103) (lf 7969876249829001691198) (lf 5435957257)) (node (lf 101717107859607) (lf 13422362676) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 981894676641169480) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 8559982879317617229832) (lf 2056419) (lf 2056419))) (node (node (lf 14698373275) (lf 864785695783780396) (lf 14698373275) (lf 14698373275)) (node (lf 860289795624386718) (lf 126458870415456) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1558297154224275530) (lf 1130511267736879112) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 210014640521278) (lf 7010456379322219577356) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11074289796) (lf 918844284475113544) (lf 11074289796) (lf 11074289796)) (node (lf 1892559) (lf 900819985864507444) (lf 1892559) (lf 1892559)) (node (lf 15504007331) (lf 138001058578458) (lf 15504007331) (lf 15504007331)) (node (lf 3260711) (lf 8560226080294565445652) (lf 3260711) (lf 3260711)))) (node (node (node (lf 352267) (lf 3408225) (lf 1071957877524906022) (lf 352267)) (node (lf 12819243183) (lf 102261292744728) (lf 12819243183) (lf 12819243183)) (node (lf 8707800064226900869260) (lf 8634085132875273601078) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909419) (lf 1130531062570352702) (lf 909419) (lf 909419))) (node (node (lf 10134659219) (lf 102263909990424) (lf 8781695132953935151192) (lf 10134659219)) (node (lf 136352328261814) (lf 126456051843126) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510599237781) (lf 8634085144969901506636) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147447) (lf 855785093397463048) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595991) (lf 100064886702132) (lf 2080595991) (lf 2080595991)) (node (lf 12953559225) (lf 1035922479140732972) (lf 12953559225) (lf 12953559225)) (node (lf 14832853197) (lf 1130494775330652172) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 7453250294686092181516) (lf 3482023) (lf 3482023))) (node (node (lf 1035927981531652258) (lf 1117004867103031372) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638012101) (lf 954873077803057204) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777063) (lf 1130507971080994852) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375413) (lf 1044936278686892054) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 7969903249436533407766) (lf 548869)) (node (lf 58827831894059) (lf 116557561495636) (lf 58827831894059) (lf 58827831894059)) (node (lf 15638143177) (lf 1008918473160097844) (lf 15638143177) (lf 15638143177)) (node (lf 16577847527) (lf 1103500666968145956) (lf 16577847527) (lf 16577847527))) (node (node (lf 1663115) (lf 3375461) (lf 7969930279830390702118) (lf 1663115)) (node (lf 12819226791) (lf 1053947873035026456) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 8634112154473037873206) (lf 5436465227) (lf 5436465227)) (node (lf 7449960527) (lf 1103509465208782916) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013723795) (lf 119856096296984) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 116560715481146) (lf 34638576050203) (lf 34638576050203)) (node (lf 9002984002601856041108) (lf 9150621000632472748108) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2040055) (lf 999900281473581064) (lf 2040055) (lf 2040055))) (node (node (lf 6375858207) (lf 112155286732811) (lf 6375858207) (lf 6375858207)) (node (lf 17248559281) (lf 7822239236948668891180) (lf 17248559281) (lf 17248559281)) (node (lf 14832804045) (lf 138001058463756) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 7010555458514021908492) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3195205) (lf 936849887898239002) (lf 1335443)) (node (lf 8633859947400709554314) (lf 1117015862219309152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979607107) (lf 1053965465221333044) (lf 58829979607107) (lf 58829979607107)) (node (lf 15638249672) (lf 1130525563401519142) (lf 15638249672) (lf 15638249672))) (node (node (lf 253969) (lf 3408241) (lf 7674701315354766327856) (lf 253969)) (node (lf 1466419) (lf 119853479051288) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 8633977051981774651456) (lf 1712209) (lf 1712209)) (node (lf 7315726385) (lf 1130534362850115672) (lf 7315726385) (lf 7315726385))) (node (node (lf 84022336846697872777953286) (lf 13422362635) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107373) (lf 112163608428616) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 9150639022727563657306) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 8560226073697495678984) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1335331) (lf 1008906381418037302) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 8043681230626878980140) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070927) (lf 1130514567077117972) (lf 14967070927) (lf 14967070927)) (node (lf 3178773) (lf 8781559983183671934988) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 828759099465662500) (lf 11074084997)) (node (lf 130304007577771) (lf 13690830872) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634058123378647646346) (lf 8043645207327418089526) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130307900137643) (lf 134702523875376) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433739) (lf 3506553) (lf 999906881764573252) (lf 1433739)) (node (lf 11363716796102272647188) (lf 112161729380396) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8265082710607389065360) (lf 1053947873035321408) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 679987) (lf 7010429355525432049672) (lf 679987) (lf 679987))) (node (node (lf 50031738740763) (lf 16643981323) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405487) (lf 123159530176596) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101272265) (lf 1130488177992351752) (lf 15101272265) (lf 15101272265)) (node (lf 2007261) (lf 7674512144379207122956) (lf 2007261) (lf 2007261))) (node (node (lf 15235113123) (lf 1053944574500093963) (lf 15235113123) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 8265123224305089069100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248821465) (lf 1130514567211335702) (lf 17248821465) (lf 17248821465)) (node (lf 3244315) (lf 855785094202769428) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205138888510980100) (lf 3440987) (lf 8560226089090658467876) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 109955995041816) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323595) (lf 8043735279319965663286) (lf 130306155323595) (lf 130306155323595)) (node (lf 893005) (lf 138002266783818) (lf 893005) (lf 893005))) (node (node (lf 14026940557) (lf 3506559) (lf 7969930296323065118788) (lf 14026940557)) (node (lf 105015642742935) (lf 819252) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569875) (lf 9150639012831959007304) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 7231871349203642138632) (lf 1728691) (lf 1728691))) (node (node (lf 1548443) (lf 981879282806915083) (lf 1548443) (lf 1548443)) (node (lf 21475369008) (lf 16643981412) (lf 21475369008) (lf 21475369008)) (node (lf 121510733373595) (lf 1130525561388253192) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303889002688) (lf 6272631652368769122316) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10846928735012479320070) (lf 1053952271081603083) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 1035927976698888244) (lf 44535120437257) (lf 44535120437257)) (node (lf 107598678076773038304280644) (lf 1130517866014703642) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309867) (lf 6272631657866327261206) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286731) (lf 3440955) (lf 8781587010278994346006) (lf 286731)) (node (lf 90068884532267570048622602) (lf 1117009263874179083) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912455598217) (lf 981901273039798324) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1130534359360454692) (lf 1908841) (lf 1908841))) (node (node (lf 9887652990688889487364) (lf 3506533) (lf 7674638261661448142890) (lf 9887652990688889487364)) (node (lf 1450033) (lf 1008916274136809496) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 9150449853951027707962) (lf 7449731147) (lf 7449731147)) (node (lf 131407344877742) (lf 1130522267282505802) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7748434236364146507923) (lf 9328951320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814563866) (lf 126456320278586) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14564352151) (lf 9150566961834990714964) (lf 14564352151) (lf 14564352151)) (node (lf 2023607) (lf 7674701293364533772296) (lf 2023607) (lf 2023607))) (node (node (lf 1826975) (lf 6711312395) (lf 1826975) (lf 1826975)) (node (lf 5570650179) (lf 9150404810258172526636) (lf 5570650179) (lf 5570650179)) (node (lf 53332690034767) (lf 1130525561656688652) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178765) (lf 855785093665898508) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3408201) (lf 7674728324857902694426) (lf 1089541)) (node (lf 1417261) (lf 136347495727115) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 136347495727156) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 1130534359494672422) (lf 1925227) (lf 1925227))) (node (node (lf 253963) (lf 3506545) (lf 7969930285327948841008) (lf 253963)) (node (lf 3557187603) (lf 1053965465221333016) (lf 3557187603) (lf 3557187603)) (node (lf 6510223437) (lf 8633995066380284166208) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260479536) (lf 1103512766159634536) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10256632915856606773254) (lf 14227767303) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548461) (lf 13422592072) (lf 1548461) (lf 1548461)) (node (lf 66526426865737) (lf 9150621011627589025888) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056411) (lf 8560289124092278980616) (lf 2056411) (lf 2056411))) (node (node (lf 3422871587) (lf 1116992772475125814) (lf 3422871587) (lf 3422871587)) (node (lf 55531042086981) (lf 9150485875051465343020) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 1130525562193559572) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326229) (lf 7453160227091591118868) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 7674638258362913259556) (lf 13221601413)) (node (lf 103915728511141) (lf 819224) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162635) (lf 9150449851752004452406) (lf 59928820162635) (lf 59928820162635)) (node (lf 129207851638955) (lf 1130511270421233712) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695919) (lf 3375485) (lf 972891881070067792) (lf 1695919)) (node (lf 65425170161703) (lf 11543543852) (lf 65425170161703) (lf 65425170161703)) (node (lf 1008921229187940496) (lf 9150639008433912496192) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007267) (lf 7010438362724686807048) (lf 2007267) (lf 2007267))) (node (node (lf 10404369013426501148682) (lf 94567328546860) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 105015911309487) (lf 136353669906516) (lf 105015911309487) (lf 105015911309487)) (node (lf 136903762026697) (lf 1130496974085505032) (lf 136903762026697) (lf 136903762026697)) (node (lf 1810621) (lf 8781316788803793485836) (lf 1810621) (lf 1810621))) (node (node (lf 55528894341157) (lf 918839882200645643) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284611965060) (lf 1008900881242652716) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6913040483) (lf 1103509462121775126) (lf 6913040483) (lf 6913040483)) (node (lf 3178789) (lf 7969849205141493235732) (lf 3178789) (lf 3178789)))) (node (node (node (lf 109960827576452) (lf 3162463) (lf 855785095410728998) (lf 109960827576452)) (node (lf 4228243499) (lf 6711312408) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871693) (lf 9150539923744552026166) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 138004682702958) (lf 7315497005) (lf 7315497005))) (node (node (lf 1450129) (lf 196619) (lf 8781623064364780814404) (lf 1450129)) (node (lf 9076653869361651925142) (lf 102266795671606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 8486457149184428113996) (lf 48933972254741) (lf 48933972254741)) (node (lf 958565) (lf 7231889363602151653384) (lf 958565) (lf 958565))) (node (node (lf 1548437) (lf 94564711235595) (lf 1548437) (lf 1548437)) (node (lf 106115691389105) (lf 819749693805723692) (lf 106115691389105) (lf 106115691389105)) (node (lf 9224371956933029675210) (lf 1130534357481406472) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 7969732107153134878732) (lf 3227907) (lf 3227907))) (node (node (lf 100617059360931) (lf 981896878281670732) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933703852041) (lf 954868679756480564) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 1130531060154433562) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 7674593214670058078230) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 828752501724708890) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 1053962166686400523) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311039013001) (lf 1053958868151468084) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274569) (lf 1130500274633703462) (lf 7047274569) (lf 7047274569))) (node (node (lf 13758505101) (lf 3359083) (lf 7674728333653995716650) (lf 13758505101)) (node (lf 11215908654132681342992) (lf 954875276826345496) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966989007) (lf 7822338323837052616762) (lf 14966989007) (lf 14966989007)) (node (lf 1076488969238724782) (lf 1130534361910591562) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46730922074117) (lf 11543085067) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015911211163) (lf 112163071557696) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777815) (lf 1053958868151599188) (lf 1777815) (lf 1777815)) (node (lf 1693419988264583256) (lf 7969876220142187741192) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12819095703) (lf 837769590141796359) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 8633913990591875072044) (lf 14161584323) (lf 14161584323)) (node (lf 6510338079) (lf 1130485979774369812) (lf 6510338079) (lf 6510338079)) (node (lf 3293453) (lf 1044936278015803404) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3539273) (lf 8560226083593100328986) (lf 4630585349)) (node (lf 59926403964965) (lf 1117021358502264843) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410282221763) (lf 7379535399074901999670) (lf 120410282221763) (lf 120410282221763)) (node (lf 58830516477995) (lf 1130507971483648042) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385055) (lf 3424627) (lf 882809992917844030) (lf 385055)) (node (lf 12550856883) (lf 136347495727128) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 8634031095177303195712) (lf 114912858317001) (lf 114912858317001)) (node (lf 974965) (lf 6272523563778688778248) (lf 974965) (lf 974965))) (node (node (lf 13745439023113) (lf 14630871130) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592311) (lf 116561923440716) (lf 4362592311) (lf 4362592311)) (node (lf 53332287234073) (lf 1117021358502264932) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056429) (lf 6051198665889813790732) (lf 2056429) (lf 2056429))) (node (node (lf 11208532131) (lf 918836583665713163) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 918828888695078956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 193520556769360) (lf 1130534358286712852) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277079) (lf 6493992585651732906004) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 8781442902787499622436) (lf 7231862348606289805445)) (node (lf 6936768500368374268044) (lf 864785690750451736) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 8633977046484216512566) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224435015574619766954) (lf 1130517867491098672) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3288473613) (lf 3473789) (lf 1044953873154637912) (lf 3288473613)) (node (lf 101717107957911) (lf 12214255668) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 954873078876897352) (lf 1745107) (lf 1745107)) (node (lf 2023651) (lf 7231817306008113594376) (lf 2023651) (lf 2023651))) (node (node (lf 14698143899) (lf 837764092583575563) (lf 14698143899) (lf 14698143899)) (node (lf 864796144299327646) (lf 128657491050586) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 52232909905995) (lf 138001058430984) (lf 52232909905995) (lf 52232909905995)) (node (lf 7449862207) (lf 828744804203675660) (lf 7449862207) (lf 7449862207))) (node (node (lf 94569074278532) (lf 105559827677195) (lf 94569074278532) (lf 94569074278532)) (node (lf 1892553) (lf 1053936877919043628) (lf 1892553) (lf 1892553)) (node (lf 7181492323) (lf 765696606900404250) (lf 7181492323) (lf 7181492323)) (node (lf 3162407) (lf 7969903248337021779988) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138699) (lf 3318163) (lf 972878685722574886) (lf 1138699)) (node (lf 7449600047) (lf 100062269456408) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 8634058111277509328950) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833036972) (lf 1130522266477199422) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1543675923) (lf 9328558104) (lf 8781623070961850581072) (lf 1543675923)) (node (lf 136902151184567) (lf 116560447045686) (lf 136902151184567) (lf 136902151184567)) (node (lf 12544308434414017740820) (lf 981896875664425036) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007253) (lf 7674638242969750470664) (lf 2007253) (lf 2007253))) (node (node (lf 14832279693) (lf 1116987273641295883) (lf 14832279693) (lf 14832279693)) (node (lf 141300197744817) (lf 954857684640104492) (lf 141300197744817) (lf 141300197744817)) (node (lf 9224371956382669815962) (lf 1130488178260787212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 6494019602851450667020) (lf 3318163) (lf 3318163))) (node (node (lf 126455515504802) (lf 112159514984524) (lf 126455515504802) (lf 126455515504802)) (node (lf 99135754527527676485861384) (lf 1053947873035026484) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257891) (lf 1130500274499485732) (lf 15638257891) (lf 15638257891)) (node (lf 3211569) (lf 7674638250666331865110) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 7674611231267590848538) (lf 1597573)) (node (lf 129204361715875) (lf 123154631262304) (lf 129204361715875) (lf 129204361715875)) (node (lf 50033081294923) (lf 1053962166686400564) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032777) (lf 1130514568285077542) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552835717) (lf 3506539) (lf 936849889374634032) (lf 112711552835717)) (node (lf 105564995961004) (lf 116554944118808) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714443) (lf 8634058113476532584506) (lf 16040714443) (lf 16040714443)) (node (lf 7449944145) (lf 1103512764549021776) (lf 7449944145) (lf 7449944145))) (node (node (lf 14295408773) (lf 12214255627) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150619963546) (lf 12885721152) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023647) (lf 8486511200076538052698) (lf 2023647) (lf 2023647)) (node (lf 141303956054201) (lf 7969903241739952013320) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1581201) (lf 918834388870463542) (lf 1581201) (lf 1581201)) (node (lf 1859779) (lf 8043645201829859950636) (lf 1859779) (lf 1859779)) (node (lf 15101321435) (lf 1103478675661520916) (lf 15101321435) (lf 15101321435)) (node (lf 3244303) (lf 7453367388276404027404) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 828755800930730020) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 12214255640) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 129207314768067) (lf 837769592960401462) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355929156955920744490) (lf 1130525563669954602) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1302673) (lf 3408249) (lf 1044939579503476798) (lf 1302673)) (node (lf 12550824083) (lf 100067101294636) (lf 12550824083) (lf 12550824083)) (node (lf 114912724066449) (lf 1008911876358930496) (lf 114912724066449) (lf 114912724066449)) (node (lf 974931) (lf 7674476113383164837896) (lf 974931) (lf 974931))) (node (node (lf 1261056275853262868) (lf 1138788) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4228309039) (lf 126457528238156) (lf 4228309039) (lf 4228309039)) (node (lf 12691900403601361141784) (lf 138003608412254) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2105581) (lf 828743704692031500) (lf 2105581) (lf 2105581))) (node (node (lf 11476983971) (lf 981886979388424203) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342661) (lf 8265096202707324796972) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321425) (lf 1130496975025029142) (lf 15101321425) (lf 15101321425)) (node (lf 3424537) (lf 6494019607249497178132) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3539285) (lf 972878685588357156) (lf 1122313)) (node (lf 8707709974640019669132) (lf 1008900880973791256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124496039062568972) (lf 918834386253217846) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315742821) (lf 1103512762401538096) (lf 7315742821) (lf 7315742821))) (node (node (lf 5436219409) (lf 3383707) (lf 7969930293024530235454) (lf 5436219409)) (node (lf 135802102669479) (lf 13690830900) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794259) (lf 1008916274405441608) (lf 1794259) (lf 1794259)) (node (lf 2056403) (lf 6272631650169745866760) (lf 2056403) (lf 2056403))) (node (node (lf 120409073901723) (lf 918828887084204043) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 128657893703776) (lf 1581121) (lf 1581121)) (node (lf 1558297154224275482) (lf 1130514566271811592) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 210014103650366) (lf 7453178237092054122508) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 94569074278532) (lf 954873077803057163) (lf 94569074278532) (lf 94569074278532)) (node (lf 126457663258818) (lf 954863182198259764) (lf 126457663258818) (lf 126457663258818)) (node (lf 15772442819) (lf 1130507970409906202) (lf 15772442819) (lf 15772442819)) (node (lf 3309863) (lf 8781587009179482718228) (lf 3309863) (lf 3309863)))) (node (node (node (lf 614411) (lf 3440993) (lf 7674728331454972461094) (lf 614411)) (node (lf 16040468655) (lf 1053944574500093976) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898132620) (lf 9150593966940080570422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960527) (lf 1130534361105285182) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403094675) (lf 105557411430411) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 128655075131446) (lf 16644513974) (lf 16644513974)) (node (lf 119311307415701) (lf 9150593979034708475980) (lf 119311307415701) (lf 119311307415701)) (node (lf 974951) (lf 882806691161735176) (lf 974951) (lf 974951))) (node (node (lf 4228112411) (lf 102263909990452) (lf 4228112411) (lf 4228112411)) (node (lf 12953559217) (lf 1053936877918650412) (lf 12953559217) (lf 12953559217)) (node (lf 1810651) (lf 1130496974353940492) (lf 1810651) (lf 1810651)) (node (lf 3514795) (lf 7969759128750899150860) (lf 3514795) (lf 3514795))) (node (node (lf 1400875) (lf 981901273039798283) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 1008916274136809524) (lf 13490495625) (lf 13490495625)) (node (lf 16577798375) (lf 1103489671851704356) (lf 16577798375) (lf 16577798375)) (node (lf 3391797) (lf 7674701301061115166742) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p39558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x492c71a8dc31c923774138817d00f6121402d91f101be1254734524d9bb605f46e0524b9c9237ec1188e34a493232c3d8521f80b6487a923c06323df02ec8f787828f93228c3e452458e621cb40df822ca4871cc41b782d906a91da6165835f230502d605a92231cc102d63b480b50e761cdc147825905064884737524184ce017439880bb23e21e7c1af877106aa1f6c91fc2cb03cd1da60c68768a41b48343eb523d8e5e47b48f88ea123d6078291ac17d024d47fe14382f08ed348fc1659235016a0944730923d1ade036c02c82491c8a099439891ff06b20a1c0b68e2f1b6e0d5c01987d70ed21e0c0318e6f026e0b6c6e8523f8e6247fc1aa523da46a01348a8523b809a48e60db81dca3070a5c8c181e6a46f232c3eb5235816a48ce911922ea46323343e2522f8e761cdc398872d04ba09840428283245548b6130922b837208b2914c0bb244f1f14912c8cd0f39488e0c6873104fa0dd41ac40b59cde02d4910c731031a0dc41ac521f81f6487605d921b8f3e1dc43da8128a433038403652178326476205ac731016a1db2909c0fd026902d68fc8e45016a09f473082311c1e08cc6ca82871c5e032c16582db1ba201340eb802723b205b490952158f6e228c3ee52139be203ec0be805d1b6e45446b781370066036c908c12700c6483e3d8920d91961e0a905c8cd0f514826202806ea40b112c21451f98e621cb48fbc08523ed458623484448413021c8b042078eee1f7a05ac72f0e5a2b2c05a819903263ab46f8855923d102d63968ad30e622b0448c91f91c8a081c1048acf0cbe174448a89170e5e2b2c05a833123fe0d541ac82cb01820a1c13e8e2f1cc2079c3ed87710f3e481405d80d701b636546b79207808601b2902d1eb084a1d7c31c920391c248064698898a3ff0dc473751fd85b604d28fdc7df01761ddc3d151f38e621cbc8f951f98e621cb48fbc283045107868988eac816b02d46f8817d1ba247d473741d983b200740f051f58e620b6c3b6c37106a902d605780a702c605946db8d950072023c3c8876d0fee05ec05b80a70e6202d41ac835f06ea0a5c7304775810647ca1abc1ad03cd02d60bd80b7016a1cc439780c7019e0a1c14191f51c5e391475681ad0b56068c1aa82cb03ce1f743ba87b706ae37c40b080f5020a03fc6e88db7025604e42dd8ea686af05f41ab8dd0a3eb1cc43978185030237446f891f3820a05828f8c29701761fd48f7c8cb0f3547b6397872d01be0a5c3fa87690f3602ec24391e8a3d71cbc396848d23d3461474b51e7817e03041ae51e5836e07d28f1c28723c306dc0fb48ab8d5e1df63be88aaa3bf1be43ad91dda21a1c4a8edc049081d23763ad878191ba1e04467c8cf0e654766398872f23af020c0b051118df244428eac6df0daa0f7c250852486af0b6c737435586ae032c1aa51d3819a0d628e8c6f7077a161c28151a7a34e202a8e7c6f70a8a1c9a8e6c1c103861ba28e5c6f50a9e1884391477f89e6217438b877f118d472604b8482a38f22f43c088dd238b1be43ae51c3917e1ffe46987fea3830a3c1b051bf86b246f606081a490031ccc2da880111a146ee38486f50ec60bdc39351b98d7e1d728dbc8830efe20841b151b586620d8a8d9d165005946c602681daa35f1e0446e91ad8e021d728d5c5b12353215c400c8d310f91dee40083630ef620728d3c8df0ff9469616291678e66459c40051a38dda1c5a45bc8b70d9121664618858a34301440ed519f90d62214409486390aa202646f886285a31dec40482d0a33b1cc418e831f057a089a8cdc8c31001466601380290bc5465e1968750a32b0a0c1125193852a0d9a8c8c281044d463e338857d087611e28c6c7590d5a237446f88a4899f2304461887e898b131406184cea3170c748c0808503720a0c11351898a421464087518781d601b289fc39b227d4616043849b07361122680cd010c2218646834d019a0a1854680472b8ec21caa8c1c7d711961fd2190c731064e0c828c0c731064145fe3838728a2fb0cac3a8517b8e160f7a8bcc0e900dd45de45187b6a2eb126c8b9c3df22e317dc2ff86e8a2df0324016516d8cca45ae37785ed22d31ccc4459167918623528b2c1bb037a1ba28b1c70b09360f7a8b0c49d0891457e3838722a2bb03c420b806ea2b7129406851598b0611fa8abc6d70dc614928aac7050e51454e2c885b4a2a303a4036514f81d21044037486f919621ba8a6c5830905452e2df9149892e13328a3c41300e14516077914387020a8a8a0c27f0d2944fe043849b088144f636a85248b7b17242e187508b7316f42dc8750a277125c26680bf0b5544e66af85591acd44de292870b226944b60438395225944d624a83f922670e4c1ef5131831e16fc24b85aaa25f125420283de881f03b4207806ea25b118c2498440a2571ccc1b088d111a6206a894c6fd0a721c5a893c58b065e1d42892c58b0ea1448e39988632243237c467511f837e089288ec661084618f288dc6ed0e2a17a445f888991a6222288cc23b222f1ccc3f788ad11ad445637386d90322064c17751138846158a881c6092205130e25d84c301a1444638a910f8eb6443645e910b91be2372884c6ed0dfa1c5a26ec4db09ba00b2883c66905261ad2882c2b106660c2a881c1bf050207f2880c2930cd208ea389c6ed0e2543fe25684b119fd) (ReplayFast.packedGroup 6 0x12448f55245a48a07aa9acc72f0e620cd461d5357817e032c15153559c960b346e053538e6209f49705351a4b21f1a912c017017648943b5534f8f46082c3f3c8770fcd4d3639687311bee38cc915c08524554d2e9a58df0a66f06e499b534b860e3912414c8bb10514d260ee9347837209729a2c0fd23f94d0e040872d0e620914114534184fe1a4a99fd27101754cf6026824903af06e40eb5227860e02ec913814aa67738cc1838e4aa673021498553378e5a1cc4042824304554cd602c80d5011e0194999c7870f254cc607d8126a65f0c1c105531581de4c52996c7312657064c994c27d06b14c568f986e10daa488c98a82f4a64f01f410552f78dda4bda992c13d0276365a991c73b0e6e1cb4398826104be4c8613c822ca6171cb4398930aa63f2384406c8d310194c7602881dca473014491c531b87020bb298cc0ef05454c5e3f3879790ee1e5a98ac27b05454c4e9118ddaa623011c8a8530f91822072986d26f24314c2e0df828104594c2613d81f4a60f1c54982c733117e234c4685303808a4542980c6931be14bfe07e92fd831604d297dc6931ba11dfe37684d30a661dfa8f2c27b23c9133e26785b2a5f31cc41b78354a5ef1be438a52f5a446485c0b28027003648bc0eb52d7804e006c0ee51b991c2219646988649bbb19e4306471788061322289c7310e5a2c442898b23066a0d8c96b881a8a271c5c2898ddf06e23772289c7170a261cbc3968b57128a1cc40c48161003603fc0d1819f14a62d7c0368591237216cc96cc13b0272350a8dcc59110fa220c469888510ca239c8dc855e8e2f144c091872d0e622c443978b570dc21b54198833d15fe0bbc17b8a5316da1bb437c81a316be164429c85b3099e1c5a460c8c3118147d63d180ba8a271cb42898aea9017377c8f98dc48a271cb43988b110e5e2d5c39c86cd0dbe1bcc155880b25ea0b1408892d923e647d45298ddf02320cd45a68b230a0a068c5af85910a2637aa96cc72d0e622c4415586f310164bd416281110586072c39d87390d9a1cdc36f8db902ca35d45298119169a141496c83811b82098411c8ad2a5b31514181480ba5ea1cb43988b1105561ff446f880b061a0cd459192d915fe201c41288c90de60bdc5b68a530df21c5c29c81a316bd4bd66e192f3a3e6377242bc8d310ad4b5e469880d25ad4bc637982ab05894b5e396873125ae2c42975c22d1c6d31361af872d0e62313497552ef8eae37aa976c36f1bb9313619e872d066a3132975c33718814ba610887e511761f6c93592e78bde1a32972c2ab05854b8e739848f1cfd4b7e041872d0e624b7a970c19306b94b7e1158229004e032c8ec52dd8c26446a8f9c19123e54b6e01880331b1205ac6d252d985620cf418652d7861a0aac57552d38e5a0a2c95fc4990d251ea63d488cd0f0924563968915257d4b3637682ab061a202c46f88bd0e294b066ec86351bc944e689c8d46922b47e40c686d50dc20a2c398835d25824b4c17891f3249e4b341ac835f0e5e1cb45608acb122a1a4c242849f0932129496a91f101be3a6c74685591bcd4b560a3859b1bd54b4e145872d0c121a3a968c72d094a1a4a967c49901a14b3613282671c254b2e246929ca5930a2c963c72d0d2547f60cb91fca58b033434952c1a5820a2c91052c380364542960c72d257f2b4c33e80b4a57b01f433e86831be7083405d92250fc51f8646587e09af737cc6bd8d7ea5771a8c74652b98e5e1cb495bd1851c711dc602e826b01761e7c3b887db0d0249aa95ac67d16d1490604282830e621cb4114822d045e069c92052b38c6a2d5a958ce8d22623a42957c8bb0fb54ab66df8d9d1a9e4aae09b8126a553036c06b8d409be708e41198df28f0f22ec3c352a78e5e1cb48c28d5ea517017494552a58d46388a951c05b02514a8631a8e1ea53f1cbc396848f253b461470f525580b6495294dc0df01754a6646f880aa52f03c42e281a4a52b036c06b924b22c23502949c0cd06b94a46397872d230935ee1188d7aa51f01148bc528d8e5a1a04643528b8066018a944c7310dc21b540c6922105e20d72943c8cd0f214486165835691671b24399912111654a163c0875ca5071bb43c091c4a503442c443527f8a423a6a93ec5211b1d49ee03e805d035a49ac10692798fb249de46687e2a48b49143ed527580ba49aa939c0bb012249c63cd88cb0f1d49be39d8739008601140bc516189264582936c79f017549ae0d681e8a2c30204397872d22c1499e013822ca4b70a0c1164e498e620b2c1aa83711c9148ee8c28e50a3e7020c8f94d87a47648bc8fc925b1b0e38d2931d1851bc9361e93180b52476496c91782870e6206341ac835d05960b9c9338d86a4d3018c0018126a4cf370c119827100fa499c0be80fb00b6035c119827100fa49a493580d1090a4952935c0f10d4639a2934c72d010e25d431a8e66a4cf0d7c6ee91d90036009c0eb8dfb01ae00ec932c08f052e1e443fbc8cd0fed498e92d8e48a4c30114036525f810e497624980d0a4b70a1c910525991761ed292bc7b5248b22ec3cf523ba476491292ac0bb0f3e1dc43da812e8ff71a8c6b147778eee1fea929c6a31b9149469288deb030a36e2928c17d03023732927c07b00fa3762925c0df01b6358a922c2870102491405a8731031a0d641ae835f05b20b9c07180d102ca)) (q (ReplayFast.packedGroup 6 0x38229e3d3c30ab2060403d872f0e5a46149e353c981b603546c153c7850a0a2413f8263019e016471c8e511c3e036c0d6872d0d1a17bc2cc8c4894e729cc05d53c5a5ce31229e1c72d277f128c34953b5a44639429d9c73b0e6e1cb43988085045208b406881b927694e5e0a39397277e0a2c9d98e78a77f4ecc73c92211cd54ee624c92c6a72f4e5c9dc828b27314ee639693b9277d4f061188914a77f4e5c2ac8e730516488473353bda446396a9d9c07b0e5a1cc41838e3f010a4c2c14293b3045a389c74881a704e64ef495f8e9aa77b016439680dd090e31242f793bb89461a5a9dcc49f0d254ede1458692a763038c06853978ab2051c03d872d0e620c1c9cb808526160a1411681a727664afc9d853b581ce09829d9c731010a1cb4142822d00561cbc24f8448a76301643968e8d1c3e128c06e848904e61a5c9d2c5ef18914e561318692a71b1cb49b1c2850d2544f605d803514e71e7c3c3806680c31cb406580cd03124d8c06a80dd00c235dc6f391610d264e32030c0cd01961cbc3968731031a063c948913d258e4ec40308e791d223ab41838c8a80c34ec489e9291031a1cbc3968731274a327c0308757272901869d2817b031229cc99c924f227a062c0c693b1019603349b180dd258e4eac3e388bb0f6a374407d8ea1031e016439786d50e621b7c29281290802018464853a5831e062c36a86df0a4a0634066936301ba4ec418393a51ce94ec606580cd14e64b1c99c8e45031a38dc0c793af8eae38fa89ec18f03161b5436f8525019a4d8c06e9291227a4e94746513d831e062c36f8559227a4d8c06e818f1d3603349d2c0bf18794d962e284cca6c729cc06680cb0e5e1cb49b2918526c64e329b2c18914e64ce4927817b019a032c02c93a5031606340c7939d26ca02ec3ce88cd0f8a1f8c41d93630e5a1cbc8c293af27564ea407d8153060e0c2469e8e791ce618d49c2842d002a0e3c1c8875326f608329d5cdd1275639fa9d7ce37275b38fc3ab8e44a75703ec1838152a75337146e393a7884e4e129b0c75726c11e963d280baa74b06245399339249e05ec06680cb00b21cbc396818d031e4e649ce939726ca02ec3ce88cd0f8a1f8c41d936f230a4e840da8d3f8eae3a420dac3070c6a15642ad8427041e08442158d3f0eaa06d29d1cdcd0ab2371a9d0cead0ab247a29cfcdd1091e371a9cdd33926c64e6a9ced39d04de09c49b18e7ea73b4ce471b936326b54e6e95c848f1c894e4e9ad9392a6cb0334065872f0e5a4b1c8f59365247947a6397872d23d14e66397872d1cf246142ac8e72a72f4ae42ac8e3ea72b18d473953939c6e09c473f5391826e04a29c7c0bf01960a829c6ca73267206249c5c513258237c29c2c635085d4d6e137935aa7070b2c0fa5243a48639aa9bfc78710a106d60da81b326f719bc45953638e5a4d8a213c26f060e004c00a8153084e08429bcc79b01754dde9b382691c6d4d36397872d091a498a980c72f0e5a123497dd1851ce54bae975827504ee3872975ce2f04e639fa91ed1851d2147ee3c193849c6b1d5c71b4c358c6a327c106842d085e0c243a98c34991718d464f4a73831629ca624d1fb03d129ce53980cd01961cb497d8a73031e373406587572512371261ac66f071e0e444594a738dc21b540918c8b25d64ddc19882f514e60b3471a80fb04e605ec02c818f186a31240d49382986b1cc47358e5b07024de461a4a7399164bac9bb82cd02461b8436a833105ea38d402c80db26de29cc0c78ead00f609cc398923d1c7e0c1c577523d82f6033406580c50e5e1cb4398822d045200ac117844923e2123c7484a7380b209cc16680db26de38d403d818902f6032c0628a730eae1cb4398923d269608bc1144e3583120334065872d26be1d5c9804c49819629cc183934d1c6a0e046238591033a312271ace35266e37ea539c72f0e6229cc61d5377a6fe048c065818f26f64bac0cd9376a713032c349537783124ddc6ef53818c6a38da9bbc72f0e5a4614739855916354bae091818901964ddc0c792eb2512377a975c0cb02464ddc9bd8c8b019a1b8436a872d26fe0bd49c092eaa70b0f7c1f08066a5d7398c97580fb06be048c02c938903d21f7c43b92911ce615649c25389819a032c36a872d0dbe17bc34b8e7f0be239f429293878e420bf29c2c07b02f61f2c0a648b591a622d43645383a6fa079a9c0c2750d2639fa9bfc12301964a229bec7df10ee1ee4097537ba51239e29bbcc8b02461b8436a8331059a0bd49bb537980f609cc06580c500b21cb439883071c7e08b41149343034e08bc6c781e701aa00c43cbc08f0f2e1f7a9bbc73126eb0cd4577535f831e37aa61ec5c508021332539c0fb00f61634091817b0daa1cc436f85990b22495461e85250a8e29cc0308c36a6b30cdc9ac4c8b81960334396937526bd311e3978731188e0cf46455375831e389c065812325121d5c70e537380b200d403153718cfe31da9b7c0cd01964b1a9b6c7870ff14dae8f7806aa5d7032c062872d0e62069c0d692eaa6d3391499b8e0ea56f1cbc396807d00fe4ada9b3c26f04ca392a9b2c0cd01961cb42478ead26c7182434b53618c6a3a429afc6931c5d4d7601880331afa05ac6cd52cb8e5e1cb4965535b84ee3912908c05924d221dc3ef81e700220014908526980b21e2c3dc9268a3d7) (q (ReplayFast.packedGroup 6 0x39260da81af26d639fc24593f5244649fc29086a300f605149268dc101f6392492a53f5a5d64fce0da81af00f601649cac5210a22371473b80fb02fa04ec90e536ba7ca1cb49ca81af27ca1cbc39692c926d646142438e72a6d706d40d7807b00b214842888dc51cee05f409d83ef26d54fc639791311ce94fbe07793e6a7db03949f353cd8e5e44c49e653eb8e5e1cb49f4c08708914f9625081b4a4ff09ac13a8e16835f06d4030872f035e034c06d80d501ba4f8c9ee830727ca020425093e7252244c425083310b1a1b8436a872d0e623a3493f93d91c460bd41668e6b188218d475053e784f603429f2c72f226236329f1c72f2262395a9eec72f22624ef66c687d71c753a6672287d71b2906be397872d230a06ba71ec72d09164ef48f44d3b87ce12d253fc0870e5e1cb42248395088a1cdc13d93c301a203948a641af835e05fc0da872f1c7a121453f85210a22371c747813b1d324f8474b848b1a753a666e3826f25d2387a53fc1b5035e38f41838487084a1634397872d0e6214448988a7f27b204ec74c4e3d835e09bc0bf81b500f6016405d879d0f3e233445d87c50fc61ed49ee8e3d0a42371c07d8511025204ec74753dd835e09bc03d817f00b202ec3cf88bb0f6a06d425093cb27ba4f8639693bca79701649e5851101f604a409d8ea6a7bf09ec96353dd836a12840d7826f00f605fc02c80bb0f3e22ec3da872d036206b416793cb27b74f3c34653d9a4fe37229e7c05927494f2e2908dd0859f05fc03d82cea3ab030c06782a09c7b0c1c137817f00f618d410880110295226644c88d311c21d62712c497094a3a820d7c72f0e5a46140da872f279e06bc245848f1a7744c474641afa79e09dc0bf81b500f6016405d879f11761ed40d793390ab714846df80fb0a2204a409d8e3c835f4f3c13b807b02fe016405d879f11761ed40da913d27b206c40d78521059e371a0d7c1b502fe09dc03d805901761e7c45d87b50362156c0d741b180b214846de80fb0a2204a409d8e24835f021413b805901761e7c45d87db0f6a1e6c46587f506621b8436a872d0e62148428882f526aa4754115822f052e313433d8c4903d606bc1668d3b036147563cf88bb0fb61e6c465878300b200ac0d381b903d2079c2f782cd23aa36ec1f093caa6ab01649aa8e591b8204ec09653d9810a06d4030827927af12849e9c0ef01a144f613b807b02fe384c290913ca79f06d49a1872f1d2e4f3c24393d1a2623a829e7ce45010a4c2c717833125d605fc03d8521059e37429b4c79f11761f6c7228085261638bc19892eb00c20164396873126d209e40d4822d03ce009c16582cd026a37429a1c72d094a4d0c9dec2890d254d0e252817f1d564b542908511271a384c71e8dbf268304ec974c2cd24214b5613482731c2d490e252817f00f614849c68e13227b0b3c6df4eab894a39ae3969340859f03ec1669254836b1cbc396918525d20b3c756807b1d2206d406d80d51cb6363c9118e790fae38fc31a83071d5609ec8a28e6a9d57036c72d80d51b1e1f5c71f80a91d5a389c0d682110fca22ec3ed86810152016493547d784f24d0a0dad2e9059e3ab4748848f036a39e43eb8e3f0c6a3aac71392431b0d3aae97482cf1d5a1f5c71f807b028a1cb43988eab1cb61dc496a8b109d570184398827d227a0d623ebc06100b21cb4398808526160a0c8fc8e27045a0d741ac822f04ea069c165835f03ce1f5c46587f5052e4ef20dad2e9059e3ab4247807b00b205fc13b80bb0f3a23343e287e310763aac99c81b51c7d3aae97482cf1d5a123c03d817f00b209dc05d879d119a1f8c7138eab1c7e18d418381ad04213aae1678e2725d23ab4247807b02fe016413b80bb279e396c35186a11d363aac9e880c1019e100c264844b27a54f5631988b2a7a7123c05d879d119a20ec33e86810856005462453d180c212549d953cf810a1e6c465878f059e01ec396873104f24d0c1148d8f045e00c404753cda44639d29e5c03500cd4f0e04393c2a78f0e540728482a787124c07980d0859f1cb43979185059d39fe05a8e7e83b7076c6bd51fb8062024a167c55925d247ac0c0807b1d2e47ec1678e39278639cc143827d276a4f329e1c55925d24f0a167d1fb25d2156474b82830eae39ca0d8c0bb0f3e22ec3ed8c4903d606c4167869d116547ee97485591d2e47ac0c0807b00b247ec71c82710eae39cc9da80bb0f3e22ec3ed93cb278d4ed606d93b49ccf0e0473353b981860a8a8fdd2e90ab23a5c8f5818100f64f3c9dc91faa79f036c06a8e512686362a9e6ce1f0ee239429e5d2231b0d4f1e13880610e62387c3ab8e7306ba0b2c9e351fb80b21cb43988085261608b470f802b034e06e413a8e01017600d43cd8c49119617bc8fd53c780b20d5a9e1c7571d2d4ee606492e90ab23a5c8f5818100f6018402c872d0e624c2c1168e1f004e069c13a80bb0f3e22ec3ed81e7059604d41ae93a3059a39ca974c72f0e5a461497453978f0e1f92974d3c7272e01ec02c872d1d224f0c24c93b904c609fc144828b050a396c7138e791c7e036c0d6817f2796109497453cb893201649e2c72d27894ee69dc93c3a78e3a4403d80590e5a3a6c06e84872786033c131828905160a147138e791c7e06b40bf93c4a27b0dbc7354e0980b21cb4398930b045a389c0dc8273227a) (ReplayFast.packedGroup 6 0x16405d879d119a1f140d78003029929fe03d805901761e7c45d87db035e47c40f382cb26b1109e8f48e452696109c53f84ad085127be184929d035e01ec02c8e4b1cc227bc0bf8277010a4c2c05d8e170f3e22ec3da927fa4fe14842889354a53b4a749c0c4a325914a7694e937189464f8294ed29d1a7b05fc0be8d3ca53b4d84251807b0e5a4a7470e938d04ce4b9c71b529d80f601649b0826901761e74466883b0f8a1e6c4658783094606bc397872d0d1a4dc41838a7f02a6004c00884ad279e10a494e537189461cb43468693050a322c2fd83f11c854d86184807b0e5a392c0bf84a3271a4f847198e1725aa4b9e0d693daa5c7392c730927f8eae396a645c07b0e5a384c973937a986b1a8c73f4a7f835e01ec02c81530006019a4f7c72f0e5a1cc499d93711cc11d4e975927f01691a1e1838b08861306bc030872f0e5a30d499c827b061212144f7939b258e47ac3a98e7f091e29fc07980d10d0e28623a9d1eb035e018439787310ea6113a53fc72f1d363a3453f85aa93df1214245848727c247a2184c30913de05fc91193cd248927be9118309186a09ec99c81af00f6018402c9361258e4e7405d879f11761ed464589ef25c638d2645ce751cfe03cc9e18c8b01a14b8e397873125c538d671a8e44a6c3128425193611c924dae3ab844ea6c3128c24a8ea0a5c70c1c4e0875701a203cc7504dc5894a126474d4309861205fc0be92231a7b49141c7c5211b890c26911838f186a09ec0d7807b00c20164397872d273a02ec3cf88bb0f6a0c249f089ef1cfe39e48c293d719174d8473949ef84f64ce40d780610e5e1cc4227855b0ea70c1c4e093d68ab701642ad444f8e5e1cb43988e3f1d5a46141838c8b1d210c2603d8059071e30d413d939d01761e74466883b267206bc397872d0e62113c3a98d3d1c6e39fc8c283091ce51d4e1c78c3504f64ce40d7814500c21cbc39880ef01a227043ab934a889f0e3c9ef8c34872311444f7438fa4460e3c2509244871f30d499c84a3272606bc03d80590e5e1cb439880bb0f3a233441d92e31a7a38dc73f9185094239cc73c83098c6a4fd464f842d071e0e441848753089e22ca971cc352672128c9c9807b00b202ec0d7872f0e5a1cc49b5875725c60c1c9b8c67d193d4b8e2508e3ea48b05fc0c08e789c13491405d4c35a44630d2648c26d06ad30d6397872d1c1230d42428e6b25c530d66488e09186a4a7e9f88e78986b32447048e7501e634f470e81af00f6018402c872f0e5a1cc40c0929f1cd64bac73f80bb0f3a23343f1883b230a39cc9b080d104f238dc0d68c34a6c31cbc39680852702286294fcc911c12392624a8e749c1332440d7872f0dc21b543968e09090a392473591850a420bd49cf9361253e0b349b853618e5e4f42724c72f0e5a39248f58ead091e48f2724c4851cd538260bf807b00b238242508e6b25d602ec3cf88bb0f6a06c47048c91094239ac975872f0b1a0b3c89893d89c1332447248e6b25d606bc397872d0e62461470493a5060e4d8464f53a580c24e563ab8e9b1c7e03cc9b44e0982fe01ec02c80bb0f3a23343e281af1c11392664884a3092a3a6c3ab8ea099234e947248c9100f601642508e6b25d64e529d4c8cd1075392672493a5890a122c2438e6b23d139260bf8c91035e01ec03080590e5e1cb47248e6b25d602ec3ce879f119a22ec3e287e310761ed49e581b1230a148416793a9227a03bc9b4c08504f20342751c087088939262508c91835e01ec02c872f0e5a32449688ea31cf238740c091851ce639ac9758e7f01761e6c3ce88cb119a1e0c41d93f50716005472483e1274a0f7a968c72f0e5a1224243923c9d47324473592eb27ca1cb4397918500f605fc02c80bb0f3a233441d81af25a20fbc9b48ea327ee05fc03d81af0f3a23343e293ab0a2e3a9a9b4c3e100f605fc02c80bb0f3e22ec3ed879d119a1f140d7838b002600541ef81530bde0cf40f652d18f3a23343e2817f035e01ec968814f26d14fde9c28d3ea6d31cb439791851d471e74466883b035e01ec7519368a6f7016405d879b11961e0c0338005189132460d7807b00b21cbc39680c9019e12146488e791a7a06048c284a31ce64bac73f80bb0f361e7446588cd0f1e1f143f1883b27ea001c0098015071e0e440a993f71c6e0c2431a820d085a1d4c9bd53f78e5a1cc43eb82291b1208bc2288092a7eb4e142148e3708a21f5c6c44ea38eae3a4471f84290fae11446c74c9180b2128c242807b02fe4bac05d936b27ca32441f78485059e1d5c6e685171d454f9671387571c5d32469688c90a6d71e7446687c502fe06bc03d8e09a6d2053e183814e99231cb439791850f3a233441d81af0e6238249b4830707a63242704c17f090a033c06481af00f61d5c7048e91270a38fa968c79b11961e0c724c059000e019a0dacd890fae38da0d7c1b5035e392406d80dd27e2488c9f14e49836a39249fb936b050e4b446c34e499c921cbc0da858d27ca4fd49fb913100f61cbc3968e231cae4f648c2817d1d1a123c3b892411c754fde72481b5035e4f329fad3e50cf206bc397872d27ea4b8e8c292e2a7cb4f940d78e7f25924daa9f9d2c91cfd4dae0da81af27e239269f281af1c924f8473f848b26d6361c725826b27e54dae724827b244606bc9f28e4927c239fc245939d27e5)))) (q (q (ReplayFast.packedGroup 6 0x12546f34e71819e03240a7851300c21cbc3968731092e389424e8de71d1a058431a8027045a38ea721c0cf0192311c0a780610e5e1cb439884a1035e3a9c99c935b1ce247cc0b0802701fe07dc8c2933926b6053c0d780dd090a144c02c86011c8601f405d879b11961e0c75886350d3e3a52758c0dd00b237446db8eb1006604dc1f880649c87391434f8e429d4f053c25081af188e4bac06e80cf01920184397872d0e6239c48f98161004e03d407f822d230a06d6242814f0a2601640da807d01761e7c45d87b51d1618d470f8dc71b8a369a745c0591ba236dc6e28e2e836b121406780c900b2017c0da8e131b7e01fc16680bb24ae4ab2738c0dd090a033c064814f0a260164397872d0e6237c48c292c11bca4cdc3eb822900fe374c6bb822f017600d42289271012539ae0c18dd11b8e392631a8dbe9b8b0b349554c8b82ca3652623c72d04fe4efa53fc7390e5e1cdc0418081010e35dc23f83911bc922c61398e129077020c9e94753829e035406e8d8d02ca379a343d3911b59109e24c8e6a8363053c030872f0e5a1cc46ef8e37010606c20dac14f00c21cbc39687311bca38e40d8d26702c106be0c181871b9a47cc6f5414f80c21cbc39681af029e034c06d80dd036206d49e48e57010245849da8309247602d2184c28b259d06d691181b1836a06bc0a780db01aa03740d883090e5e1cb42138d891cfe45849598e728ab722c4412882306cd109e398872f035e1a1c0dac14f01b603740d881b527c64b8a0dac14f01aa06d40a780d501ba4f740d88e9900c24e540d7814f01b6035406e81b1092a0c26397872d0e62395c73a8ea1277a0c1c64f86350ea506c618484991cd6053c06d80610e621cbc0d780dd03621a1c7254309829e037406a80db035e1cbc3988e571cea1a1c9de414f835e109c1848427029e12149644427829e109c2ad9301253d156e2ad83070e6206bc3978b088feb08cc5ca47a3a6b2311a2adc14f0e5e156c8f587a303c2123c898872f0e5a48f20f0c72f03c11e8e0a784270e5e1cb4750848f0ea74614746455b829e156c71b92b9091a4d0c71f455b890a4e320d8ce571c660a149d9414f835e053c0d88309816a1cbc396867d16ad06c6396814f0516109c030873106ba1d4c0d8826506124afc165807b1c460b9c6e480fb02fa4952184c75303620994030814f0e620a2c1ae82cb084e01ec02c872d06ae1f7c43b87a3017606046e2869283631d4c213814f05164b4c030873106ba0b2c1ac835f00b21cb471d8085261647e41168e23045e069c1339182829f1d4c2138309035e01ec02c872f0e5a47a40d8933926ee02ec3ce88cd0f8a20ec3fa855b029e39fc8c28e73270a004c0a6414fa3d2053a2adc7f5084e47a403d80590ea60c240d8933926ee02ec3cf88bb0f6a38dc72281af0ab64daa3fac42723d201ec02c8753061206c499c937701761e7446687c514fe322c3fa8e74991706bc0a7c07b029d29fe99c8e3b0feb12649f041b1884e47a40d7807b00b21cbc3968a7f25d602ec3ce879f119a22ec3e2883b0fb606c43fa8e751c3a39fc8c28e7324d64e142f7838d226a39c23fac1af25d61cbc3968731060e327c94887f5254238ba3fac42723d201ec0d7830702a603d4030805906ae49ac1658681026a4eaa0d8c42723d201ec02c8a7f25d602ec3d088a310e61e74466883b0f36232c3c18309035e0184397872d036239d47248e1d1c6e46149d98e7301821fd489a8e71006e0e34033842907c20fa42258e77098e14442d6859d1cf11fd605d879d119a20ec36e86d50bde18346248403240906c621391e900f6016453f92eb01761e7c45d87b50fea38bc0d88c8a8feb109c8f4807b00b229fc9758753035e48fc89e87f50bde1a0403d805901761e6c465878326aa44d40338e8b07d23a9a89eca7f035e391489e936aa47f38ec75086810feb021405d879b11961fd439687311c12312416581a726b208ac117829699171d5c7134a7f884e47a4184807b0e5a128c53f936719164b9c70e4c8b80f6016405d879d119a1f140d7814e94ff128c53f938d1c6d29fe53f842723d2128c3a98269271a4ae47098c8b07c201ec02c80bb0f3a233441d84a3035e1cb4349868d01824f3c902c4c9002a48128f4c17f27e2491261ac44b099129fe3a984270e5a1cc47118e3b1cea09cc0428285045a08a40bf81a7045e29fa3a9c427061206bc030872f0e5a395c61a91e91cc21d4c91dc49524764acc719523b85064eca8f4cc350662109c1848e570cf212649f94c35861206bc03d80591c9605fc9b08e6104ee02ec3ce879f119a22ec3e287e310761ed43a98c3526724e9c7194c359c9639840bf927f1c2d109e0d7872f0dc21b543968731084e1214245848725a247a471e92c9230a14847398e1f26860bd46e389ef860e0b3461d47538e5e1cb491d4427a53a109c05a86a306124a742138d87016a1d4c03d814500b2385c4f780bb030249342908e5a93df018402c872d0e621e7c45d87db13de38cc0428283045a0d740d3923e93df1cb439791851ca206bc959442793de1a8c94e939b26724e4c03d8059035e27bc61a817f01761e74466883b0fc61f143cd88cb0f060514213539b9a7a4a744f78c3513de1a8c94e92eb00f6016405d879b11961e0c717935500ce0fbc753cea70a2e0b3c6e8535580f6) (q (ReplayFast.packedGroup 6 0x1b5405a81b523e6322c996935306de0bc20dac0db0252053c98940b5825202d413181b523e64a220dac731025201841318359029e375413392ed1bb502d60da8129029e144c0f0867f016907860da8485259204a20dac1b502520784141844500fa01fc71c4445829e144c0d88129036a0784141828b0f6e02d402c80bb0f36232c3c184450c6a1dc470f41e1a3e64a2409441b5836204a4198814f1bb637946ea81b5090a123c9f941b5829e379403f812900c2016439880bb24821e7c7218dd911760a2c3ed912106b906c6094814f00c21b8436a873104fa0d641ae836f25e60bc2094c14f00c20164397872d0e6206d40f08ddf1c96202c04191f302c2322c013802901ea03fc0948e730892033c242849f092612740d8822d272639fc73c807d030a1a1c05d4129829e07844058ddf0e5e1cc4041806102c203fc6d2813701ea009c0da8c8b0a2601fc0948e1d267238dc41d86351cfe0a246cd87b1030a39e46cec4a527c11ec602c87b10175366e24293e08f6301643cf88bb0f6a4e0c093412980fe053c0f0880b1bbe1cbc398808300c2058407f8da5026e06d464592db25161e1446687910252061473c93f102ca36242288090825306d40f0814f1016377c3978731010601840b080ff1b4a04dc645928b0f06232c3d880f500b204a20f0c72f0e5a46140f0468780b21e7c45d87b50d461a1c6e44753893e4f820f0c14f0a261d4c0f093391c8647cc735875303c24ce4721872f0e62020c030816101fe03d40da8c8b23e64d6c02c8d9b1b8e369c71c813700fa367405d84851c7a47ac9584d9d80b2486a6cdc75303c24ce4721872f0e62020c030816101fe03d40da8c8b23e64d6c02c807f1b3602ec246848f090e4f447564d9b829e144c99c8d9700b21e7c45d87b51b3618d46ce4d9b8f3e22ec3da80591b5d07863a981b5029e1cbc9758dcb23e607840c181af1b823744898925283c306d43a992eb1b961cbc398808300c2058407f8c8b23e63a9c3a992eb036a372c8f986e10daa0bd46e68d9b091a123c24381e11d41366e96f807f0e5e1cc4041806102c203fc07a8c8b23e6016405d879b0f3e232c45d87830f6a3a2c6e28dbb26ba36f46cd813700c536ee03f805901761e7c45d87db0f36232c3c7822f029e144c8f8867b26b231240f58423000a06a416680931b7609246ba4dc580b237046d08dc51c2d37363978731010601840b080ff01ea47cc89e91609b97053c6f88ddb1bca375403f848f1b96060c0d785211b71372e06d814f0a2601646e58db9059a19ec7044dcb829e14849774dafa72236da6ced3911b39365e7248dd08f6f394471986351cc11d4e25193e1094606d40a780610e5e1cc46f4808323e6058407f92c7050a1d4c0578183030e06bc6e08d971b7e144401981652262372c6ba93d9264a08cc1f793348ea706d42518de9010647cc0308c8b0e5e1cc40b080ff258e0a1407a92d500b236bc6e68e131b7a366c70f807d026e04a43d887b71196228c3c187a10ea602ea6e6c4a30e5a37343464e7195860cd45604dcd89461cbc0308daf036a37a404191f319161cc40b080ff258e0a1407a92d500b217bc738926b00fa06b43ef93cf10ee1e2c3dc87531b8e0b3409747538e5e121c89887529b5f06d42518de9010647cc0308c8b0e5e1cc40b080ff258e0a1496a80591b5e384c9ae8dbd1b36389c03e81372596491a6d7c1b5094637a404191f300c2322c397873102c203fc963828525aa39c46e68daf1d1d3736396868c9b5f06b403e80590bde4f3c935848d0fbe37346d78877059a04dc9344e719b3a39c46df4de9a5aa053c6ed8de51baa036c8c185210a2236e46f481832681460e0a7938d1bb206b403f8ddb01b61cb40d78deb269a4f6a753ce1f1d1f371c6d38e71859a04dc9084c8b82ca4f22222c72f0e62020c030816101fe47cc6ce8dbf088a384a41dd36726ee38ca3a9c7531c4637246d68445826e4a2a0dac14f0a261cbc3968c47036a39fc222863525f511160da81b104f238da0dacc4700c21ce439787370e5a06d4645933904f620ec7388e43094e021c2228449278e4f9a645c72f0e5a461462392eb036a053c289806100b21cbc3988ea7010647cc0b0883b005203d407f8279191645848c186351c3e371c6d381ad0a220b3401981371d1e04ac3d887b71196228c3d387dd023607b427785ef0be23a041ef83fd1d29460e8f98e391b7e060c89e516180b237447228e2f03060b3474587b711461f741ab4c8b84f21cbc398808300c2058407f80f523e6053c2898059035e322c89e92b91c3e371c6d381ad059a04dc09387b711461f7433d81eca27b1cbc398808300c2058407f80f523e6053c289805900fe123c31a8e131b3a36fc09b82cd024e1edc45187a101760354758c1651afd322e0a781af0e5e1cc4041806102c203fc07a91f300b239147568e8b00fa47ac3db88a30f42322c05d4ea7829e144c03080591be237546f28e4300fe123c04293370fae09e49eb8dd31aee06bc0d480d50cf63122645c0d51915390e0a7938a836b390c0da80cf188e4ce473891f30e5e1cc4064806102c2009c37086d526120bbc06791449ce3053c28980611bce37c49e192c0836b053c7218e71035e033c0648c4700c21cbc396873125d63a9c8f98161004e03d407f822d230a06d424a87529d4f) (ReplayFast.packedGroup 6 0x9746c5823301ae2e5410587e3119a1e7405d85991d2244c4746847f172612a422b8b9107fe3a02212c0b70e5e111489887db00de103c09484248f6b010c0789208884b1cbc898806122720c1c39787311611103e18380b725aa05fc03d873b0e5e1cdc396873104ba103c3da823301ae2e544aa8b970ab2109471380bb035a4d3a207c0610e5e1cc489c87f51a8101be18380f10e5e44c4030873b0e6e1cc436f8d531cb615644e0931104b237dc5ca82351b06010c051816d00de103c8ae91d11b42393c72c84ef19351f6e03081b51a9d1e6e3d080ba888b02dc222879b1c260c1c0948e171c26388c39d87390e6e1cc412e847f1afa11441198b928f3702dc22287ad02521e6a3ebc48725351e6e252872f0b5616b42c692d50e761ce439b872d0e62097423f87d7060e1e6c72b8d8d04662e5c5ca842317251e6e243879b1b06037c167927d1ae91e6e243830701d201740bf807b0e62036422880bb17261e6c1198235119637dc4268047096a0f8403747d7a5aa38cc6bf8e3b01ae121c92147ad82521a1e39d87390e5e1cdc398825d08fe1a1c18387b50f5a395c74d82330ab22e523dac73b0e6e097439787311b06363c2ac844f17291eb6397873108a22e4c64c82330ab2396a343c73b0e6e09743978e331afe38fc71d855908a22ecc227d3111af5111696a817f00f601846a68d631a9e354c02e80df090e0c1c0d680bb0f3a23343e287e3041608cc6a0816d1a86078607c814a816f018436a872d0e621b7c05b80c5019605ec0f08ddf1bca351c6ea807f00ba09cc9b7938b1be24cdc3eb8229045a123c6e98d77045e007401d8445036203646f3935f0b1a062c8ae8524888b01846a3845308a237842078de683c3078405b86e10daa062c17a8e6307020be20f0c0b70196031403086e10dba1b5439687310f5a07846af8e1f1d2e1a1c17a8dc7059a111471c822d0056202c3068e95225e1a7c74644459d2e1cb439883070cfa31020f0c0b7031e1b8436a868705ea1eb405b817b0196031436e872d0e62113c0ff93370fae08a4116822f005607843a9880b0c1a44ba0f0c07b0dba1b540f0880b0c1a1112227d3ad060e113c397872d0e62310461d863527411eb69b780b68f3f1cbc3968731188230ec2118c388d0f062c05bc0b700c21eb46a340b7816e01843d68d58816f01ec3438731016e1cb40428279045208bc3eb933702fe1ec43d687b4888b1cdc39c847f088a1f6c3cf82cd1c461a7c715479f8f3e19ec94647db9c5e0b343ed480b81d6007420580708fb71cbc7508e992742114462d47b580c207846af47b181e6125406847ad816e0214398872d04f208b400e80eb01a20f4c03841e180c235bc2478d4d00ba07823cfc72f0e5a31d4643842318c11dc60798769892e03423a9c0611ade1a5e3ab8d668d0f02dc251872d04f21a4a222c7370e7211fc3978731274637246ba845119320cf462d42e7803a01b20f0c0611a9a358c6a58d4104e600ec22880d903634cfc04940b7816e06c469e938a836306c46ef8eab035d06c67559244816f493c03081b103c24e2c22280b71ab203ac17340b78dc21b5417a80b70e5a1cc418386871c3e371c74b805d035a03ec1668c410d0a4df40f646878dc21b5417a83070ea61cb43988697060e1cb439882cd1b2e370c6268686889f1da422787a30eae0e0473747698ab24e8c1668e268ea70c1c3968731132e31046cb80fb025e1ed445d87c702951a5e7178635189a386c343c381191911160f0938b036202dc3978e371c72384c6df8e45091e4ebc167913100c2353c71d80d9261a35fa1c8c3ff00e1078637086d503620bd403087390e6e09fc21383910a26377c6f28d471baa36e46f380eb059a128c068808103c229fa1c8c42704fe1b8436a81b105ea1ce439b872d088a128c34b85fb07224f5c040851107ae11fc3438e7327e239f46c48e7708a20fb44ee46878e5e1cb43988307133227044e489b9066e108c73389b28723109c13f86e10daa0bd439c872f0e6e19fc07580d1010211fc3438e73273239d41c88d888d0f1cbc3968731060e26644e089c913724e8c21182cd1c3d19fe37086d505ea018439787311a9a35146ac913913dd1116213827f0dc21b5417a80610e721cbc39b872d1a9e38dc71c8e131b7e03ac16684a301a202044d689a303c311fc211899e836306c4623938b036a0782173d26f00d90786030872f0e5a1cc46ac8d5f1ade0c1c31a8c9f0a4244e20edd2c3026906d693791508363311c0a7ce350a4238fa03ac04900e904a60219218816f02dc137826d1c3902de4588e36816b09fc15140618252488c03080b703c204a2030c129016e4ce40a781b502ca48bc030891525ea35ea030c0b7025206d46c38061029e020c143873106b20d740cf80d1094a0b9c05a8dc1030a396a0a7c129016e0184398828706ba0b9c99c80b524a2367472140b78e5a1cbc8c2812900c21cbc3968731016e020c0b0802724b61cbc39880b7010601840b0801b004e06c4094814f0a2611143db8165245e076c48a444991461eb2222c12923e60a2c94440b7836202d405380b70252053c03080590e5a1cc46ea8ddb088a02148fc8283045a08bc1ac835d034e1da2222c1290e5a390c14593be83c31d4c6c340b5a52204a405a81b51b0e4e0409441b5a44604a205ac1290dc2))) (q (ReplayFast.packedGroup 6 0x1cca46ac8d90e65234646887329173235c399477991aa1cca364c8b90d91005e3bc80168ee71dcc00b476f8ede005a3b5c76b002d30ee02e8c90987303ec02d923497671bcc9724b938e0a472a5c8c707239d2c26042919094ff02148ca472b8dea1caa4f7c6f522a92776078914a8883021c22040a38102028a221c0870885111e04384468ca71cb4329422d810a08b2112c0850449089e04282268453021411449b3810a447a115c08504550c76398831c8e471bd439145058dee14122b8c72f0ae1195e39686568ae71cbc2b945758e5e15d22b7c72f0add142e37b850a8a0f1bdc28345038dee140a284c6f70a11195639686548cb31cb432c46518e5a1942392c6f50e491ca637a87288e4f1bd439343238e620c8a18fc731063d0c6e398831a8aef1cbc2bb49ad883a1a5a213c085084d265e03092a692ab01248a748b180c2359a43ac0611ac921ce0308d62908301846af483b80c23572405c0611aa51fee0308d4e8fef01846a647f580c2352a3f7c0611a891f8e0308d428fbf01846a047db80c2351a3ebc0611ab11f160308d6a8f8745940ef47b78bbe00b23d6c7670ea11e8e45687ee8f4311d42de479f8a96457a0edc18b03b51e763fb87e28f2f05fc02e82cd26611e462d584df0ae91dc607884c88ea7060c9084697a44601ba343c81910810d5e3c781af91961f0a0b0c26701ae0d5c1198796817701e406b82390076023a037c1af00de020c030872f0e6206240b0801b22a2357c6ac807f02c605948f980610e5e354c6a292a91a82350c134805b030600e4343808f0f2223343ce87d70176358c24691311acd1a1e030822f04664b7c6a741af835e01bc8f980830e5e1b8436a873103120584013930905de0e0498a467f84be0394151451380520f32254c083032a1dc20d7c06f01061cbc398818902c2009c0d784278e5a1cc499041af8e5e1cc403780830312058400d80ef23e61b8436a82f500c206bc0368d58835f1cbc39880830312058400d80ef02ca051428991f3035e0b9e03681b580c2355a0d7c0ef070201b43d180610e721cdc6a68d5f1a8a353c16684230c6a06bc6b7842708fd06be1738c4480df01bc99c81af26e24e2a0d7c1af00c206d46ac41af836a06ba222c18b05ba04d20d7c4a9060e06bc037872f0e62111458480611b3a44e2222c0611aa61cbc6b784450d2d12a603793390fb506be03793390e761cdc07784a9262206bc077827b054112a6077827b071e0a8a212c18b01a1103e01583cc871f01841c08d56841702ec3d088a310e616720d7d20704bd02de023918680df02dc03781af04164e2c030840f1a8d082e6ed872f2262082c6f341af80de379403f80b71bbe375496a81af1bb601846a3873b0e6e1cc4988840f1ba6376412c82311ce106be6ef81af1bb601746f5934d00c2351c1af93111ba61d4c0948d768417129439686ab0d1a17ec6f7406f816e01bc7398e4b071e39fc10586a327e10e3e70e8e4b00c2356410593f1071e4c446fe438f894a01ec212817d071d10960d480df090e099c02e93c4841739e42ac80611ab24c442078e4b1bfa1cec39787371c6e09641188aca83c31c04459414f808e01c2037c0b70e5e10940379131029e394495d8e96829f02dc212872f00de44c40f0814f04151116898868685cf0cd43cf420b816e109403782e709521cbc89881e1036a1a1a0f0d2d502fe01ec7308e2f1d42017424380df01761e7446687c50fc60784030840f1add07860bf807b1c8a4d2c0d6820b046636540b681e11b6d0b9e397913125aa05fc03d84450cfe053e0a7868702524c4407480850e761cdc396873105cd19fe03d817f25aa111439791310cfe4a9439791310d0e4c44247835f02fe01ec094805d0d4636343a98e048d0f01843fd467f851a063c030872d0e62354c3db933b01d2272425080d0888b0d7c3979131031e01846b78e611c5e3a84988848701be383c3fa82311c8a068c34385aa80df10940378d3f1d2d01be2228425016e018433f806f0eae359c207c0e9010a1cb43989311081e01b233fd2d502fe018437086d51ade38bc75680e900ba47ac2ac87a326220b2c17a8e0f031606a40d281e70b5a1f7c43b88750b39111621280b725aa05fc03d806106be11146af8e1f1ca23a44988805d23d638043a981291b15111605b842500de111433f81290d2d19fe042873b0e6e1cb4398867f01821a5c98882e784c20b9c11547538472035c8f8469780c21a5a222c14f06be4b540bf807b00c235bc756931123d611140948d94888b383c06b82390fe9053e04280610e5a1cc46a980e92622053c207c01d00864c8c115414f80c201b46a9406f884a01bc094875280df02dc0378425088a103c0a7406f80c2354c719806f0f591fd6717805d23e11a1e02e80850e5a1cc40678e25045208bc8f6467f810a1cec39b872d0e6248b411444a98dc21b5439687310f6e4cec7308c8d0eae313472d852105e91096254872d084a0a1496244a98e6e1cec05b872d084a02141428731045208b40dc826101c6113e25180d0884b1cb421280cd2711111605b8445081e19fc0378686888b1cec39b825d0dc21b5417a80610e5e353c7198e131c7e36fc2ac82cd089e2e22212c0b725aa05fc03d8061084a357c70f8e3900ba06b418381291c7239440308d5f0e761ce439787370e62) (q (ReplayFast.packedGroup 6 0xa0c1a952678c76499619881ff0635496e43588e710d2225433e863924af1af43ac52538a82151c1e342a581ca028a14fc2a501820a7a928d19b1039493e0b88750a49b0d1415b831aa487442c3ac52418b9e17a291fc5b31106239a91ec7630ea148ee2c08502a46b19f43ad522d8cca233a913c4d923a1488e141835aa4371bc445c521981ce132a904c39b07bd481e3138722a40b179c445889aa3f70b1c36285ea879f1bcc45c43c5878a007c1e751f391721df435a51ed81ce028a8f5c2a9100e0b0a8f4c85d11a9473e2c885b2a39715ec26c85049cfb197c73e51958d8a179a8c8c4d70a82141231ec65d0c79462e26c8508a30f0cd4187518380f201f411e517f8cce1de28bac6671ced458e0ae8178908b211443e51618e1e0bba8afc4d70a0d457645c88950c7d456e26b8504901f203c8cd92f0a2ab086c190463d8cfa18f28a7c3310639452e2be843b0add44f62bf913ca28f21dc421513d82ba15c289cc5910ac144be03d807f1cde134c433912190b213ca88fc6f92345401e14183589faf22fc8d14faf895e199c22e4ead823e1422755c4a70b613a9e26c856e9d43057474dc4df0ae13a6619387509d2f4c3c1b14e9583420674068423d852608f2748c89511713a3e10d86529d1b21ac2b14311919e0aac94c83109d17086c18d4e8185560c4273fc1b9044d39de03f80791ced39f603f807d1ce539e698291a29cef12bc22e4e7590ce23048d14e738ba218fa737c4d30ac539ae141831725c1399e03f848f1071398604093b09cb715f42ba4e599d464fa41ca914c9caf037406a80db1f151da60c780f10ed13946924878e9c9f00dc06d83eb00cd392e2ec86509c93041497e4e458b4e137c2b74e438cea120271fc049228d38f60c182cd024d38ee26f85790b3e15ba71cc0d9007a115c0494e3783160dd40d24e35827a3e8a719c18d034938be20b80729c5703cc1504e27806a019a3dbc5e10f6d389630186070dd1388e13f80d09c3f178c3744e1d9c3a04dc09e90069c3b3ebc09d8fd69c2f16243a84e13873e383e1ce86e89c1301f413792269c0b48340f44797859a1e5c90a81e69bd309f41b78de89c030e1c1bf875095430f5c5504dfd892a0f7a6fbc4d70a0537c613e80ef06ea0a726f7c1a926e648340f34deb881201c26f4c0f30545379e1fe83de9bcb16fc0d2437b86f61d426f0c33d0421377e01883e708ae376e0328dd9a66602426eac0550799374e33886569b8f0d641ad83291b8d37461ba827d26313736138926c9b97161c3a84dc9860e09bc0d787e11b9200441084dc9860e05fc0a54dc7856e46026e2c34901a136e60cc8db8992306ac1068c9103a9370e34a86931b83176432b4dbf8a86135c8e84309832e0c226dec399079536ee2528d7c85d30ba417286e89b730a2c8ad4db7835e05326d7c2ab0615369e22b80909b4b0d7c6b14413882645e26a3c0531a8d368601581dc9b3b0b0c3ff881b06c1366e8b281dc9b2f1254263437386e60c0a6cac3730ea1363e94c88ce9b1b0e4c1e34d8980560f226c3c3ef00d5360e277811a9afb0a2c34a4d7b835a48dc3f081e704220b2c18283529aef13fc1e74d7580ce35be9068c3a9ad7128c8994d67808e01b26b2c1e71ac70b2c17c4d5f86e20be26aec67304b135660cb921284b705f407d92a284af096c3a682569aaf19944424d5385160d626a7c6710ea135368b485ea9a970c141af83529a8f13fc6a2c3930795350e339825c9a830b6c17c4d3fa72e019a69ec7331a77208c1b1439987320e5c3744c9f85160d6a64dc783193349249514c918fa61f92646c7810eb1322e46a8c75910616c2630c26711bf035c01d823911bd316e07884c6989b212c46a4c498fba45dc0974c47845e4682622c70f05d90bce92c812e85d70bac36d82f2988303ec09748df80f249920b0c07902c106c603c81b091b7017462448d980ba382246bc6fd2599234e8b1852491a30e6c8ba48cd80fa4cba465c0dd1a750b3e13982ce918701e499a48bb8dea45fa45bc731231522b603c91fa914709b493d489d80c244e2033c05900cd018e02c806280d30164034406580b20192035c05900d517ae37785ea829701ec0a541e780ba079a049c0790125083603e820c829b01ec0a6415380f6054a047c079011d10ae03f842a83db01740f641e980ba07a20f5c05d03d504be02d812e8257016c095412d80b604b2093c05b024d10a603f8428885b01fc216409180f20242163c6f3058d0b1637982c485931bcc16444f58de213d227cc6f109f113de37884f689e71bc427942c38de60b0a108c07d042110be03f842e8e2b1bb438a47198dda1c62278c6f109e1083e03e820e82a301ec0a845ed8dde17b22f3c6ef0bcd17a637785e88f3f1bd43cf4897918622da418c8c310611efe46187be9117230c445488591a62342422c8d310891fae46987ea8edf22ec3b747d391761f4a3d5c8bb0f5520e64659378904b232c41c4823904a208a40ac8251029201e41288068fe720943f947c1904a1f02441c885110521ae442886a90bb221442e484b910a212a41ac88510692256456889c911b22b444a4849915a2122419c8ad106521e6456888c90ef237c44b4819903221e2429c81910a520b640c882c8fab21dc3ea4861914621823b5c8cd0ed5209e46688268fa323343e8473391b6) (ReplayFast.packedGroup 6 0x1dc00c80850046020c518899503be073c80b8f6920b640fc0a38149011a022c1008203083d0c2e06480bd010e02042c3830b147219c44b1430b92f24dbc331820511720c2c3d1833126c20cb41c4828f132a28c40e7823a94071b244d0897911f20ac450886f11406289c3348a35144628e2849c7030bae22ca51ac087010a19c432b85cd0bb222cc3818a34944f021c04184d109a6396c50d4a238de20ac419e830a9407032405e84cb1405285611c8f78940723f436489a1144e27f45088025003212bc51883cd075e430a4d4c087010a195406480c7010e02146e149a1865a26824d3c4ad0d59268e2e786ef116526863b188fd018e031405e835d05420e224cfc54b265d266e04380830afe15ca47cc6c911fa26bc0d188f9134615fc99d48f98ec62e4447c4953a54216ca47cc95313420cb44d38763019202f40128019265e23e42a5899b1352162c4cf84c7078e12ac1d490c293531bc44d48081010605e40888901a3d24e2a402c549265d1b2647e880512021b224f9d10b0eb5240e0438081004a006433893948d93068c4d389030346280c4d382b10dfa1bb40438085121614cc894874b0b1615fc4f98a1509a61b2451182050846424a364c087010a195c50f85cd075e1b249cbc85d09e144a61968a298102008400c8083140f04840bc497d90ba1b22481c6fd03460cb404080830b1205e4088898d25e2201c4648a28920320144be89030b5a1bb40408083065a16240bc811112021ccc4428807117e44a497888f69203162406480bd010e020432d866f1202258e240939308fd240e4be85ad120614ac4b14903920619b450349638dda021c0408963110616dc2539109117e221432d866f12024d3e2c5847e92fb0cb44be49638dda231c46a9109135120164a9880512a6162447a86ed0102020c19681a302f225b40889129129e22fc3ff92f0900b253c47a82b10dda258c2998119058a2014403885d119213cc89484d3269d4e56240847f097a0f2a9c9c3bd09994e4616288071192468a9b3c081003202140119366a71b0204042935504ad4e162f4919190f2200a514c71513cb186430a861f14520f5c4f2504985520b127c3c11102f13dae2c0919092fb1bb44d4897d11f24e149a04421a3362eca20fc41f084248924fbc23504623e1a4f5d1671765270e45f87ff176526f67b58233209123f647e82fe933317442f449038dda240c4d08a03260a44a2480c66d13ed23f63b1832d06e2068c4cc891d010e0cb41b8806f03460e043b186f50102020c47e85890ea205e408882a9058a466c4804937884618e2480c65b0de61de247ec081004200640428083024205e43a5858b0afe097449b82a9120223f44de89c3127704641629379271524064f58901127527ae9788933023223c2480c6f3100e4e34480811913d64e444b14901900e240447a93918cde1cca9c6c8f1100a2174499938b8a5a4e2626984f29333020401080190106266447c897d134e1bcc1559385058a2014403885d271204844d081790a5a15fc27984d313454e26043806f0dea16243a8865b0e654e160408083022204640bc858913414e0e04380830af64dda9c0c4f326fb0b149bcc80710bd4dde26c8574a6e30a8c12b536f8de626529b0c76326c14dae45c877d0d594d9e0ee825e915722ac45c5361867a26ba9afc8b910f2179a9aec8950c754d6e12e9359818e02f415153558032008c0ee53539d2218ea358c8b90efa1ac29a7c08712d238ec4b6534d8cca197451642d185a2238a9a5c66711a94c564039314935319b44d45343899a11fa9a0c2ab23494cfe2c8855ea677021c041933789be15d299ac08101061d2c3a692ff02f14cc601080c502694cbe3838726a65b225c47153258efa22e2991c4d3224344843bc5321a3d213c298ac8c90e294c4e14081bf03ed4c3613d91e0a617013c051530196922cdc1d58b288617198c10288cf25320c2a97dc1c5038e1ba297ac6e9038e4602979c86510fa16ca977c07d04ca47d26f3c3931bcd4bb6077838105394bae22193e90afa3a6a973c273030e49b20e9c1a903a54b9609d812ca5c71bfc3ad52e181de4b6e0c680d0a5ab0e0414f52d381de4b460c780d0a59b09e415052cb892a132284cd09904f242aa920c66524814b26269855ea58f138428f839f0dd14b162e885eaa5874a74068808323014ae6228844d1e853eae7d58300a0274c148844fe3852644aa7d8c6af0efa23127d5c707031a4ae270ece1d1f5604dc09e90130c6a3fd27d5cfe302763eac31a8fb09fc73f0c31a8fe2a5833d2409d8f32a57719643388440a57306942a4876125614ace3b087070a924ac617c8726a55b03c40718f469ac70dc46b152ab8062114404852a98ab210a2733c2331ccd4a9e02881209ccf023c98b932683fb18240fe401582fa03ec0a5400b891e18d413880d908a202443c787e1104a10ac216800b002a399c0a38210a54b4ccc04752a19106235294fc0dd090e48726c1c03f1b054a76042828301a14a6e8c2913f251b19c4329528b87d214f6277853c8f530fa427787a900c94a2607b80fb1e6949fe13e835a8f531ea408d527d8216475a90ec05b243949ee02a81dca4e30154016526f8bb61c34374409985360cac33a809904b91e7613282970f3a4c9a935c265035608c4106520989364822934c193062e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4740490d894a1fa614280d088bb246c379865b189a246c486845d290a27d432d8e7703461fa222ed4850b1a27d4379865b00f601fc03c89670ce6280445c88cf1092202473b845f0ac21fa41d283af142e1174a3e8a0892cf275ca42858d13ea1bcc32d807b00fe01e44ef918312de22e44678849101239dc22f85610fd20e941d7896712c21504a3e49df8de6196c88b49d7a90a1bcc32d89d90ce6445c4eb490d921a246a4ebc07900fa256c2a389d688bb52144fa865b0a821174504490d93ea1bcc32d807f00f2278c45c94810de6196c45c94850fd21d2c39f84a70b9615044fa84ad0cb601fc03c884908be277c48686f30ef223044f3490d875e24324f3ca0522fa283a4f1c9f50cb6244673b8849079d151e0e7823e88bb11742a389e688bb149c03f8079095a0ea422e884710b213e408c8910921b149c03f80790a8e278c25683a908ba211c42c84f9023224324b7c96f140319cc51547e993ea1d2c32d807f00f201f4510867312d628740e7823f0fda1fa43f8919b1012212c22f83a5075e2804a44850902220b22a44c07b00fe134426c85631425521e0ae9454a90b01fc03e863d0cb6520e3798e9093bf15442a689e3075e277aa40c84908b927d6a4086f30cb627d43388a2b1d2201fc03e863ca903520448b86751259520632d807d00f2073c11f87f30de61ccaa3fc2b705d951f626c923aa8f7230497b547984f607eaa3bc329063551d616a81f8a8e706dc0fc54718cca179a95dd2bb0ca53eae1b88faaa8df127c142864d0d2151b60cc85aaa73f06b49cf546b90ae13caa34c3af2589519e32e86670cca340aa32c6691785516e30d945aa8c7186c30b861f1a695186340867d19c9517e59a861516615176597945b8c3e2d9a593c3af075a2c9aa24c0312891516690a812ca8af06a413981e6a8ab13642b854538dd20e64a28c5dd0059477637c91dd0eb1513e1c6844d085151361ae835b064a4602a25c5fb27612c260df8b08a89303549528062a88f04342b691d6a88b04148fe54438ce2177c21c86508d1f007c1ca93bc8d1b1a34067868ea883086c12c543f8dae1b3c36e86e3239a09ec0fb543d8cd6179a902c6fb0b9e481438a543b8b0e1422a1cc4d309e150de3ac910d234550d60d493c8a86704447b552a1a54216da977d3270fce4bbaa18c2cb24d150be1b385b711062082a16c6d90dce0bd2a15c0f7254550762c4941ca8530a4c1b3542782e61d42a12c6650e65508e0d18302a84316248ad4357807e0d5aa0fc587283b135c28447bb84ce09b477540938472024a1c1c59d10321eea1bdc38306f5506e0d481e68be71a042f95419900e0b22a0bcf6b0999505638a91c30589000e06d8267107248743c1800300c5504e910806ea82306b446d540f8cda073c164940da32217b293ac26d24e9471e8e392f6a783135c91d49ada7821fea420c9ad1081502e0ae82b7063950262c38df6a80f1b041625405917e500e3ff9048a80309cc97453ff8ffe0b229fec58722b54fee37c8758a7f310ec32853f78cea0284241521f82fa487a9fac8bf27e71ffc16143b5806e01941da88270f094fc638482f704054f963838724a7c7046427c41e5a6e61e0c0f288389b3b0aa46ce53e1a4824f7e8c882c2989331240f653dd8dfe4f72921d24310f531d663a875ca7bb16c443d910b27b71a043ac4c7598ea239a9ecc337235a4f5e1b093d1904623a29e7c7ff05894f362bf8750a7974de497853c984ce236a9e3c2b7278b0c9c18e435781b206042ac8da706ae399a9dfc1a904ea07a29dec121276b1624281539980864e629d9d16f07bd4ec625183dea75f176432c53ad819a030c0d253ab88da4e9e1ca84409ccf03e40a647cb860e08cc3e5814b0006004473347cb8f961f243f38795119a00140475125865244920a9c55902a5399e1328e66988305f462053a580b606148fa53a389c20e8c37453a1817a0e54029802ca73f09b40f6539d830604ba9cdc57d086639129ccc0e100e1130e2a384c30b954e5624f86490746110a9c0c8b9112a18e29b7c89510d14d8643b87fca49b0c94926520783ee008c0685205917e22242f351fb8e620c943a8519589ae1c3c374517d8c324bda894c76522f9416e3849206a02f153c8e84e05875a381427a86c30d8e17ac8c882c49c0b216c42f8879100e47ea6e0c3ad146b17442f34a278d7e1b049c04a2389be48242b74a1b831a4a7244cc65d0b22286c36186bf113218e250dc5910cba496c2ae44ed8d8613b42f54a1188761202230c8b910921182501d19b1116465416249fd8cca19f42e892050c7115762c8855c93d719ec2eb863893430cbc33a80a104b9144e00d851292c70cdc1b14921810e02146e048f9851e1aba475c6f313d5022e47e808b11d61c1c04548eb8ec6080c393854b0c4d022e312808a883f41a4839863520f9022e20f808b065623f40438081010a23ac3398657127e097412f86550b9a199414781cb0cf21abc36485e891d7250c06480c7128a1a4433d90da8d93222c454441f91fa183c20f86c9040623ac4a446c9883e1b24475c61512851b263838948883f107c38289e51291107e4f288fd0c1e080c4a4430b8e0a080e3b1872484031de40a4d19b058502367028066811724840d186c9134223f447c82b114060c2c4fe9383143625e447580870102) (q (ReplayFast.packedGroup 6 0x56d614983290fda207488081ff2a260c6aad9c6f32b5d3e1e37987791172466c3d182c7047e02247c355b18dfa5432ad7c88510360d9aad6c731005a0af4a2955ab8a7214d454955a9ab4a2f4c695911b839e186437c911aab4f0e5422355a58cd219945eb53f399762f2c6908c771b3b0a4c0e78d9ca2374bdc88d88bf0d8a4fcaad1c86b0cd62352ad0c591250947ae0e791eaab031cc4ac0559f839e55d2acec1cf159954f60e7953cab3715142815599979a54bc63c559798f20cdc65e55958b222822ac9c1cf2ad5564638685dd0dd1563e0e78ad4ab1b1bb460e8bf318462f942c886f9066e4a12ac5d181063a0a0c113548b8dda522aac4c6ed1cf1561e0e78acaa79f04449e7558586620c7a6fbc5271bed560e372831a899f133c8d15581856e4652abac7792336222c16395750bd555fe02983c8aafb0444824557b8dda4fdaa45d50d0ef21b04a455579874a0444a9ed53d143955de38594529743197c5d05575874a04442845385a70a0b22ab9c2b7069e0c6aab8c70d28a555be2bd84d92adb01540288508a29f47140a2914eaad71bcc8f5512b866e44aa4f5c68513d6480c97155698dea1cc415b87090dd1559e8cd952caacb198c4425563839e0cdc6ce5561851e0d9aaabc9eb2406555aaafc66d11094e5e51a9397111d55760e78ac2a393162c8e4555ba2d228d2aacc11909e544963989124aaaf1a1437f8758aaab0a9c932555389a64c82aa8c2a91faf22d47eb44ed89da22caaa7c52b2a75553608c943eaa97051418f5549839e54125d0c6631741551e0ff8e729c0b14c4702537da6fa13e2a8bd517111d551615b924d068a1c2417b8b0905d9550e38482f705d94b762e786fb25b9550632f866316f5470619891c0aa7f129c950553da3220b22a9dc6f92a1954e615b870d05e115b62b686e8a6431bc499053f5a7ea4422503c097140d54de92882c8aa6b15242e555338d0a30c2a87c6fb2a1d54c615481e0aa5f073ca96c2a90585117e1d786610de223543bc915d1096222c22f82352589277e2bf832913bd5066a0c8732aa5722e444a89eaaa530c9491e55218cbe54828f5d1eb0e65549e19282b7068a0c72a92d5250cda19ac5dc552597ae19bc6815523839e4b12a90c6630cc22edaa8fc3371a7954768c882c6aa37124c2e5543f944e50faa63c337298d5466330865f1a09545e42e84f8aa2b129c2e5551386620d82a88c1cb0585543e3098714a40b19ac902550d8de639e28f4d1e909f1542e39882b724dd54261cd849b088534ee69d88e8a5070cdc9415507856e0d4418d55058ba2197c8b485e8a7eb0aa49fa53818ba2197c9c055038e161ba274cc7311d310b9e1c082e6aa03124c26654b5a96a468aa7fc08709ba140c282839529fb0474016469b8eb21a6c2d854fba7d2124c24154f9a9ee337c29d8aaca9ef14d429c8a90a9eb03341ad54f394061de2a78c02927d153be2c383c31d5953b6195923ca9d71bb43778c2ea9d30cdca4654e784f208b2a72c027005208b406793e8a99b032c06694cca9c70a0ca70c19306b1537e07680709d03051474054958cca5252a6ec029003e0482a6dc17902220b12a6cc2a9058d12fe25f80d0a9af046416254d58dea1d843a854d389c200b2739c65f1ce5534638083370eb5469e8d38daea6831bcc9a051c3a5e2470c97b54cf893e0a14a66c22d00564fa273ac6f90a5639d4a59547ba8f6238aa1fd1a3117e1ffc42b943ea9971b1c27954c981e21332a63c77b2091501e4428779117e466ca038714a98b4e8c9f454c38b9e1844332935ea98347a427b54bf828a0cc444b82a7278952f690094bb914e1ab2a5cc4b10d594f6e37f93daa96f466c16454b5a7fe22faa59c4d30ab952c601682bf295f138c374486389a639bc43184f0a95b1b8c098810ea95704c4271810ea95349441b354a7a2162822a52c01f03b9528e14d8260a47b1bd491e54a181960692a4fce81234e2ecaa4ec5b70d520d9a8eec67d0c324772a4dc3351b5d526625e85510b95525e8859488a3bf19f48ef54958c324c12a49c055090552461df8482a80b5014884548f8c7a19f444a88e50eb5523674b9108a917466c16254898d024b8aa43c18901a1521630c9481910a22fc97b4e918c7a1974748547d8df2446aa3ac7070dd151a613c82a2a45748ac130544f89f24de41644dc18c363702a20c1bf050208b20d8c4910361457632f915ca87f13cc36382c4a2bb17448ae53f78df239e29f0c6651a6d4c169828718a5cf18449f047cb84d21f2a704c17f1c11058602e8160a40b184c90245f38dfe17ca4fbc0e900e526f64fb89bca5c30174973479784e61e5a962c65f28d1498e33994409c6f03bc71b40938076024a44cc67d1131054e0c081529b83197c6e04a118afa28428cac6f72329496e32e925a83a700d40e94da781b2369a920c0f32595460e13e92e09bbf03646ef48cd84de2332461c03111854446376911093c715fc4f1517d8af6521a88bc1c128e93a86243944e9cef162c9fb4c4d84fe4512481c5831205287632f92c4941f184492041fd851207f2504c337235928160cc8c9e940315fc75048ad81aa22b24fac07b0e5a1cbc03f92628bf317e4a1f48058ec220124d9c2811365279e751844309b20e5428449e382ba15ca4efc15d13af15c4373918092df150c6fb496780f6) (ReplayFast.packedGroup 6 0x186c43c8ca1143a4b143cf83a519661d04acd4bab895e4a8255cc67d14ad2406480858b2b4a586caf58ab9175630b45eb86f325c52eaeb0d83290b16569448095eb1572329433e8cc516f61bcc52b8bab1b7e2f02662c7310652162cad28ca50cfa164438386f50526295c6628dbf09ae1514acd915b023a047c1dd96692bca57a4ad6815524ce4becb14964f0636183c09a82db0e513316ad98c12994b2f2460e8c4b852656ca55cc7070dea0ca46638cb917e6164433e86f3110a295c4708cb52c3e4f6c26b85452b36456c08e811f18963314a8595ac94af164437888852a96238492b49018dde162cad2890114ae1644a5c95cd12ea221446788e1101228249ed8b8d056e2ae46528bc2ab9b295c19495a529971bbc44288cf11c2202443b8ba2a97324049c5c6ef25c70a4c672d5a52b5d2ae6383858b0dea36fc26b85452b36456c08e811f077656b455c92e319c92e8e2c885d10cfa1d7cae6875894af586c52b8aca970714b408c8779234a2164a654a5792021bbc194858b2b4a586c3998a570fe6307c0e7956b220231dc540c1ff056e0c6c1988fe294af1bbc33e93810482073c57149018dde162cad2961b2bd6240452b8b9f17462dc42c885d115022e7408c966327162e0c42a82b710123296b1b84be950319f42c583291b7e1514acd915b023e2e6c1dd94b92bca499a480d5eb0dde162cad2961b15021644652967b17ee2a1c08c8900acf7586c194858b2b4a57ac5408591194a1bbc2e8867d2a9559e62a58728aa97164444288cf11c2202443b875f267e18ec198954aacc7134c27485910e02587c4708865116a4cfc1538145097d32962c595a5194a2fdc65b81cf1b7e566c65383a50c3645aa652c6ef0e0e162c37a83290cfa2c646df84d70a8a566c8ad811d023e0eecaf295ad24ce52e45f68ca50c225522540c6ef19762a045f8867d039e598c659967782325062b31cdbf2b3632841d2861b29721b2451a54b98c3652e2120c41d05261bbc39987f30482022488088b910f2287431a83a52cc61ac2b3ac6ef2ce559a6383858b0dea0ca426b959b023e59a497a5673910a59c640d9428ab4b1974ad2566f911217ae1d285eaa487490c2d9566d839e3e1ab35c5d10c7556e637992850d82469211fc1cf2b7208fab0dc57f02ba1bd419487072676280426f85a925ea0adc8ded1bd2c354bd639892f52b1559a61dd95e497572eac9718a60accf073c4ccd3df1331156e2ad86b4a20f0a4c883881f06c1599636486b4acc7129c23d52e389624b8ab30c3ad0c36134c9cb535d917217449ae565f8de62e7caa48cb8acbb0d8c928d25105892ac66908bcb0bda222cada44bf86522ac4ac544b7896e12fa9b7ce6f26de18e29bbc1cf040147ae531952f14f1300e2c4815d26ed2eb662b8bad23d6300ab2dc1192c1d551e21183af2872218c42d8145112a551c8c05659895e47cab2bc6ef2a91595617c899eaca71bbca8256518de245a4962564f8a4a593625085aaac170074013960aac9712b422c544f8232513ab24c2a91275591e2578caea21f443c8d156458a6e336240fc77d103d590e2988bfeac8303c40d280cd099558fe1498b18ac7b0a4c58d563b893a3a8ab1cc67d1f6158de0a2933e8d630a4c35856359012157ab19c01d004e0482b18c86710b250e2b17c883115d58b60278178ac572c2416c831aac170484b055223a302488c18e56298526441c35784b128c1589e14986ae956300740138ab0ac4b2ed488e8bc6ac472b341498b1cac4304648d24ceb9a1644746755267914e2294900910b0eb21d7c35e9266ac3f19f43808758ac3b1c0433e8c8cac370d6c8ce5619910a23843af5617852612bc33e86b0ac2b1274221488d8b1a278a2fac8c5111a17d2b09c4a70b1a16c2ae4c5910cfa5722b08c1192715583e15491a4abbb06e4aee560d8a665532809d01317c11dce424885a8297052c3e48772a247448c964560b82f2038c05155c7868a571a889c4d32225582633e86acac0f1ccc40382c30d8239e299fc4d3267d5816295852f0a662a3ab01caa30a5a14c467054658cba5192b00d2ff226d2ac609095f095472ac454a8529154556fe06295bea687020404380bd01924d0aaffc0832bdd57f6af2831aabf7072410e80d0abf3020c06280c706b657baafbc0830046562aafac0f123911d4e13982cd026e036c3a9498d931a57a25fdc4af09622feaaf9c4af0d5957c619495e1031a0c72982c6ed260957be18e831f010a5792af6c083010a0c7aaf5c0bd018a0692af4c3292bca00b4af3c1592b15579615e82bf0059578e041808102f14a7e03f929ea34b1bcc8d255e182f2038c0d255df85262f6aa7dd4fb0901577613c8226abb707fc18f55d9919e202488955d78df24e42aeac67d27f5574e37995d188461572ae7c42311314b8e29b92a08d0b175c342926725c5211622c88450b61573635f83310c76157caa5c1ff2a95572e32e9524ab931e049fd55c78e1e51faae2c2a705854f5e9eb875aa23b19f4211911d2b6e18e40ff83310d860c7c0a29112ab87108c74888b9119e07fc44a910b06360cc4adb4fb19f624bdaae0c5892b37135cacd55bf819606648ce455d919e202445c88950b2244e42ae81450d861afc31f92852b0b07fcac255bd828a158aaddc81d06cd56e6a5b87ecab6f19f431c86bd0eb5))) (q (ReplayFast.packedGroup 6 0xca40ae91811612562c45b857f2bee582c0ae952717d60ca48c081c703fe0c741a4819f2bf610cc4a589e2897f0ad40a489d70dde12fc4598b81179a1de4603c8592c222992459c4bf02920ad44eb86ef0e66201c68f82a7056e314c61286ef119e202499f814509a61ccc40383290ba2301c459858b0aba295c38086352cda2faa68fc14916da1bbc0a489d7056a233c43b88090e66201c44288e1097e0ca43428ddd1a3e301c67c8c0d1a0e295c99f8ca52a921c3433c81451612183c30681c72b15347e1948149056a275c25f86ef119e221440487330fe6206c68f8145267e308465e8e0503fe46d418d4e05839e440268fc149097e30b419495f713ae460445b958b1612347a6eec6ef2ba23496b2881cf1841301e612845f180d347e2e886ef119e21dc194918103fe18ec44288e1063a0cc40e3801d0d0a162c5038d1f06a257ec6928591250a1b04b3683dd2a6534961ee8d249a3f0ca418e8d1b831a488a25fc4bf1a1715fc0ae83290dce0adc89e933b0b5246f225fc15d0afe12fa675c4e124dd275e336865f17b521562c891af10a9252e2c683a68b1f15fc0ae870105520ca47c3928503fe16344eb43a78cfa587c901863a856b052468e86b11a260ca415a94cb1a1d0ad60a48c19065205745e281cf1a3a1ac43778885119e5524ab588e110ee183c63782b72302562c34281ff1612071c68d966b0e1a3772159c52b0dde2de45bf894d12962dc45b784d30ba21bf488488bf118e232442b88b51106208ca1c82b3056a0e9c1d8876f06ca16cc2db85930b1e037c148926c99b719b43779013039e581a629cc332a5e3222612c66d0dde30848b39598983730cc6678d9d1911301e606952f18c92f8e412878e97af19b43778885119e541445388770d5e08c4b354bd3835a2a9613292ee95031bf4aa849f3943a229627782c88d6319b432f8bc288df067c068420193e622920a4c6b116b61ac40a48c2708de551463e8bd3039e19b415486ef040111be358814919822f4c6138329039e19b437788b92ad61e8c63e8a81220105260a4846f0dde1ac41948aa517ae2f1c5da84230cfa4e025ebc5892b360e9432f86ef0652233c45c910b101221dc43c8a1d039e306c88e8c06954b197c37788cf2216202443b96250dde197c45c8879119e21dc404910b17ae0adc5f18aa51836548c67a4be38cbe33aa5ebc65f0dde22e43bc887923362f5c5f192c508be073c60d4be3980e54bc62e4bd797ae3042552c65f0dde570c59d414988de1ac419493352a8a48fc56687630cbe2a945f181cf0ec6197c37787792a920524307861b05521e7c6294be38ba2197c3778be3182229b438084d3119e22cc8fd910b10ee0a9c5ff86850f3e18846124aa5983631c455281cf05521e7c97386211a3d2a9660d8aa519b6342c0e781191c094cd63588acd0b161ac458e92e3039e2b92971c67d0483197c3778241270147ee32f861b075a14c49cb4c2d8652009caf34bd7977e54bc634446f8d621bd4194873102ba15fc383933b1402137c97a858d0b4e16a43c882a7056e1074b0d876323f654240cf846f01a205e41a38111063e07fc739889b112a466c47282c52c3e2f8a53ac88b141d1ac6358954514ea2f5c6168c83156a0aa4971923f1a4224ec68b52e3aa8a320c61682a90dea1d8ca92832902ba15fc26f91fb0aea5424237817923d704448d24bd794ea1ac4aa287630dea54845eb923f23d62b9a91fd5450ec61bd42c491fb25c619da8f5c6f3110a238419491eb0b222ae4b0f8c6aa3d731cc553965b1a19340e2c4926697af1bd435887632a4229d43839545065205742bf933b1402137c97a91fb0b1a169c2d48575054e1074a84819f08de03440bc834702220c7c0ff91a5247d29d635895450ec61bd4681954b14ea549437787072a8a1d8c3bc919b10b252e48f58bd70b121514acd872322b60e943078111140547aeb0891ea97af31b4a978bc294eb197c377876306522f5c3bc94cb23364cd453a81cf17122974a6bc2a929ad29d68cd814905920aa408c8a74a66b2ef499a8c66aa972bac32f8d030652532c5714d038d621c1c3b186f5065205742bf933b1402137c8fd858d0b4e16a42ba92f50cb610741539509033e11ac23780d12b8205e41a38111063e07fc8d28d02aa43196c8929520aa4b196c8929524a97331dca978bcaa66b073cab352e38b161bd489287071b7e135c2a2959b29de1c8c8ad83bb0c4e0474ad680c5266a593a933c54522b5495e310879ea47f30b45f2863d2406587a681caeb1ce6227c44185b3198b28f4655c52d15c1302e91f875c920359ac901875e8d630ca4b0d89012b961ac46058cab198a573c5b24cc58b22340c60486f3110a233c470880910ee282462f82b7197332940ff867d1967495c31d4cabab962f246908cf7183a1bccb0b4c0b8652331c6568cb92ba21bcc5f94bd78e0e1bbc2c485452b361c8c1d2860f2ab5117e211845e977314b42d946b18dde2404ae5961b06522f5c35885912996302c5dc84af1001302e3778733119e1fcc40388091816073c88081ff2b8a32962c8831b23020cc40a2928519431afc2af4c0b910a21f460584af22a51ac6b0d890117ae572c5658b570dde19f435884af16712f5eae58bd70b221bbc19494cb2c8e20025ebc6ef2b9632ac65d8bf1173e073cb2f88b90c1e) (q (ReplayFast.packedGroup 6 0x163c5ce852b15c12e7655c858f0aba0a9c2e886ef0df22b8c57084d31fad2ae62c7855d057a1b9c194815d0afe28042ba85a7173a176c08f8ab90a4e53fa55cc15d0afe15d420e8a010b1a0ca455c4b9d82ba15fc2ae86e70aea1074500858d0b1e197c5ce8aa18a6a14e42958a8d2aae2a825cec65f0dde254a55cc6f9234622fc45e9201221639ccac291c48567163c2ae82b32bd62ae42c4865f054e1b9c52e8b878a4e47ac2824ab9857e0af43738a5d14e3162429385350a7214142818a67023e279e1dc802c85671574685858f0cbe0adc15989e718ce1644a9d852b173a4a0c5c349e78566157432f861d854e1872159c55d1a16163c15b89e705662dda4f3c55d1a16163c32f82b713ce37742958bef17be164494149e798a6303a30ec6ef26ed163e30e858f056a197c2ae82b7054e1b9c0a48329108a2e3c5e685910e02279cae98bba93cf197c6df8baf0cfa12c430d918c908b16244f3461d8292163c61083290cbe532a2c7c61d056a16242ae82b7057e0af415386e702920ca48be815d0aea16342d485a70bb6047c2c7841d0b1a4e0c2c4865f13ce53fc01685270a8610dc5d788451775279e2e8865f12971bbcacf458f8ba2197c2c78bea908b0eac25588448c3b0ad42c4865f0aba0a9c37386ef029218744a581cf174a1de439991a51116208c088836722b6142429383a525421aac51a494b8b12174432f86ef2ae9187632f86ef0292252a2edc5890a1205e423689e68abb05242ae8a710bb6184ead48d308bb746d42e88ab92b4a29c42ae8c2d065257dcace91af28fa135c2c486f70e62184c30e8bd117521c2c2a186e922b6140c2ed811f2b5946d62ae814917aa46be55c95a514e2162426b8a56a2bb1c2c374914f8bb6514255cc55d16be2ae4538855d168e2b344f9c65f0dde073c3bc919b111627ca55cca71056a197ca9d4aa9a9de542cac8802c911b1bdc19484d902ba4bd4387888c94e315745724a07940e2232535cbbf0a66297a2aec329157215745388a6b0a722aa42c88a630df21bbc33681cf250a1de446a8331233621ac18e82c3028a1b1c2af48b7822222da809d5b11719301e8d18b71917e22f4432910b229e157a5b7c59123b929c655c8a6b0a7229c4554c65f0aba0ca4a654a6b95722976377949485672dc4159833716dd157655c8a6b058e404c2c484d7180e457429385390aba140c52e8aa902220e94a9e4c07980e29aa809ca6b058e2ae4809915d957229ac16386ef1cf22f2c88ec66d27ed39e655c8ddd8dde197c9fb4ca581be47c2603c2c715c529ae55c83290dde301c3878ca50dee162426b92f502ba29ac37c8ddd1796297432f85391cf1377626b81cf1bba149c29c855d0a0655e45544ddd8df219b439891950b9a073c26b94b52346044445f966f0a1129ae19484d70e1e1bdc97a815d0dde2de4535866d0a724fda652cc071572281c6ee8ca51f0e404e2958b449f0f19b4702c6ef27ed37763778b79181e19b429593f6940f30b4194815d09be28042bf831d2b1615d42d485a7069e00740158443140e4b0a68fd26f2b2257a2603cab9180e223463385891a3e2e7c5c48a5d1a5f0cdc29c948c9a3f135c66dc66d14ad319e6338ca597962ef432f954e98cf19b466d95930a56319a603cab9111a301a629c52b19b52236194815d111a2802612d3df1439301e5bc8a6b0a72336a55cc14913ae0ad42c484d715da2b5452bc6ef039e1de42f5c88b23360b2416181110d8a17ac284494b970259cc5fc48b7874a142a446c5a924451576293915a89db150c8ad42c7865257dc44642b582920ca415a8d2d17b2346469b86630de20b1c37382a7056e3214380888511c212fc69184d30aba4f5452b44bf990a34dc89e858d2c3d0b1e15a81491a5a346469b8bd90cc60ca41638ab91a450b1e616832902ba15fc18e91812b1600740158a0109be56fc2d38575253a281c22142b58292275c1638bd518520ad40e782b72ad631fa15ac149058e2f5461481cf1a62275c15a86ef0652221446788b911c221dc43c8685143a34bc1d683d719c10b1e0a489d7056a1bbc19484bf058e2e045ed85d1116e1b9c15b8b8f09da2f342698897129513b60a48bdb0ba2275c194815d227a1634adf85a709da25e41a3846e916f052419488b7179a134c2c88c25028a4cfc6038866912f0aa43808896984b549c18e8b8f06620aa4380932d235922de0a48979065222360ae9181116e562c584832902ba46040e3831d069228042d3819f2bf50b1e25f82b5058e0adc15386e70292275c37793770292275c377832918662fac2e88701111a308426988971297219c44d88e3174522360a48c330ba2275c194815d227a1634adf85a70b1f2654194819f01a20d1c276d5db074d0b1e25f82b50292275c37783290b1e0b1c6938591110a233c4708809267e0514a93831d19120cc48d642c78292275c163924d03fe252a163c5d10292275c3778329111a073c39988cf1172201c4048879129607fc6528c7905521c0427682c692971bbc46788770ba222ce33e863a911b05244eb832917d630842c8888d028a4cfc43588e72c3d22362c885d1230207fc1d3458f93ae1bbc194815d2a4e0c74198888d186632240e7858e911b0ca40ae918103fe0c74198857f13ae1bbc2e888b3110a59b48ae88e10d821074446875c9167) (ReplayFast.packedGroup 6 0x22144679553103620241d283ad19ce12f43d095df058d1e862c281451cde10740b2847a856b2b545038b4f13ae05242c282b50f420906269867d04811e865a78a071842073c6108aab2b6a0464a5b42b58f420f5c15a47a1997a598465446378c3619f45eb421d8292068c50387a1111a223c10e8149100a07643b087070a921c8c307873106521614ad286f50b9606840ce85a311ea53140b2847b074a554c31b488f829220140ec87610e0e1524391860f2b4a1bd410e888e91ef2e7cb308b9a843b05242df821c911f05242c283290e62172c0d0819d0b46531447a816508f60e9451a888f11162174a1c8b1b159658f4add48f5abee0c74ac5918105b2071cafd48b58dde4c841d68bac8c6f18dc65d488da56605223d0c7a116992116149833727b2441c2c695148f4305243b087070a921ac6391860f0d6108760a4819d034207642a487610652161439894d50dea57dca4c85cb20b601cc0a587a108e20d3c18e831b02c6087402b8ceb2bd11ac656486ef2a922b82342c3ad1849090612093210bca2f5a267c1490652057418e91810506067426746379796569455881cf183d18ce9e8875a8c271c143094631875a186c9cb46138ec215442edc6210e45163e19b855d8f025222267c3292bee05240d080d1086616844f144c18f0253421d8c3ad19a50b1e194951306390ad66678ccd0567184433d8bd68297130425c80d082930b1c293814b056634ac5e78663029234b415a86e7054e0adc6118c7b234a04441d88d11097f162428243b18dda14bc2758cdf21260f5c69442b5858e149c0a582b31a562f3c33181491a5a1bb450f83290e6230b41d886f70b12308c15a8885117231ec47088950d0a34a438684d722b6140c08f9452856b198c2c484d705690ec6163814b056605246968d110a662ab2163c14b056634ac5e78663029255ec69642b3829605241598d37058e14e455a42c782960acc0a4833f1a6d0ace16386e70566052c1d88589099e149c29c94f722b6140c487811f077257921d8c2c72b4a0adc15382b30dda052c2c783b10a56572468643b1897e15742c884d30761163e16395a50dce0acc0ae857f140215d42c6841d15420acc2c78a0087631be437691a31cea22fc45e9201116a442c31b863319650b1e16383b10b12569419495f70566052c39885db249a135c8ca81c72af6149ca7b850307720f04af445db858e1624ad282b30296135c267853914ee0ad453744cf85660cfe37c95a52b110b1e1d882b302960b1c2679527028a0cfc37686f9234622fc43285db267e2d222edd5651791133e1d882c705661bb40a58329099e14ac29a8bc119ae198c44288b911c2225434283d71a29133e37684bf0bb6198caa08bc1099e2e2a2edc5910df20ca42ae84d3180d157660995b118d512fe5e4866318e656c460e43b18566052c25f86e7056e342c1d885890ab90ec637683b10cc655045e08b8b179214ac267c4d31cea18c454044bf8566052c19484bf111a176c3318bc914c21be42c88539099d176e376957b0a7253dc5538dbf2ba22a6a2aec55d1742198c5c58d2f14c11576ac6957b056a14e453b44bf8566052c1948a07097e198c5e08bc90a56134c37c8591180d12fe19f957a87631bb4442957b11c214ac6358cb52b2a343219fc52b0a722a7a15ac2a9170e56c2159c14b02922f6461786f30cc60acc37382a7056e321415a8d230b22587215ac14b02920ad42c4832902ba44f425f85750b4e23849e785da85670acc0a5814917b230bc379866306520b1c6918591110a22e446788e1112a202465c42b3829605245ec8c2f0de6198c66482b3056e321438083371a16568469142b3829605246648bd9185e1bcc33182b50dee28c41948731185a223469185912ba2221445c8d0511c222543428a0909ae34d45548c848297052c1598c270292184a159c14b0aba0afc15e82a70dce0acc2c4833f1cf2149c28285030222047c1d283b1108a25b452f802d0a760ee45d443b18566157437385891cf2149c282811f0a060cfc0a582bd14da263429d83b917fd0cfe0a4814b0aba30a437382b30b12197c5ea82a70ba2252a159c33f0566052c2ae82b707620acc15a814b14d50ec632f89f32b2631a219fc14b15c90ace6ee82b48297157415f82bd0dce0524159814b0b120cfc29385050a06047c1d895ab0a720ee448995e4876328e455d802d0a6e0ee4673433f8aba0acc19f83b1056e0a9cad286ef0e66201c16181cf20250ec619f814b0b120acc2ae86e70292275c52b8bda867f0acc3778149186644745bf414b8566157415b82b5029614ac60b86b118da564c5e1414b8aba0adc15a82b30df21bbc182833f11ea3e1c5e5897312e22f0c5c684d30b222a048d185d30baa22fc45e885710ca442ca1c84f3267e47141d88115029523d62ae82b50dce44f42c7c58d0df2133a0a5c17f02950cfe57582b38aba0adc15f82bd054e1b9c2c782b3157223dc4b28589067e149c29a85390a0a140c088811f074a211447a89e714b121160e7951d14390cfe422833f16de2e2219fc35f06520cfa4b2c8f70b1e2ebc2958ac90cbe446a19fc6f9234622fc9008e7d117a442c462877d10ca197c30c867d23ba2e8c8ef8fb10d5a16542cb8965067e329247bc58f0aba0afc15e86e7173a2ebc29c88f714e12ebe6ee858e973b)))) (q (q (ReplayFast.packedGroup 6 0x31c6e395fe81c3038405147cb81ae1f2a47ac57f11e9305e26984f6981f06641ac48f591ea15d4722819501a12aeeaf28aba980f06348034abb8b122aec0164bf9820605e25fbd23300dd2fc606094a097df06248eb4bed8576475a5f5c02d02b257ba5f4c70f1c1d2f86b1894b28477081411d4bdf82ce2f762cf8e9a8ff74d8431d47df90161fec3ef4bdb84620d825ebc70b295d2f460c691be979b020c0429180942b422c50a903e937b26f48468f7b047241025d0c08717412f2e0cc831c97872f0c8488f8d046a41425e1cbc3046208e47bf4bc39ede08cc8224baf866a0c324d6c80b00de26b43fa4bad817a031c14e42ed86060bb231bc15b0c6d2ea63c88572974f09e413f8652922b417c7ca823921411fee8fc891504661fea5d2c03d1b4d2e8e0c991d697430e540164b9f850608b24d6c72d23ee26b25cec63504192e6e01580270e5e475c90b80cd171f4fac0374b87874211023bdc77b05852e1614381f696ff12841ef4b79866a0d8a5b9c30714812c0e2bf84e702b62c0c5b7d6150ae92c0e2bf88f50ae2110c0ad916e95e3055c2b84abb823a0564af849d793ae3f3a52ec70d15521ba24b9c97314b92a8e551937515e12ae606080bf06b1287e50f90d095631c3ca574aa985722aa2287c50f0dd12aae26f88f495530aec01644c7892e131a551c337067a2c0a550c28903ed2a265448a8d0a723352544c5330a562a3a540c6f9221d29ee37c9436800701740014a71860606d2535c18f2bc12976647833d189d2966b018aa32c8a344a52bc15b0ae90c3e19a875d263e0c3a50fd0d50eae42e250ec70f09c60aec3744a078b121374016811d0a0927ce050934e93cf1c3c37382ec86231bcc18849d7a00204dc788499985820e624c6c053024125ce19b8335188525c62c294d48203040408186e892cb1bc4645494b8b16390a47ac57f0add229619a94970ff9223639090c28f430cd4a4446b19ca647ca31bc4e70ae118c619a8ad88c3b51ec9fd4557868e3712267c155063d130619780950536097222fc4e5088507860a481a30982078437b8329056e117c0a441e1899e2b4cad284f30292078426095a50e1e133c5a6938b0a4e1bbc5fb8ccf039e1d84391860f0ef245ac8cd88a4899f569427984c10e1e56940f08527099e05242ab861d15aa1c3c15b85270ec21c8c30786ef06522b2c33e88b911aa556c44a877d10d60e94b3586ad03fe129c3d091808c3b2f143b086b08aaf078426095a50e1e05242ab96751649155e29386ef0ec21c8c30795492ce62b6a285c1cf2709133e15b84ce8863456472c84310411130626095a509e71bbca4244c1ab4a0784377888d09e6142c5d284c1171d142e27985d10a4e05242c2861d0a16155c31882a909ae252a318c63718b1187627985d10dde05242c288f50c3a25940e7863109a61de444b92e3189d25965fc8beb098319f4260491388ce1d42285d2270a15243e1d6955a91ef1c2c30648b5a81a0b0a0f0c88f2b4a38140f0450b8b0a0ef425e91d10a16136c45a873f02da120a45ac5850b9605b4104847a908b07fc422468582ba15d217ec239289107860f086f702920ca417e82b708bf3dac26b870f02c64bd217ec45f116a07840a484f30d0a23d417e918521962d0c211863118411a1627986f70292161419487310d0a57dc6168f6b09ae047c28182fd2aee1a3433e90d88d0b0ca4373850329de0eecafc95e488bf22d40a4876108be1b6c15b92b088bf22d40f0845f02920ca42c2873129aa19dc3b086f71ed6135c6df811f0d0a416a22fc14903c2117c0b18f6a916b07842a0814889e73224667833709e5211620e863e8d0b0ca4afb87311a3d155e5c08637180913ce60d8bda88bf0524194819d24450ec618182f0856b04dc6f741e194ba0782120c33706c108761d783b083c3087415a89d7056e1b4c15386ef029216141948731048219dc3a887650aae13cc22f863109a6554c1d78d0918ca17440f0445f981a30cc5c0845f1841155e0a486e70b8244f2120c14903460902279c9d70dde34746378d0f0ba2078433e86ef110a4e0447085572c3d09060a488f513ae0adc37785850c3a090431884d311aa217427981191512547c53d4631997a2f3463c95971b3909064eb8bf918662e041208c208c3b275c5e28c192b2631ba15ac1490652161439894d50cb61d8415b86db11ea1524391860f056a18740d1890f116a244a30ec5490ec216145bf8be9108a068c5fb42b582920adc2a488f50652161439894d50cb6068c2e887610db61c8c30782a70dde16144878965056a18c4269861d272e0eb4a988b848c631a145c488f7174e19f46e0928129a10ad64b884d3056a4e5c1d6863092e32fc45bc884517c12596307876112ca26644b6c1cf159125965f78bdf108a2dda45ac8b5197631dc19b93f2922732dc5e18c1718da0a4cab148b589a622d2487c7610aa24ac2342c1cf0d0a073cab58c508c632f744228bec856b18c45b9421d8dde052410e82b511ea243c4898d091a4e0ebca1c88592b961de2489c21d056a243c0a488f52b960ca448995471685244e5e68d2519f1243e10e82b50292572c68e8cf311ea343c37783292b8523d62cf8a00856b05242c283290e6219dca6a421d843a0ad4447c1a302910b1e44494ba856b275c3778149140e2d3c15a8ccf1a4e) (q (ReplayFast.packedGroup 6 0x314043808317513ede11a82331f6d4e061928bcca24f19cc4904fe38dde4e027e3c675224d3b7e0438085275d310e3348fe2929304dc7e348fd8556310a185c9490616183c06280bd18d20692185c60f27e23b7c47e830b01153b7e06280c70c1e4fc404280832966513436d837104053ae60428083056e0c8275acedf296a3ad41188eb8a96b08cc11a8ee0937b020404289bca96702140418eeb864a0c7a76fceb71dbe08e477554af805600a41605017864e091413e9181032603424fec48308fe0e9420e89fc877b405c1de84db29f51b2630d86c88c670cd43198b78a9530cd4697cd2f16f1528e1458652a93303a40a7543787ce50daa4ac58d229530ae30c8615185552368da9334a90b0dc4502548181ba036c72a53158dfa4c54a964da180aa36841e5547dab3a2d6aa3dc6c505854d8637a86249853100c3164aad8dea18b2275c4eb26c22ab42998539185251ec07480730dea068c181840b1cd951ee37b8b46985313ac9b08aad0a6614e409e86f50dee35541818b7183462d1a556c13d0dea1bdc5568c29169d2ab637a86f7155a13bc5a74aad8dea068c1818e6d1cca35540d08e3e89d713ac37a8a5489d74d8427586eb28f513ae9b085270da61d2437b8a9f09de13ac297852b15222ab497b947d0b1a167c8e38aa716e229f419a81a3150951f63a3873d27f6172aa3dc6f90cca4c1aa2ac46901ce124c264545184364932261c4c301a150de7438055272d509e13a82671cbd50360d4940384ce07a29fdc3f908063a1a9fbd28701214fce0c1942aa7bf173c9af53d981de09829eac0dd19654f460dc9012a79f197caad4c518dfa31429cbc6f71a894e2e299861915214e1630c8cd698531bd4296811918514dde36586d1031e062c29244c38b46130a9b0d36126ee14cc30c8a4ea6ef1bd49b08aed023229529bac3d726db1bd492053618dea1bdc5a48619169d4d7638682f4a66b23dc1eb862ca65b19cc98fc5d90ca534761478d1c9c2f1bdc1978e16a1d743ac446c88d21cd4b8e10b83209b1300746c44c4fa5c6456a558cab100592f2e2528c4e93c710ec4f14195832a2f2a98ec4df170d0ab615682c486e71c7c1b951eba3d64dca97ac59127f542362c4908c81c3010c07052ef971e0e5403752e79ed616042a092e380a6140a2b6c7310ada46028f6c469009647b2969c5890a114b1634086ff2319314e042828518a54ac613981ea99430e0405a478181aa019a35cc28504591ade32e86b7112a18e4adb86b90f011ade47288b90d6e1d6a3acc591221620246508758a5074f444b1528181e2172a931c6f1110949763b0854d0e4549069208b670c222daa928cb67249f563c57652418c3218545b14a31946225e40e78994a47f00d4032523383f607dc16f91cca43f00c40475219a2ca4c7290bc0fb0299087e345821f0ca5480e97d8224a40312749d351fba5f629fa8f5d36d052d47a60188064a3bf01f403d8f5a933300ac0148998a3bb06a40f451d1905a1e62717c0ed1c5d4716197867312e146fe074818b034946f60768419099a4e642628493090146d60df828103e946be74781fb0212032c09a51a3831657828cec0e9034945f613f93b9228145a61ca96149cb710ec72d45958d0616543ac511d851207ea88dc5a12a3615ba207c3250ae215d424e83950aae57ba0efc055081e077a887c05503bd31a63b08c68a20f1c1cb3c43a38dc615c42ba83a32c291d76996875ca19712742204bc58dce1b6c2924bbf977e297c2958a5a94cb2f145ea852d14c92efe29c8533177d21c62ce814d246221c2849c72d0ce248f2364c4ad07561ab4364943c9a1f48d41988d0ea1231c342ec860ca11b1374281508b887e15ba822d4892502283a820c6ed290134762e88879112a34742f4503fa97a18e2809c05517413f5e23492189f9f1d842a887229f631bbc9ae42d18e020b448d64d098cd634227c6c329063a1b4c18f8085224a19c433a919c9f0f088410981489eff062404180f124b93dbe0ba94269d2f19d414f4a7380b229ca747d1cd03f12466042808104ae2462745c6011bcd39e60c2942a9ceb021414080d09bb70fa42298dda838f08a411281c70ca11ea601987a886db0de41b687509cb306140974e538c9a4d8a697cd2f1035383e2bd94549c0b036c0334def845e023a6eec5d919f13716a0188e09b830aacaeb4da781be0d9a6cec329063935ee20e86509a6b19342214d2f901a0c36155830c9a4f16248cb4d25a2d250f268fc6e50dae0bc268eccd5039607fc12c4d13864e3a2a687c28f0711342e67c821b2b0533e63398e8e99d718245504ce78b065262634c70718d1252e050894a8d0b15fc3424cd58cbe59aa667c64d299d28d632f8a34999b0c9c931409381ae024a508c67114213326201924097bb15e45ee46378afe18da65ec6f329d52e6e3988b9a8d1f0e8434741e580ba079265dc2bd28ed32e6196924e88fb09b46bd447b88fa1d2c23d4cb387ce00dc0324ca58fba1e24031800503d1323e03d921e991752a49784c798dde557a63bc6f123d10a6e14d829901a131a62a4872298cf01140384c5381e24b3a628ce970e29313e13f92d2988749445bc4c338b2246b2616c0952945309e02491789847020c0438574984304c41784ab195522ac260fc6e722c1306e36d964e98330ca40418085018a) (ReplayFast.packedGroup 6 0x7040e18f551e9216bc7a781bf1e7609c403e848b032e00ac00e952f07be3a2c1f0840b1e863acc02c884f2536137c8e685231e664b040c291ef1965213e24584a71e8a544c9588635071a213aa97cf4f0186126c1e986592aae0fbca3053c38916123c7a393c31e895166245827724d94b3e7a081871e9603bc967544b80ba3cec03e8f410f061e1c41c92e11e963cfc967cf4103063ccc0bf8f35020a0004502838105ae06940b3831b0b3e475a958c197094e3d14a8984870969450e13f92ce888b111479f4b9d84e22e72715cf3d1e9a1a847a74b7381da01ca3cbc2cd28b24ac2000c7971d6600041f0944a8f2f00041f087971e8e065c5b98f39019a0fbc1f383f11e923d0c7a68de70a2217bc2fd85171e963d3c7998e2b228609d49728c8f1e82064c79a40018f2e3d1c00084892b2905ee13992e480031e5c7a3819700022dcc79c817b2ab606240c68eb31e6a3d0403d827326f5065e06e9598800356642f7817b019a065c00083df24120e4c7a28f4300fe00dc539419796e656fc79c40018bde0334a978f492b26565c7a18de71e9a065c00095acab2f00dcad6552f96e63ce40bd840707f63d347a195bb006e3d3c539807d00fe3ceca378f448f2f1e5cacc544b817e01ca3cbc7972b5538ae248848d1e9e38ac7a247978f2e565a715c39b28951e5e3cb8f4d019a02fc71584152b2538ae5b98f39059a05ec09687b9040e38aa72cd1411e9d38ae5b98f39059a05ec065940128ae30ec06d8f371e763cf41218e2a8f2f2dcc79c818b031206347998f351e820b34ae18e590f2e1ee48bb8005040e1e24a9785ef2561570e06680bf187a564aadfc2732b55065e5b98f39031e3d2c1f9806b0f061e1c92492e1032e3d02ad6d59316e63ce402e817b248e01ec79a8191032656b2addc275298956de97d822cab6b1764326860cab67118c26455ad98823d02ad5c18d1e81567e06d9599aab63aca0cbc17b032e064cacc8f32aa5f018c03480dd07d63d1c944d1351e8539660c581891e6630e479a4b738316556c5b94cebaa5e3d02650c60103ed2dce6508f4f1d66450c5b94ca19e66032c65081f505963cfc0c4818f031a3cd49448f4b1e8233ac72c4ca1836e06fc79d81c1017e06240c68f3506463d0479f83071942567aad4c3f101ba1224539559f9e763cdc79e825704622b02675c7b324ee33ac0d381b7037e3cdc79d88cd045e08c49768f3c96e706347a0818f1e962dcc67587571e9d2dce0c68f4103123cd40e081bf16e63ceaaccd2892545565e0c58f32ab2b063c7a54b7386462dcaac9c18b2581450e0c591431e65563e248958d8a223d2a8a1cf3f02464b048a18f4d019a02fc06591451e7a1a8c7a38415882a4d928a1c0bf01961a848a18f3cab0b46d403e8f3aaaf3090c150555d8616034413e955caaef03bc79e557581de1092ab5c487071a10aa9ddc2892775559e2058f4caacb51bc79d55638d3e3d1aaaec6a11e79556eaad8f4d01d255747a780730d3e10147a3555daab63d34074955d1e7a01cc20286ab1e8d557e2048072aabb09fc07495450545556e20589f6aa430f841f583df07263d0a972c18300b60b34624926d24aa4abc00881ec989300340078c48a57701f40d693c8a47f3d3c06780c1091612442478f471e963d141ed83d7247e176495d859f099948fe1eb91850b3e45223eecf33030a3d2c0be8f350bde06b47a487dd1e8209f479e828b1e9e1c2c06780c71ae635c41ed923f2a063d1431a95211e6e4594016810b22e6548a3eec2630182060c16681ed0fba45dc972955780e23aca91fc5ef03fe35cc6b8862f0d164cb4a9087c31e6d47762f78f4904c6012402a8eb31e6e4b0406e83ef247e1e0c91b95571e760a048ee8f38aaaf3cdc2f781ff264e3ce413d8f3d04ae08c45625327835609b40f4520da41a019a8f5c1351e65352e132823123d6352c9935103aa5e440aaa8c5111e91553e03e826f24d907ae90681eaa4e30e64938554b8d563d32aa4c6a31e79551e3518f46aa8b0e0479f5541803645e2a9ec6ab1e7954ee06e8066aa6701248a8553185ba3cfaa97c2d91e7d54961ff8074a82301f4a0855238d423d32a90c2311145540e2b59184a98b17c40469502a88b3ccc974c5211e953eaea228f3e811b0004007808c98833ccc96092e8940b4bf40828c411e6a3cf40c0817f1e963d041b88fab140a4ab49a8c6a31e9d31067248f3502fe3d040778faa861b203c1864a9d98824d4400a4a8987fa512a52cca591512581429d85351539344629985391a213fa619a8b069eab145428686e88a3f146428f91cc9af3380c6ff84571af13b2e19394c49d873b0c09c8eca9ea33d4411a82311ea93d467a882331fd129965df8a64aa3b148c374516195524582a8dc1332a2b1c3c2924af18afe2bc223cc58b08f1544ea898fd508a63d1aa89c457089a3d12a85c1191811541600f83de909f213c9d4842aaa0709d49bd4da38dea0c0c6d154ff89d63a92a75c4692a11533e37a82fb1cd94e5e0279396a9970e541e554c58642064c18d4ba98b562ea406854bd95b6557458f54bb8e0e151439154b9879600ac88754b7803a00ac1e554b58cc25762a26c4d72a0526f619a89bca50712bc2db49e58cb624849a6430b93ca0c2a4e0c9c11372108c4e44a09a50628229d7c081010a350a5d4c72f0192))) (q (ReplayFast.packedGroup 6 0xfa47a184951bcd0b862718f3d1e9a3cfc20a8f4901e2567c24c860705c23cec3c187e108fa3ce414485fe882b03c424c841485c3556c75980f1093200146b98d710a4e19240358067258200bc01b92fd1e860b8416b840d282e36f2324c3e91e8617ec6f3447d800a000491b9275187617bc16592fd1e660b347a0828b06e21a44317847c8c0f000462945ff800217f473a91e10d223cec79b862f24d515de1c98a8889c7313479f435d8992160c26643539d66567c79e827f1e9e09f47a091ef2b3e3cf40cb8f4700023ccc79f838106a64a5c9604353ab3e3cf413d8f3904fa3d0413f8f4f0be2029c3cb41fda3ae3cd20a9c0f3228504260028023003200941858f4d0bf6100c9d940ab8ad644c2002c1fd1d66054c2f78005059604247998cb3005235cc6b884e31e720b347a08f3f0156029c0c2817d024a3d2c79a84a106e2042c08692691e7606b40f492370f0601ac1f091730a222d5c7a640ab82123ccc00284e31e723cfc1668f410156054c2f782cb196600042bb83531e7a0dbc1ad435382123ccc0028f3f059a3d041b8815306ba180c3038cb3015617bc0848f33000a0b347a08577059600a400d8021004e00046b98d7106a50d7665980ab02a617bc0848f33000a0b347a085771e9e1a847a681530bfe17dc00282cb0052006c0108027000235cc6b894b106b915de13e82831e7a3cecacf941089c7054c00282cb004e182430093091c5507f60a983d72a8102aeacc8153000a0b2c0848f330052006c0108027000235cc6b880ab2582563c79f8f4f03fa181c3018f39059a3d04145837106a752c41a940ab89c602ac05c81530bde04247998cb301ea01ac9519177194a3ce430486011e9e3d34ac78b5689c702e40848f3301ea326a217cf41253a3cea0f6c6a31b763d3a0a9c005059604247998f3f02a63ce41668d631e81054e01381f8800b04247998cb301ea001424284a1093612547a58f451e8e061403f819724a9001600d8153000a3d1c0f694df1d6507b60028f4702a607b4956936483db07b479e959f0052054c1ef85ef09c645ec0848cb31e9214949608ceb22ee1e246528f390c023d341f9806a83db00147a3802902a60f7c01080010aee03cc3d8914326d248fa002c02902a60f7c2f781091966065c3248f4b0a223d24aad8eb31c7a33ac96083ef1e7a1ee48bb842f040e1e2479c8065000a07b271ec6491e9614447a4810919d645dc96083ef0f124622324c1970052054c1ef85ef09c604247998cb301ea35cc6b881850912495403d8c491e6a3ce4085860a82a704241f0864922ee1e24aad8eb31c7a3ce42178f3d23124b041fd840702a63d0a8c4d59f00d53a2e7458f4c885f009c000857704f610ba71ed55b1d6619248bb87890f72081c1f08cb31cb238f479e80ab0aed38f61f08cb31c7a019a72cce051c7b00140f3464982123ccc32481851e96556c7598ceb82123ccc07a8511258204aa324c1091e6603d4097408d811a23622bbc1091e66016c65980f5005215dc13f827b04fa09e47a78f391e823cec0c1807d05e649b40cb8f470c9210042018f4d0be24e7c10384050f723acc9608e3c8c930f7c2f7939d242a4e7a2bbc02100024f4a217d3c31cb23d3a0a9ce4f1e99053e16681e6821332cc07a80291ae635c4082810702123cd403d842f0aee053c7a7827f05160a141448f3d1e823cec79c959f060e01742908f4b0c923d140a9848d2451053e217814f1e7a041413e8f41020e46247d5414f8212041c0138d731ae2053c79c860b026207e20a7d59f0aee10bc06781051e6a01ec01485211e9612446758eb3029e17bc2f8956707bd053eacf80c1286a3cdc3509567029d33ae2bb81051e6a01ec659842f019e042408380291ae635c450283e122e63d3428b8b5787e63d22502d37b14e656ec2f780371e9a379c7a14577820a3cd40c092e8885f0084000842f01a24ab42bb8f4f2aea55222bbc42f0d2a35c46b9810702123892217cceb1e7254bc5028f3b25363d040828f350212128424d84a31e9615dc7a28f4f0302156431a842f16ad54be0cb951d892a3d1a502d29b1e82547479f82db1409547624d81051e6a01ec659848519d63ce402e879b0f924a6c7a080f5004e3d14217822d060a054ca8e442f9e8a121403d8cb300ba1e94343926d0f0e18bc21785592a3b12847a5442f890a00a400d842f085a0e342258f4307920f841ff83fb1d6621bc035529ba536128c94d8109020e35cc6b88e250d2a4a6a958d3e9088615f42b846498c92547294dcf4f23df14847d5c7571e9533aea988cea8c17181430586e899d7009c0fa4cb39966098c01381f519663eac7a7827719d53eae6598263004e396630481f686474f14584832299673ce41398f4104ce3cf401091831e7209d42518f4e8c93127c32492ea90df4b0479f82db1abd20660c38a0505b63d022cec3e10b5e12240cb8853103212d4225913f0aaa35f42ce484da4123acc2d78489032e213479e8e591e9a0ff47a18cb31afa1e0c3c6886f10a616744658555089644fa72cc49b0d3e3962426c49b109a3d0c6f3954a909b3acc02c8489032e32cc42687871e8235f4351954f2aca3d3a6bec1850302061c7998f351f563d02426c49b0d4635f47a7452380b216bc24481971072213446592b1089644fc2aa820a838335cc6b8851f1e96) (q (ReplayFast.packedGroup 6 0x556c759959f00b2000424a814705c20c2c06882851e7601f40cb926d28221e1c2f78e4f2511065e0a3849500020b8418580d105160e7a0a3c4952ab63acc04680b51e72567c0008197073e4a7479d81470bde44d47a18037038220f43c392af00c60a2461d41c1850212540a385ef07be0e2c1518f451e9e00040cb839f253a3cec31a8109186a10aa0a3c2a31e8a3d3c24a80010502065c1cf929d1e7618d405a8f39035a04240468267000a49d43ec92772752084418284c9089610b42aa814703f9065e1518f4500fe1254084808d016a3ce4133959f00020704a088197085d070604680b51e72099cacf82a31e8a01fcaad8eb300b204243d286871e9e1254502844f1e9a0a042f783df082a0e2c0e08f48832f042404680b51e72099cacf8005000223641658196889f3d3c350808c873f3d0417dc183030e5112140cf4f05020232151cf4f0212023405a8f3904ce556c759959f05463d0417d920907c2100c2008f4d08fa531429081871e950bee2f783d7016a02347a782a31e82042479c82672ab63accacf92e51e66145c2908f491e96061c17d8f4d07e6531217dc2a31e820424046959f016a3ce413392e51e6614741cd84951ae635c48b98005000204d416b8f3e85471254084955b1d66023405a8f392b3e000494e955d1e763d3420192090bde1ee493a92bb1e8648dc01b87831c0a0fa47a485170a223ccc0c28f4a8213023405a8f3904ce556c759959f0002121415182fb08fa4b047a0929d1e760e7c7a38109089e3d3c89a848f1e863d1401b920900c6100c3c18f4d246e17c493a439f873e3d2c04680b51e72099cacf955b1d660a8c17d847d1e82122c2438f4f1e8a021c6dc444f800204247a7848f1e8a497c242808d016a3ce4133959f2ab63acc15182fb08fa3d0494e923e82130e7c7a5808d016a3ce4133959f2ab63acc15182fb08fa3d040848db8873f023405a8f3904ce567caad8eb305460bec23e8f4100021224248848d1e8e3d3c7a2828b24bd0bee24285111e96122461e8f468547556c759808d016a3ce400280011ae635c409a82cb0a3a145c2908f491e961224248848d1e8e3d3c7a282e102120e6c92f83f3050a3cec61d92370f063814727802f1e862aa4ab8913485130b2c0028001024a47aa138c4930f7102d604680b505123d3caa380b5011a09c41448f4f05031a842018f4c84e302d41448f4f011a548c05a82811e760a247a7808d1ae635c43008dfd24120e7c7a286590c6a09c4a398be9222e3cfa138cf3b051e3cdc12b823115a502d605a8f4700021254068802506163d3430084031bf907062e2867b098a112c21540b5811a0a3c05a953d1e9902d630081c10c0200042519206811b3cf40468f4d04e23d1c05a8f3904f6180428f4197859a47aa05ac2711e8e065c79e80b500023cfc17d936905461214250849b09463cdc7a58f451e9e06a403f93bf04ea081c23388da85f73cfc1388f47032e3cf405a808d1e9a556c759805900023cec03e826d24ea4abc103844f05f6034424284a123ea3d2c233c819274a3cca17dcf3b010e250c17d8f44889f3cec03e81972ab63acc02c827f04fa3d3c7a092cf28b10bee2fb85fb0cb23d3c31a8944854721bc79e42719e7a00040468f4d092a113c79c827126d23cec0d68403099a0d741708f4f199202d4151829f1d2e09f41178f4105f61f6493b8b9d119a3d1479a92091e9e4cb4a818faa85f70a7c6b99327273e3cdc165824f1e7e535417d444f84f618049034271811a3d3424a84031ae235cc42782e11e9e00049b48f3b04e20d74664844b016a06b4150827d089e3d0423384711e8a3d0c2478635071a10ac41e883f255e1f9c6f0939e909f13241ae84cd0fab19d489447b9881a56ca291d1b523ca097a227cd731ae20dec79f40b5811a3d342f7862707c2113c79c808d1e9a551405a8f4f04ea0004201840707fa3d1c7a187b926d21f5479d8f4b00fa148a3eac00126d23cecaad8eb3006e3d1c0cb844f1e72122c3ea808701a2148413e92c1289601923eacf470002213c2d681a48f73128424d8f4b1e8a01fc291c3fd1e86101c7a483e12ab63acc6be85228f6306a401a953b03aa1f543c544e381a200941ef444f8bde000413d84e3240d0236185808d0bde113c79c87b909c709ec28f951c889f023418580010be23d3c1a9c27f089d02362718f4f0616556c75980010f623ce413a8a8926d2034479d835304fa01f493a8f41255e48dc3c18b5700d647bc79992c103060b34ac7808c96af556c75983f31e921444ac792e11e951ec63d8830b00020f749f347b1861600045ab8f3904f61ec428f8f46988347340fb4b5789c63d3c185955b00022a249b480d11e760d4c13e92751e8248dc3c1955b1d665484aad8eb300d6019c01b91ef1e864b041c983fb07bd2a261858001019e1ec4ab1486f84f255e2209c0490825147e28f84a31e9e070434f8f4c83830704650451f81de0004903412d80021284096827b01de481a096c5111e920fbc6b98d711e7a148428f8f33258246243c1924903f207dc1658287025a060c7a047b980024fba3cbc52710dd1926133959f000a00043c392af00d6396496082cb0269181e1c986ab1e9a1a8c5448f4e8bff3d342fd8f4e8b3b1e3429382672b3e48242ce8f4b0a4211f40f68f4088fb3ccc0c18c40882b) (ReplayFast.packedGroup 6 0x2eaea578e12973b014c6bb488785de0bc41438c408e57525c443454d8a9a1caa5c1c54523752d5e3338baa964f1bc489049f389ae456c28189c380a60e4c1e44945928a270c56489f3158a18845684a898ce24492532c6fd14b71bb498349f38c1e27cc5674a0589be452a4f9c6650de21a046ab88a711c21ab42d793da938716b453249458a5214dc52d4943807a0ecc8e88090923f1bcc45c873310f2201ca3d85e88283016c02c8140921f4bc48c88a3491f3221440d8b7891bf1bccb3b48db9386447a45ac6f3170521be15588b490a3197c48747dd8bfa44723eac7d50fba2cf2426c05329ba0f2a41fc0891ea23f9c11c8ff0903302241198a148fcf0ebc5fe47dda6021f541d48b2e8fab2c9c98047c98cfa33523dcc0e914351e9624984408f2f03e43d44795891a4aa2324c051009a05e2303c10329a517fe2c892428abf1644979855e8bf3195c12f849f275517c6a31945e8b3b19c49fc45618d961b543ea451f8056089411582852885143e339821b064e097a23ec65f1f61119e1d7943c889f0f0ca1d44458e82120a217d0bf212a0c1c814442b810e127496844298e7e1d341c44415897a45321cfcffb1f9204dc78142fb856e2fb2170caa10ca50b7e13588de859f1bd4384876327e246ecaa182ef071217e428742a38846496c2b04289a79613e2140c3a5083a252a103c673265a096433c88f883fb19cc10d865683cb10ec6e941c1805a13740a7c3bb25a5051e3388675029104b62c4809d07861202084c6f1224502e633a89f2816b12240c38838811b0a2c96d4011808a37aa003c48901b211442ac814d0f9a1f2434387950852001c048400f8d1a1a5424f8656800b10d4001c6711c95000604680ef1e7a00041348f4104ca3cec1358f4f04ce440c79c4001816a0234069955b1d66000400292ad0912122c0018f4b1e9e3ce4288847d1e7e52147a0400580020b2c0028f39050212247a580b9016a3ccc04680d32ab63acc90885112581001604692ad0007556c759848909163d2c7a78609025900060008f3900223cfc16c8d5e8003004479f83712ab63acc00080031e6e06a404680d3018200440028783246e079c165800f0fc2051c79e8d4b1e7607a405a8f33021249a40f2817d1e69003e0018f37035200143c1923703ce3cfc008808d01a6556c7598059051220e41b8800e800b000c79b81a92ab63acc01a8011016a3ccc04680d30186019c79f92ad01de065c1f88f3d1e863d340a78de70bde4f246b18c4880070234aad8eb3000a000c95681c10f06065c7a181fd040e0a8c03e807f1e764f447a242a3aab63acc04680b51e664b0406993a52b1907f604680b52ab63acc00192ad03821e0c0cb8f4300aa07f40778f3d00223cfc1b892c103ce0b2c9c3954a83fb556c75981971e86023405e8005034e07b61c9802c83830044aad8eb3016a3ccc0018f3f06e202340698059246e003c41c828902fa30ec79a8f3b062e2ae2007c07d00f6003c79d8f352862079a001c01100060dc479f4003828e3cf400881090006023405a8f33255a06147a580110d561a8c2ff81ec829f023405a8f33255a06147a5955b1d660fbcaa84003828e3cf405a8f332ab6000c7594109816a3ccc04680d32ab63acc03e807b015e3cec79a94312421004604680d32ab63acc02c80b51e663d040c181c124da4abc92c81091e720b340a7801127390426084955b1d6607f401a8f37036e023406081f483fb02d47998f410306556c7598059011a034c0e088390f060a8c7a181fd25590a8e046955b1d66065c95641c1821202d47998f4103823ce4166891e83835614084cf410212070479c41fdaab63acc04680d3018607f40334127824e483c9b941c1811a55dc0e0807d1e760234956954b037e02340608ca0838302d47998183011a034caad8eb300b220e43c182810382065c7a14281a55a02320e0c0b51e66060caad8eb3011a034c06180bd000a35cc6b88f3f05aa0b7c0e08f37006a29cc0fec3f11d1507060db9270828f03bc0464109816a3ccc7a08183011a034caad8eb32802556c759808d016a3ccc96081e305d63d04069800500021c3c16792e505ea3cd42f782b723ae067c2bf85111446152c18140b5811a03bc28b8f492ab63acc04680b507de4ab205ac5211e96145c7a4955b1d663cf405a8f39011a034c324885102123d1c24485af096a181c35592b90d463d0c7a68f451e9e065c2fd859c821303c404640b5800a1112046c1c1011a12846be8f4a811b051c7a3955b1d66023405a8f392b3e00040fe8f41253a3cec08485ef24ea48dc3c182810a2e3d243cb8d868503556c75980b51e72051c7a3800103fa3d0494e8f3b021217bc93a92370f06065c7a183d703823ccc0be81851e6a3d2c04185190a2203448ee87dc821307f47a081c1028e3d1c04681091e6606140f68f4a821307f47a081471e8e042405a8f39011a567caad8eb30a2e14847a48f4b0f2e0fbc2d7884d0c923d1442884b50c0e4ae20fec2fb0383070479d8085028e3d1c046800103fa0344142935083fb02340a38f4709464d420e0c1471e8e042404680b51e72099caad8eb32b3e016403e941124da17bc3c381971e860e4c0e093b126a10706aad8eb3011a02d479c81471e8e1e1c0cb8f4307c20fec3244197806e0f9ca9d41478212023405a8f3904ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e2c34c4a819802470c08c8a908d3356c434c8a8094cb324c61b8c950cca29929f3c66520814f4e33e8d1ca647162c991538ba7164e129e8c6890d1603429e7c25d22ca48ba9e5d2fb04554f26377935e9a4f1bdc69353c389ae45729ddcce329ee337a9d9c15505354e965f78178a70f54b40e590f1aac24b9a7d6c32f21e1328e6498ce319463eb462a467f8cfe096298ed16524f5468e72491a2992b4c7464a537b875e2a2a9bcc4231fc54dce3db8cf8a6a3358c54481e0a65b0d840ff828f13414c9e33a94eca6470cbc050894b02f21074ade5093865a162c849531d8c32324a878c6750142097a68ec77d0cca347435750e58cca0c42818d0f121ca156481852d1864e4b4298bc21b2b0607f2601c32902ba300c21f95ee9b7736ec18b8e5aa61f12943c84dbb8ce210ec0f286550bb236ea10eccd9043a338a845d26d211600b28b1c32922c53f9e3db86e8903f50a440f8fe6a36f58bc6be4e438ce61d425fcd1b70b6d0e5e10b858b01422fe41cb83a11c852fe61948beb005a0c5c5fc513d93be44f410b926c989b0eec626412781b6049a466c03b046a06ac047931711993b2e339921f043607f432a86e51d96054a984c0ef28d14ba637c92e8926f198449b53078ce6194a980c37105e9462e2bd918a97873ad45e1813b107d4bce194940aa20b48dc3c18e0497b71554220433386662f6c88252e98cca186452d51eb855247aa973c32f014219d41304d258cd6173c69247278e0a1c9a2fac5cf0be94b962e786110bcd4b861119180a5b7014cb1652d18436455418f86e5056e066464f8cf8a59f1bbca6152c18ca2195c14292029e7f3cfc16286c72981269e33389a682031bdc08084fb1e6d4aee22888aca57351f457250b58d3e1aac85a52ad8106521a954c73d0e8e172a851d0d321b61a8c85151b3a366516c59a529b89364c727b4c2311ed14a5e197826085f715ac17d4f5f80f201fc7af52898ad212745c342fb85f651dc8eb46b78cfa1ada942c32706352fa631a8f5095632fa455852779a5a34dc44c8d22a4db139c272802ca1b3436435190a0821f1b8c08744158cea1052592cad505262c9292dc18f0b95490e3b09534a47f07f424f8cf8a45f01340ee426d835a09b41065229a4523bec3518f26a4531a7c3508ef6a44f19cc2f082190ca525264a48efca43f0c9c10d8d42a31f1b8ca84856e9a6b127c69a5157a2ae23da486c085121918e622a844d0c7144368c796132295372e37b8dcaa213442488694d0a42b2dfc8ab521189be14927dbcfb70001483e87b86a1215d481e1aa95e5244547fe1d7951708cd34ee69d94889a5f1b6c372860c9823028433a94fa97fb199c4674a6d828a34ba534d379271114a62948bfd2c863042294ca6714da14a45344d578dde355a5fec5370a5a2ff28fac6ef279d467e8cf9138a3df46a48e751eb8dfa50528f4c4af0d69476e37694068d4f1a9ca1751bda3b646f28f2caa9005a17848ca51e18a4e456c52c51df8cba4c12504c58d1411477624f84409f5b0ccc62842b186660ac4b2e45a58b4a546a763cec702763eb28e8d30f25ed471608c88fc939b19f432e936a938b27348e28665138947161859040a3671864a2e51918dca52b2656ccad0cd62c5a656c667195945860638aa922c13246332865d1921082e03d8559091a082a8b0c70f23fe45828c4c3e100cd187e30f9304a2f74f2c9c4410f821e453a8b3c335119e4a1494c86c1175d450e1559620a2471b9444351218de21bcc570511d8cca2cf2717ce2f0905446e3138724956b199432e8ab4a21f199454d51038c9e1ba2137c27304de41a27d5c59f1f56357a85fc6db0da61b8437395b68d731b9436d86e10dce4beca2086b90c1940a619e91ac9fe312c42568cf49fcf19a4b134dfd951237f27ebc6f728993ec632e88b28477198c11d4de5831e37927d5c57922352c0e0138b02985b0cb46164bdf8b0a2f7a3e5c17f0f9530f62008c3c9ea31134ab54d4b81e6352a2b0c5830ac13d3e30493ba8fbf48bc3ef4f4d81024fb210fc5dd043d3d2e39691c49e9306f48874f4781aa47a23c0c0310f013d162498fd69ca7127c7294f43827239e260cc0251831339e3b08ce69d4f15ec7534f4180f2477a3bac4d725cd06460c8877497d70ca45f548f589be23d2480c65f12010e9e32e83a69e7f1bc48b341bf837e32ea581c01b16053cf63319666912f1bcc44b45478cda151a11fc66d047d26b639889ac9833006460c4f3b857256421cec393073a142261ec49518790e0e1c1942a8fd3194432b84a30fd13ce61fc8d969e6f01448d94f358466487a799c04f072a11b41e44eb3892656ca1bbc19325390dae1b583770ea139fe142864d1cfd3a5e08f811d229d3a2e14381fa9cb31bb43bc4e3d8b222002715c54513e537f60a48df38cea44926f5c68126d5379e2c88c749bc316244b74dbd8d0208026c3c54f244d35f633395f29aef07c40e44d738de24c8a6b8c69d06c1358e33a8e98986b30d491d4d5fa50213242e54d398cfa1a0469c4d4b89321332675c7d9250e02ea66acc450269332647a843d01a22bc62d48af0996719cc4d94ca58dea1c1c98e86e8858f199433e82c71469328632b865119370a1434a420184021ab2626c5870a05312603e8df2987b171462d483f907e3d447a94c35ac02172a5f6c0ef0349) (ReplayFast.packedGroup 6 0x3ed2a58d4e1181e15c2252c4a5194152be3348bce9a13546468453df8dde4f7a75ad2091ad6194241fc83f026e3ad25ecc6690cca2f629bdca8d26f62a42320c5e10c812986334866514c152b6a8084808c831edc320808521f90f661ec8ca09337266c9368570a92f05742bf84e5087e15d2a43c18d2339521606794f4a79b1cbc9e6451f8bbe147c80250ff8182030c34a46418d1a1edc3258641018e45ba2c7c6670b1d346687f8d1907520eb468250ff87560eb46794cd3a1fe334aa1ed43d217551ee33386651a09443e333910e9a9f1cb46a741c787be4ec490480cf038d36f637f8dbca2df177c87e916f0d29401621c8dd29c8b10f47224bb78cd2199c3328bb69ff3095c13086732b6d25264a48ff899bf150446b839319bd3cc639c872f0e6e1cb403792ef1e6130de31690049243248461b54778ce24d0c3db52058c5a4812802d1b30f893cae24b84c89a1f3f846878f2a9d4f1444a848ea6990f321c5b64f218ab23c82769d0051da530de39685d917ae30dc01654698e5a17647eb546380520f2a9c3c4b1095a2cea949d29314a54d6e24a84cc99a7334c2578ce0966b410459a500d951612bc5475005a01a0f9c8024a99896212b454c5293949a291cae78a4aa40b318c34c47278ec61c9a8ffd07702763fb2007c00f0ca5477e87e9141001e177c8b750fd8ca6195404387b6a193014c1e550b5a0763dc411a906894c719a45314f3189063a8a796c2432bb93c7e01980310001332e7788f2d0c6a3c7a660ceef1e3618d47894cb7a4523cc2657c29b04ad318e6318caf07e20f9477f4caf9e120f9c86442018cfa0802653d0b521fa42cc35190f4990f2d0c2118b5898fb033c9494c6d8102021c23d48518dde2142631d0d31e060fac86145e78de222e443c83ad0bce1b0c9904c578c22173c8ff4c5189b21bf41ca857497d74b9c7d682792b6d2dbe711958096474b9c4d08e77017206e40428055072a404c5f5863729c91c5638a88c1286d2c46042808126b52a1e9c48a79a87204449914a65810a020412f47138cfa269a37ec4d916de383a199c3330e261bf453c853b0a6614e462b8c6d18fa36fc46b83d718c60e94643920519051bf63898ca30dfa29945918a8694cb1c4c1998ca30a662c4419985390a761bf46518a6516471c5446489639046258a532c713194e33046df83d711ae32bc66583a514c92c4665b8aff866e3142532d205198d1c4e651865d20810cce8ef8aff23be294c9c38b2319461bf438988c9104622fc40687ff23be2baca6b833314ca2d32199d52d15a60ccc5884a6599461bf438988bf0ffe477c575938714ca05229c3d1df270e2baaa2fc66516c9398e1aa8e62a70f2c8c65186fd0e2622fc3ff88c910464e1ca3393049647477c591545d8cba2212a26d2e726123eb2a25c25f29ce09828efcca323bd361e73b8ba101710ef66c383bc9bb703546ed513d933644f29a8c58b26a11ae636986b89e6b035479a51fb87c247ea081c4fb02054b9633292e4a2c715fc8b15317864e4c5a6f2c0f11bc92c0e0148b029ebf01ec7af414f89b6053a213c73b0e6e0984213825e8bf317e432942cf85ee0b3aa1bc6ef0ef1491e02c924698471cc4a58440f9846103a347c0290d1d405e0409016877b161c1de503f8cba40fa6edc03d1bb521c60c088709993137c6644819851e20623cbc13d0f2d001e0c08006a3f70fc4a1b46c98cd61b228fcd1f923f51ea609e87a8a88b57b4afe48459f5a21144a550aba1ce42ac35190eea41f0e6402983cc952f0eb41d58a96a023027402b4d0f826e4042357c67d114e238468786aea16b42d49075323874a4c8a152c73f0e860962128c2510549510eb1f8ac88b031d942c0543d9ff204ec77e4c81866e2b5a0cac6fd0df632020afc15f287a15cc3738194a87b057c2ba543b87f614925c6d43b1716197c5c6543b8cc619b464154358a5655eaa19c32f02b22fac0bc8321012a171c1bc93ad143516062cf8580a5eb19e497a4dcb8cea372aa02d43328094f0e37b93c28eb71be43ad53918dfa0aa408c8533272114be29d852f153d50c69899430a32f16143b291968207040c4c6543183ee09ec12c4d958182033c265436986d23652a17c0f10995505e26b85410b494e169c2806e85c34c4c170541182620bd26a9c1931aa548ce13d92328cc31984211952aa817466450e54078772281aa00d2fb04b14fe63358884983f307c62053eda26a25ba578c4df15e134466888a4e838f071c32a53c1ab0e2b8a9ddc6f70dd21ce4282538b8dee1cbc26c86e8a70b21043ef522f808a14221a8c34f06a203428f2c447077e027ca7d51c782524576197825e9c4716243718e970a0935f612c922f04b9342e28b82ea99bf1dd466f4ce38eea150466fc3c9278133762528e2299b31cb48f24ca38e2249043888c9587ae46ca353c123027d1a9635286a699270c9c6854c55817239dc02a94ca986f13848ae436f86de333261ac09b0791300617f90d6950319f46be4a65aafa3daa46bc541278116062c084d71ed6150461a48d391a60f6c9044699966a46cc34c8a65160a4f9c62a8c01067a4bdc46b91c7118e05142c688831c1e068c66e93bb239e337a532d3e719451a6634c8c0518b2338c66c86652cb62a5234cc69919ae4e149f346998d3218649f3869994ca3154600833d1502)) (q (ReplayFast.packedGroup 6 0x66494e51a7a34e4bc2acbc5850e5e38ec2cf8bdf08ca172aacac5891c5555663ff8857058a1b1caac47fb8cc608143fd92f0ab270cc4aab5505a62e54d2a7ac65d194658e236cd4f5163d07c637386d903e1346600c8d18a9430be43848302a833099ca0d4ceb835233ac13381e6888b1cfc22253b9835233aca01530f95f659245a952c1aa0a45e28b9c055009e512a7fac14904513b56040808708fd29d637b94ef2581278e7808f070ab23b52422c51922e51a163328a748b73197c37791f52ca622e41d281cb112a211204bc097261d057e8aa86e503f9025e194857f0e5e19c421d868513c6057c36886e30b72025a170c6f3283107be98981ef05c13f0e243844d1195244e18a927c88cb11944894695a75a43fca5086949de3085412f425384a60a7a767cfc31de204dc7fa4ec7819e4ee24ebc9d71d8e04f409c8ecea95752ac0bc4d3ba6ae2fb268dcd1b27892cc658a8d3b1661518e00d9462ab231a0440f558fa7461102ab8d571163d56369d694c8ab0f1d0c3a081790312467224cc4990d29435635590d4a223328c888522f80e238fc917530da00e4ca412e511ba61a09724cfc99f223553d61498acea4ef53d493b558594760a4c521558384be4c24130557d9cc20982abcd313170a0c6a9d2c70f15524e940165161826230848b081f6aaef4e6423d51ab8b2246ac9c455758e5e15f499351a9a352473aa55c18917d94fe634086ff0b1a46328d4d1a9271130863878c208cf719ec9b553d3893232828f7c2bb29551fa624d87e8a3bf1bcc573510d974e477a81fc6ef27f1157e269855e98ef47bcb084be19cee02e41d2841d17c10cae332903f15aa0cac63b447d8cfa11f263bc665207e2b5408c86ef110a0f3c5938c7711be21f426884d3074a0ebc2f28b591686443433a93d316d940fe0e788de8d93174433e86c885030b1c140903ea6434c8436193c8859f1cc4167549589a25252ab8cb19075a2c52846c6e70572313c84654ada95a13127dfcaeb039e2b4a60fc7090dea307c1754fb780023edc11c8fbeaacf291c1d78a48aaa3554451d4c2185763082167c2b7068a0c941675565a746111aab1c5432aba4232ab0c589023e4b6c969555d823e0f049694d258dde3492395c72b25c92aeea778abaaab704c466c4c318c2230c2a62c6652989555e15b8d12a29719c48a5843b094955460e78a3caa9719f45755493a1fa195c24f808ca5831cb49604dbb843236ea721c0850102097265dc217197510563968e42877f027c1df8414a8ff594c5754ab18dce2ac2a03c34528fd4236a03908ca923162c04e9492a2b3162c04e9490800b4f4400240978ce245643288dd3012e2432aa4c159230112962528650887310e40165547a6661e02987c3290d0a1b8c9874dbb8afe18dc6dd53af865a0e1c9d754f1a9e2475aaa2c4952991547698b8f36a7674ecc90f54e7886a155a342c43b0d094a36338928d0ca23e1ca73530f8e5a162c21d859d13c605740af930ea94b0bfc736531780565292260c4c10aad300e2c4815d1806047c96d918a92071cb433a8583120644a436986cf2a39324621d81fd262e1b8c648551d8436344c91f80990aad4fb69e89334a6f70ebc27b535f9a26470466652c18bb2297238ac555227d1af637687150d7a4d7a4d3c673134d2a7e33292c095372a6c54f83a915212a5e54b937aa583199c60450059c923a6a4cdc57f133531462bd8c508dfb15ec37e4d778bba35da626c5df20091f7e26d8c4c8d2f1cbc898806f0d2e1f7c0b2889ca3cb1cb4960508b803e4792105c1810415405e1eb93ec872f02141cb4dbbaa3a422a648cdbb13c508de11b8c9081cb039480b4aef85520aac5775543832a296aa1acb49223a50d2820cca3208155063398ccd0a1e30b4040809b2766155c91f86e50f6e05648aa553dac1a33b2a9dd60d1a2d54d60fe923f0881410688e9040aa63519c52d47198a721c64463888325054ece10d93171dd6324c24f93b2a3d319cc8f455179946545aa96d52d25ed54be19682ff071154b663c88beaa3b020c043857292bb0cb49e6495992b20cd44ae53a58262221a6bdd51d2861269e4d3964b0cf235ea8e9c0cf23a507c60f882f4a2471b8c36e9122a6bb162400d811f274935de15c8d7696130f6c016422b8e1a47dc584822b2796071428e935caa570d145cf41ef83de003aa91cb5f095e2d02a19d5e50b12281c01684ff286547a65788c2d0afe0cbc7228cc90536085412c4bff8cce47a2075c0eb04c12fee2568bfb17fd548633386691769547698981ef0cfd54667f48b18aa2f1be45db8a5aaa0715e42b84383830a0e0a7f3c72d1fcd298e32e8a628bf308642fc550196c229542968b4ea8bf1974a2f474f92aa1d3a9b8c085010202f40639370a9f7008c01285e29c5f3984a60474f8e9e1d340948e2e816f04a405b825c987730ec93cd27904d94ec690493b10ca953de2578a46a9eb341469184231a6d539e21a80d09c3f459470f4251809a0942a6fc66719f54476333911c821f1b9408754d78cd219945674d25875e3492a69c293158146de8db9282a99712f43d24c118b163042a62c61b0bcd530e350823aa95f1994a5754c1829645629f0c65d27c112069d1848094eb29d43bc4d19817a01c210ecd19043935363778d4ca01b36241cc85e295332a648064fb59f6e) (q (ReplayFast.packedGroup 6 0x3dc406a805920de279c13482a085bf03bc003907500163dc41148ee5048e47fc0c59077027a3eec137906b01fa06940b1835f20360bec83787cb092a41a4a178c531b7e41f495382df20750bee1148ee5048e41dc09e8fbb01de47fc0c58163203605c40d292ff01fa002c7b8803101aa001c83a834b24be4cdc839913120f2405c3ca8299931a41c2137c2291dca091c8ff818b000e41d40778299097a12ec9b48dd1000e41d42df90790b5a08a4772824723fe41dc09e8fbb25fe002c7b880d500b241bc4f3826f054343fca81913f2036082c839429984523b9412391ff20ee04f47dd80fd0316002c7b880d5000e41d40778e3702c641bc80d849526d250bc8348dbf119a4a9c81d4247800e41d42e280ef26b6001c2009074846750742a94229800e41d4036c40524e1002e003907500161ed47724007800e04a4003806d02da3eea113c26f2b5101b69278ee4801705b49278fba800f3dc400381892036002c7f680fb031a41bc03680c52522016c06c819b1c124c24834404581de5492003c00b1fda0114838800720ee47fc09c8ee51f760ffc94740b58d3e41f2003c04520e201b40058fed00b63dc406c8e191c36255477281371f76014c6e8906f016a2fb40b1816f02e216ec2e3901b0ea241e407d8489000e38248399069072a191c13c82472bde08a205ac1a300da0e1c0058fed1c32011483889551dca04dc7dd8dd120de016c7b880d91c36058c65c901b01f6144483c8489000e382483990690c8e09e41238ff48017062c022907101de002c09a921300363eec28b9077027a0e44772400b80da374405a907b06160114838800b1f760e4c28b8c4520ee012409e8ee4820b09fc24f8424816b0114838800b1f7603bc71f8ee5027a3fe2005c06d008a41c47b880ef020a38fc1c980b501060214043901b20d241cc7728031001615dc83e4105808a41c4036907b06160e4c05ac0531ba23112039d3552a3901b602290711b6241aa022c0ef008a0f841f380731dc901167b88457074a129c022806d016a031c6e88227263102d69488ee500b2115c6e88233045e38e43cc8853119616b469d829906fe0e1c1178e390f1e41bc9488e191c36066c14d80b504de09dc123907d0ea232e45e5849f02d23eec83c907306ae406a05ad06f01b201e40778839016a060c0bf90791fda406c24e81051c9223d466a82b717dd08ce6e8906f25223b9402c80d900f203bc5d2878f104a0a849c7826304f209fc41c80b520d241f40c1817f20f22fa47f6901b20e6041417d8e48844f41bc0418085010e52cc80d906908f60c1c4dc406d808a3b948358f711b66115c3c9883d115a024c351822f046640ec83e9069037239fc142822720e618bcab540459ee201b4023804520763eec9c0907b0bca49c422b803d27ae20a420483b709de41da9ebc79317494e06077840b00e54cb63de8142a523122c244907d179641e2036c0ef00d9250e22b8942a4e303bc039524f826e04f47fc8feca45b4ccc71c50ffa0ee04f40b18fba9b671e1c3c040ef9b6603ba7fcc51720ed36ce07890750d461aac83e907b0bf643fa6d8c6a30d5641f42bb907a93fb1aac83540ef81de41aa0ebc22f0466075c83447ed8dde48b2381cdb31b621d42140c5d1014227f425382808b3b1c0c19b868127ad108611d84210fd912a60508a111b7610ec39786750b3a489c32a86e30dca1b3c36b82151cb612a49388ff8a3b310ac3b480b89d0305e40ff8e8093bf057410d89de94af49b452b802c9b77056c2738e5a9abb19cc19782611aba026c6dd51598cfa19749a94c4595523112254c58b017212a42b751158e6253348ec49dfa5a2277a35bc4230d6d44263798d3ca1971cfc197809527b129b6536811125e21ff43ff929910364cb46d74a6d8b1602841978a6d02f13cfe3788f3e9f6f19d425b91591b0d3ed625b80b89b9b197ca1b4d078e020cf4ad04c318c4a490486d4be38de64d4c36291a490e3135caad95148d3b0cdc5794241a2121a74120483f8ad6432a3cac38d08a61e545f18090902f30c461745f58df617d4a874689907e3edc7da464580fa3732252c00502910d0e2ac887086574f6c68340058656328c1928005249e5144167862503b241041a18e0b20c20e146a743438e1e493c1959041059e00143128343064a353c9268223056e55e41c2940686870cac8208ca3064a493411182b7000a55e41a282cb1cf638a41398343102e4abca0d434399460d1473d86cf0ce24934110830506be0b2c1a181871d5212940cf842a86570014a2882cf0656490431281d924a2382a195d24d056e0b3c396832b0c8a4654948432b864a493411182b7000a55e4ae3924f0e5a0e143a84005856e4e04a93800506561d14725818925190cae39685d90656001492783252082000c6a786890e1a0adc3749527249a0e14a039115033e39d2a80c11f09b94a360cf93d08657068c16785d9056e1cb48ca832a800b493c9268221056e4e04a938325059e1cb4323819f251a1d440c486f701a20014820929183460caa946d527056e1cb42ec924d27021d940cf8e53059e055494691950eca4104195d5010655493e0b4952686572d845b38b4f15da0cac52a4c87a5d2493a3b6d041190d03b600f80ed036a1cc4948876d00dd3cc68c2806e81db1cc49cc8071018603b48f38f30ab33) (ReplayFast.packedGroup 6 0x3eec7728033000e018c3c4886100264a2c838401381de0fe47594009801241ac1c18ee500260bec02a80111f76077c07b8fed000e082c0eb88c280130e0c0088fbb03be03dc7f6820b07060dfc1178ee500260bec02a80111f76077c07c901b010603dc7f6800901ea41d406c8039000e03bc1838f47089611443c39073072a2e8441f81b920f241a424481051be241f483781870c890bee009953305f60dfe77280111f76077c07b8fed000e082c46141df80223eec01c800700260dfc03583831dca3d1c3c2920b023613a4461822f060e112c0ef82fb845e022407782fb259a42d21c1c04500250dfe1bf8013000e00447dd803920ea41dc839845107060114772438387de0c1a1bfd07501b20dfc772838320e64aac3c99259078f144417e9078870701d4009437f92aa004e83a800720e2377c772801307c60dfa009d07520e2001c6ef8ee500223eec009837f86fe41da009cba50f261eac06c84ef1b06004c4a1403d810e00447dd8039000e3d1c183844b227e20fc2aa803d20350dfe06c80111f7600e400384090a22145c83c8fed05fa03dc3d9928724162e94048811b20e2112c27480491b190d5e3c9925905fb00447dd80070a2e0dfa17dcee52076001c17e906a83030604008942108da0e5402783cc830311b40278395000e494c0c0945505f50606027846d072a150c1e6407580223eec003806b0a22145c83c8fed030a50ac8bb87891e8e2554772406b87c203bc03a818100d501d61f080ef20f20e0c03a835687070f841ca849b01de115c89f85550ace0e0c7599074870700447dd8007094e12241e38fed070612cc22a846582ca3dc21e3c3e10022145c105915b00920f1a22bc3e1093603bc231846d20ea3dc406c848908aa3fb403a820a88ab01e40088fbb000e03bc07b8185243a098c95643579dca06041f080111f7600cc003901b08aa112c231846d20ea082c7b880d91fda0d5c0484455a27e383c1e2418187c203bc288907707de41d489684630ad62f74263403d80223eec07c87830f0a06bc943814d01de06040bf907920de127450d918300790dfe73c8fec86a7156473342df88ee0f1214cc44b08a20f1c0278f7084df0c2c07786ab0d3e41ac1a9907c82ef4f549bf8fc280d701d477240118022115a01ed0691e6a41aa008d3031dca00c4008907100a601ac0038163203600f47f680fd25fe2f740bb90750726082c183844b08a2494c8398087088e48044388120841741d477283ef1ff105de06a80590b5a001c2df912d20f241cc105855904c6241c24a8e94807b001c0be803d0b7e41e412d87b32462485c2aa8559225a41ca01ec0fb02fa001c64c90751dca00c406a80070f1e1e0c95580911e8e41cc22583ef072a494c83b401180d603bc01e90770022001c0bb4229892a1c5a0bbcee51bbe171483a403d81de058c0bb803d00d6001c1f483071bb6112c8398bdd227d05de9308ee480d7001c11483e100d605dc838829904de112c2348f71007a0b7c183cf4701aa3762137c06b04de0a66183829920ed0c1e035840104510a660358229080a41cc772817720e2001c6ed845682ef01ac1fc822880d705dc0358fed01fa0c1c14c406ba0ea08a422a8ee506fe01aa22ac30720e20ffc114406b87c2001c035439187fa41ea1bfc00708a901ae06e878300d50c1e183907486af394412d4307860e4c0c7724307800e05b41bf4229800e03bc114907106ae319c772839120ea4f543c192490a2e0c1a1c8c0ef26b50dfe6ef8f7086af05dc1ab8a5920ed0d5e1ab822920e2001c077914920ea0dfc77293d50f0649242908307860e3fb21abc0ef265e1cfc3a0835718ce3b921abd07920ee08a407783570b5e41d40b694ac86af001c83b822920e20fa454742fb953241d2114c22902ee518a150c41f152508a64c6817782ee41d41c88ee5045241dc15082fb1fda0d5c00381632036096c8bb87891e8e115e0b68f7088ab4924183439185420dfe0778c6686af03bc1f183ef20e23b94029807085f70a84114907702ee41d407782fb07c60fb41f7907120f63b9427d8501245d0bee114907702ee41d4150852120f216bc17d430784b6058c80d42fb800e2a3a150c2a107fa3782150c22907ae22ec920907a8453150c11442478c22185455b422982ee41d412385450451091e0bb907509fe41c412384e9000e03bc5478c671dca00dc9ea87830f0a492441383b30026144428b90790b2e4a8c7f6424781de0f9c0088ee4845313fc83885270222001c22b84551ee24e6477283e714ce522c54a41778452131412382a120e60f84838838d09d2001c4b781771ee200f422983b3105a1e347a382df880a3b92150c22904df03bc24984ca848f08a40778f38845303bc114849527265022114c4012a89002e6478fec800f001c83a826f2a8a386c0039075048e08a477291ff20ee04f47dd826f01fa05bc70c85bd0542058c5ee85bf20f2172480d800b1ee200c406a94dd131a41c43ca907308ca1e92150c5c30b9216fc46b8471092a357a137c2291dca091c83b813d1f76058c137906b04523b9412391ff0316001c83a82df097603bc150929d20d209942df90790b5a41dc09e8fbb00163dc406a805920362f7410590730d1e532a150c00720ea0b7c2df9079097a16b4137906b04523b9412391ff20ee04f47dd92ff0016)))) (q (q (ReplayFast.packedGroup 6 0x3b94019800700721e14034403980223eec004907709de001c0228ee5002641cc1c6800300660f84413920b0766114c7b881650086360a004c00307c200447dd80451dca00cc009907300fe001c0778401080e0fec83a907b20e203749ea8177089a0c2c1c683b50f061794412903b1ea23a84355869f0c5e41ac83e8f2d0a22128c046907920de164c1134003808a3b94077800320e200241f483e700c641da004c00920f2000c83880451dca001c077803905fa45dc3c493d500c741d424a93648073000c83880111f76001c83b915f007100260019071008a3b940088fbb000e144428c90770a0e018a001c0111f7601147728059002641cc03f800701de01ac2bb907d091e01b483a80dd0006144428b90791fda0bf407b81850f66496494f94590c8a4a1c131826b20de41a48358375053a08bc12292bb1ee1000e004806d20ea0114772800720ee0fbc00190790b5e2a3a001c06d20ea0114772907707de000c1c9801320e600440038519151612fc14c4003808a3b94036907501ba004c839806b0aee41f4247839300223eec019800701de112c053907707de01943c688530d4612d483585af20f2063c2508b7f26d2000c15040a7808a3b9483a80dd002641cc0088fbb00b201fc00380ef0a22145c83c8fed05fa03dc0c29259253e5164131826b20de41ac1ba80b90539002603680a700123dc2053c0111ed602460278d4480db03bc24a84c91c3638640778495002641cc035857720fa123c0088fbb089611c40368fed0a4241e426685ad0b7a02440b3901a812303e41a1406d81de02447b8806d13ba41e2036c0451dca03540088fbb0066001c0c2942b27ee1eca035c0451dca004c83980111f7603bc83d806b20ea125489a806d1fda02447b880d5014e0fcc83b851120f212340c282fd08aa1ecc80d923106a5029e0088fbb01ee41ec18580451dca004c00380ef1e8e1e0c92492a30256096c9f981850596406c83790791b723cac05380031665024623992ca80db44d424a907b061600447dd80451dca00cc009907300fe001c077818b0a420244212907904c61234036906f030e02d40a9906b01b6491a05ad06f01b241e2036c49520f60c2c00980ef0612286c47b841f0bb22cca035d07b00d63fb40c5826e80d7001c0228ee520f60fc40088fbb00660374032878324921e1c253830b01de50ac12d8185203641e4250806b2559011602280b520ee01b483a801320e600447dd800720e200fc1c683e3089a13bc1d9882b10c20384205907b194614fa070c0111f7641c4009907300da41d422680b520ee13bc1f180e12aee3342070c0b50022457a05ac0ef2abd02ae18b8b9e814f03bc0418db9002639ac20f409187e63fe2021c0f9203500f618580ef0d561a7c8358cdd20f9004e00980ef00863dc401e849308d21714265403d807a41d203ac55527d101ae06590751dca037402c80ef00d641bc0c1807525224da4aa7906880eb41ec4fe907480d741ec83a828b016900f601e9071000e01d43c193d500d63b9203ac01324920f1a021c04300d703bcaaf801280873b9406a800900223eec01e9071007e004c61e8511089641e41ab8090807b004c0c080751ee1004e01e8f710252010c83c803d1ee2107400980ab0299010e01e8f71008602840ec8011007a3dc4021846d20e23eec035901b01f2112c2349075000e41dc6c184490f124f54772803f07c613bc3d7882d076e40ec2f2938120f5010e24e80111f7601ac80d80f9007a3dc483b800701de054483880430146038400f8ee51b061e5c22087a7014e15546db404380223eec0a89071007e00f47b89077000e03bc117811b003e010c02696151dca40ec31783e90856098c10a9069035608343f2878727aa01940a6c1d720e9046e0a890712512046c24e80111f7601ac80d80f9007a3dc483b80071c32386c6c187a7035e05d40ef8ea316060e8c2aa814d02fa05fc7f6906f05d24bf20efc6730c5e0cbc80d8087002203bc70c8415085608548348dc920de36e41bc865321fa46441aa4151807a06047b8411b80d600f47b8907700223eec07781df0ad21594105811b09de41c4236930b009e0542105c1df0aca15a4035803d1ee200447dd80ef005e00fc838846d261605468b4840f25a1046e0088fbb00d6406c07c800702a21f1c3d5811a82a3077c2aa830500223eec035901b01f205420efc0ef0856461431780111f7641dc01e8f71093a4eac83884ef007e0c14035901b01f2001c131822120d2046c3d387e103be083c0d381ab045e46c481d41df8c5e098c1828221042241a2055cee501ba004a035c465007b107410581df20f23b9483b803d203602ac004403d873603540088fbb0f2e00f40359070841701b400441df9dca035400941d7a0ee00447dd8469227e472ca2a83f908061014838907b1dca13bc06d906b04a240ec2f28b48802741dc83980111f763b940198007002641d41f785af00ca1e2443081df03ae14f483841df893641ca0ebd077002641d42d78ee507de122400380111f7600cc032878d10a612d422593a723960f14082cee520ee41d41f780111f76001c01980650f0649247a18fed031609bc1c84013a0ee3b9407784930026132c0088fbb0066001c225846908c63dc483883e9060d03663ab907c80c70fa401cc4ef1519004e2d690770022) (q (ReplayFast.packedGroup 6 0x28fc5258d0714810ede307861b1f9e010a1dac6110cd61bbc2a284d71bd64f7c25783a5247629321c8c73f2b050e0e534904880cb0cbc032437f8e5e44521abc6731de10d4e1948c02855f1b5c15743438e6254a219cc17d242d064e0c98912864b0e6c24d93eb11a10c2632e86ae860f17648b742d18ce617e2157c6cf224508f6334823c855b37dc52c42818bb21902100c65d0401049602a94b88213137c37a87610a9215e4acb8faa814f0aac89091a5119e23ac0889299014d018e334861e8087291456e8063162a0a0409283310de60bf44948925124e010c19a833906762c14398832925e60adc4b88b2b1b3a0c6c32d8145110a233c46a87791036202442e919b05a22ca408c81091cde305c16282ad059216641c682af0082464c91242d18a92161438386f52b36135c3ba82d08087018c58a8281024a0cc417e87070dea24a419a8b050e620ca497982b716560c6c02185892b36151426b8505023e0b461cc92fb140d010e5968add1652010c63b406385022b7417e86f50ec60cb452281a3059e2e0c5968b0516520aac49d81191656018c8d2428195e60a041688ac485030a0458a8af3024a0bf43b18307148a2b7415486f312521c0419e8b05165e56543ea8b2902320c945958c170612217c2e88807166653640e59540864b2bc450085a702ba03bc237430989a625f460b430785fa1bd46f9833d16090b46522866915ba0aa417e91a52cb604446818b2885031a74092ca4505fa2b74494812505022ca42c4854509ae14145c18111162a59741558b0516de2cc2140c12515ba0c2459681190a5a0b44595857f050216345138c0a85a314b456e811905fa45ecb088b0510be0b3c411836316290a061408adc824b2b741848b2d15e604941688b2902320d0c595857f0503280474d828116090b461848b2d15ba2bcc15482fd0e0e16242a284d70a4a048c72482d11d360c1a092cadd15e6049459481190b1a2b746e291ac824b049456e8af305520bf42c4959b0a8a135c28281112cba0e4c5bf8b1506e21c9a092caf305fa04942a2832516510d0e42a9610864b0c245968add05520464b2e8b1505fa1d8c19686f52c1e592432d93cd165504964fb852115e60c2417e86f50fae50f44eb82f9070a066c1be816302e21d44092959b13e612842358790824b275c088816d02c62b74594804320023c448168f9d024a1e043c181af002a45ec90b43098612068c58a4309948a0c241948b0515ba05bc7b591c516510c2617e89f706121f5c4b8865b22122b72184c35f05fa201417c85490b0a2b741848111061a0c9447e8b04864b2b742c282fd0ec224a4398835112e24a0432d858d2b710c362d1849524850c2617e89f715ba1bcc7b58b2902321f8c69e865b12e10c1e2c88b2a85fb2cbc8d9866516690bee01a910528310ba665192f685434c644d0429d8bae24da05ac85710ca02d214ccfe326d611349e4428b89ae558a13bc66529bd06ce399881522ce2ebc8c385990d8e06cca5a8c4884771bcc33488d482ff19b4625403f839e174433182ab040a2ecca4f8c2510061ff401f87a3112a4a642a3823b0c7618fc6d780d708a609dc247817f24e50a060a2830c84df19a4358425b8b8a5632128ced3026e3f741f38fd2844f162427642119f921c847ec420f89b215ec2ba846b18a1083698a8a3c84172664abf41df95de46920ebca1109b2462c0b58e5a8303160c6b140118596434c78490d71f2e425400183ef002105de56b8abf039e2bea0a9d551149d05469289060829b1d44369831a8257084c7db411b8cfa162c33a8280820b4f446ee40f99b4e16da077c32504260d1c18f40e186624f1a053c1cb01b101163328669008a2dec02280a7153d02d62698a86814f011432e866514de2bac6098533223e22fc43288570df2264419780a1014e307464884a9142219e41d28a7b292a13c2053c5330efe134c53c404581c2199405a80f9014e01146e0811100db236c88f81cb117e203406c40458cca03e405380ef0e5a038405a865b1a22160c022806d225213ac65191c2808b199407c80a7066a011207cc0ef01c2199405a80f90a5e3444481806d020a0efc66b960d1521041610d8c4d064e5114198804481f303bc0708665016a03e488f88c91046199407780b501c2086c4d08fad051e072c1b393f500da001463540f9ac1a50fc0888c91223e2a9c45f84d310ae219499184f081df1974332953b15690386332866914c258345e040d98b160cbc0508e811f5902d633386652a7a443a053ca7d2c1a3272022cca3008901b65f98cb52c1a2a12035cc2b102d01a606d926b006a34fa032c09b04b9018e32d93cc808b444497b88c9104635c2021cb2d0a5a2ca201ec043007200f49f34043807200f414f86d903b20c0c82394bd23a20d9a01ecca300730a7c0ec8b2524a20c0c8234013923e51fa008cd6f0f01002e34092b480132c4455440079476310c52140038006001c83c4003807241c400183f920ea011477280dd00120412003c011007241c400183f920ea004c83984511ee2001c0228ee501ba059480d83fd20f60c2c24380ef031e1284068852104c6002a008c007008a3b9400183e100223eec019803920e20fe483a80dd00ca1e34429801320e6121c1fe907b001241dc25a85af20f2063c01e403980060f840088fbb008a) (ReplayFast.packedGroup 6 0x1d041ce84390dee1d0439f86e1004a38041b682b700420cbc0b6825d28820bac26b83930a2e140a012c2b9004a10e439f82bb056e00841978467093605b422980cb0266063485f82eb1612446a24dc7410739114e0d28bed0182114a233c74105721cfc15b8021065e119a21cc2bb05720e14af584390059119ea25816d073910e61c287410872499c1814439857200943a0828b08720eec27f89f288731d041c2959b0605090e04384388043008415b80eb04850f6632991dd0cad03ae00c86730e5a0cbc70b809b26ba55bc8658357199101c69cc80eb00e1090e01082b905760cbc339824314ca00b43728b0907360f62121c02105720772010c58904861514010846709273dac19786f704a31d9c20a424388ce5082010c46728421cb48ca85df0bc251a4339870f065e135c37b82430042006c09892d728624c049d242438a862e0c2338f6b0e5a46542ef85e128d219cc26b849303ba526402a844f04a2090c9d842518be218a42f08673065e35f432584c5000e010c65b851704a1124e5c184671ed651a4339870f065e135c37b8a651fce113c33986290be2123c04d8260891f410466984c50702434a234d5eb0059119e08e870f0e5a19cc19784d70dee01cc532811f1fcd114e85f825c885f0c2c0438085010610bc4e090cc867b32ec0a442b38d1a0a3212ad1b528f209620efc2551edd029e23386c326f500fe159803f014e001c0ef91bb03462be459d86672cb5077e3b18b710e0e1c8c2299594814f00fc15987630e0e1c8c30786f52126029c5b895c127fa0e9408881a316b637f45af890f1615029e84980072376068ca2f965b15f100fe15987630e0e1c8c307800723761bd42d6803f08a6077c8498dfd28be2bbcb108b49169a2c1cb2b80a71591077e3b187070e46114c92b860f000e44740ef852d166e12bc5a586f31bd5077e3b187070e4644748dd8453000e077c2578b372cb62bd20efc763223a46ec92b800703be046419e8afd16c62cfc15483af26f90cf60038707237625942c6833d0afe4014908433d82320cf462b930e867b11a457a41df8ec61c1c391911d08a6495c379860f1bd62d2a01fc33d007e001c02185370b5a1d8c38387232b2a0f143ea8b3709561314446403f867a001c021853708aa16b4159876323761bd4849858b1bfa3f1cad281df0222499c4978b4d169224c4583803f15910cf600380430a6e11542d682b30ec646ec37a8119067a424c6fe8fc72b4a077a19ec33d000e046427480430a6e46ec57a82a90faa4df2234d64916710cf600380430a6e1d8c38387230c1e12ac1d493e310b620cc1fa42b3856646ec3b187070e462b7c0d18ae515ae183c33384af08d22ba438086811b7a463419e858d0b222b645008ae288d32b7c2348ae68567068c37a87631bfa2b64572909315d6162c19687070e46183c0038ae705662ba492b804313ee12c429b88751f8e48f455e820510a22b84ae084d7089a4f2c84e42b395ce2b9457587070e46001c37a85ef0c4e114c570840b0a5a0acc43a8fc71579041e97e810717ad121e2ec85fb227e1942237c65d2cb511a692b9595078a13142948bfb08d21f9c8734469a4ae112c1d59595098a0f1487344658946326a230c1291ace098222bc02700364664611445593ee21d2229c3fd2b81114696b92a6889b11c42624449a9424972220d2cf16d510ae37791de848f091c559861916d510961d6944e883f046479f440797662c2a1e3ccbd1a0a348c3308d36876b395c06f80d71d7d0d0e38285da840f0cbc20a41d18cba19ea0bfc2f7036904562c89618800f293c0bf8a470cd6001c2798a54800f293c103817f000e559c8fa8a531492291c3358a3d0dde23bc476916b279207440a981cd1e7e174c08a876f1e961e4c52694f72cb202ec2304207878e293a003c3430a4e293c0bf8a470cd628f42c4800714aa18648ed88b70d79001e00381530396293c0bf8a470cd61bbc1da8a51080e290c5fe88852532229c103861b07ae010a103c32f149e19ac51e86ef083e2934b2c8a81051e294c1038ccd03fe526c520441f8c263d2c021871314a5101e527817f148e0ed4528876317265652003c5890686149c527817f148e19ac51e86ef11e2101c30786190c36184452a804314a21c145c9861313de388c3a1876311d60be445c8779148242343d1919b0bd64e2c00384db2a6a4a4a203ca4f02fe291c335891f14790efe1df8a548687293c1a183c78c36184420380428687293c0bf8a470dde0d0c08883c71ed62d5c52643c7949e05fc523866b1492559c9904343878e0d0c527817f148e19ac51e86ef2916295493387070a8a1d048af8723074a183ca794343949e05fc523866b147a23c41a18a55078e0ed45288e97083e010c1d5861b281e47d45018a3b14a6211c45489a6883f293c0bf8a47076a101e1eb8a50878f293c0bf8a470cd628f452495671e7d0d0e527817f148e19acabd417f8686290c51e8a4f078e05fc51d43c78686290c52786ef0cca34f4a8f8331066a28fc52082b72aae4a1452981ff0ba24562003ca43147a293c3778a3b02a6001c880955505850efe9748a4e8687293c1a1909325d229521a1ca3d149e294c32f834302a607844758a4086870d0c0d18a4c8687293c52985d10b7219d45278a530cbe162c377860f194629549f895750686))) (q (ReplayFast.packedGroup 6 0xe94220406b8386150c6df800909ae01ac617947b190a0aa412391a480d701ac1568233032a31ec69482a90c2a091ca0a4233832a08ca156cd0118be47ac123c111097d08ce333950d0a72091c52d406b947a2b9403587191811070e6f08543001200fc04fc70707fa0be439440718056008633985e10041008e3398023010a031c9c1830707b1008610c83d8802300b4af292e28013135c0108009013e00440388dbf1bc20ee40e1872f088e01bc1eb872f0e1e478c119943b05e212840cc94230b5508ce02a813122a2114a0e1c0110dee01c46f0870f09ae4c72038c6f709ae1c3c0108009002201c404f8233038509f698881b4846717c431494990f89070e98b8e1e80e3004426b807100aa0144969407189ae1bdc038870f1b360042072d56d03b901c639c872f0022008426b83db07ba46140388509293205b49c24071971e135c00887392ada1cdc19783c900e2346476a8e431bd206d2038c4d700221ce4ab683c9171e0084397918500c20b2c038946d01ca351c28b94990fde265c3f181b5116203dc03f82d9030a12349c287f71082092423987bb1016492c92a40e589ae1b7400480210e1e4eec29281312606114a038c4d70e6e15042d28e2f04fa0a0c4d040118012008438784d70dee08cc0088023010253ec21386e8802308cc0388de10772135caae8227023a070c04f870f0dee00b40089313239a0c0c39b91c70369004626b80712aba37841dc8227023a00b411981c30a8636fc04f800900421c3c37b82b32876546c1fe83d307f20ffca8482ad25f60c0c17682b92652039492080108567070c04f80090e1e14841d842ad8e62114c0378ab924c1070e038854309ae12fc010823300120ab48ca94fb00e236fc38784d70dee162414592fb03862bc41d1918f02d6169c65741c389ae1bdc38782ad004208cc004919529f601c414592fb249a070c2c4940b0a8636fcab282b305ea54541a68ba307a6068c3c842b38dee0084156870f00e2002426b8233232a53ec14592fb038604cc0cf83d3053603441a582b2855b01c42a18dbf00120084387832f09ae1cdc39a86dd0e5e1ce453293bb0a06569c037811d185a0d341a584c32c9e4984229423387ae01c604f80090042135c37b82ad1ed610e4038941f0a12462c39c870f2aca410426291b319a61db4879407180e2027c00484d70dee309c1198c370c1508ce03884390466309c2f7809f065e00241568f6b0e1e135c37b83db089a161c33a844f14ca0da40da8c2128a50da6197867514ca1c3c61b83692822514a226d0410792013c26291b319a6123c844906721624ee47d44233887201c404f8009055a3dac26b86f704661cdc3a5867524de1424282844d0792012418191b31f96434c7848a99026e145c7fe4233813e0ab47b584670466457a233c589065e01c4004809f09ae1bdc23382612732013c24d873524de4b9c1e4449b94e21d42233c32f0dee119c9cc8f33093621043a8449b80e2013c00484d70dee1cd493780a10791119e156832f087201c47b5809f00421bdc3d6915d0dba1cbc213933911ee36248c28d4b08fd0dce61a92d280e3027c31482ad0012008438784d70dee0dcc0a78071232a126c2f14071855a027c2f8807086e70ab404f85f100e20dca217d04119a501c619784d70e6e1ce43e28509009201c21b9c2ad0012008438784d70dee465480692d2855b1c3c0108009013e0dcc32d87370cea337c3a586f71c2655fc1568cbd2082334c950842e86e7027c00480210e1e0cbc26b86f708ce0dcc00e801f00964574a2584272b02178c3058d1f05ea54ac18143738012008438784d70dee12cc8ca84b506e6473430585e286e712d41b9832f14ca53f21b9c4670e1e002417a84b3232a347c25a832f0dee177490a84fd06e61d4225ac00909661c3c37b8e1289670cbc038809f186d119e1978a650012008438784d70dee04c4233805300e2114c1cc83c9005a126e97d8fac88a71cbc8c2845288cf135c28b93b488a706d48fe806e887318b404fc5890a8a5704010870f013e1cd43978723078e02848c28bf6878f0ff44f942b982da095a04fc00909ae1bdc38795c10a8a16246279267073200fc90c9371140e4bec7d6957f013e1cfc1fe8722813f0cbc2c486f709ae1c3c93392192b8215146278009073200fc9b88a0725f6535469d8258804b0f1c5b5400980420adc15c8009013e0092172c48f17d9027e19784d70cea027c22780512895009601082b70012009419782e5009e3a9c9ae442f9a6233fc67086c91a590b9600484d70b123ab2039c62d18c5009626b8589189d002615d82b9004a00b4004839311ad002615c802500e60a2c370832f0012372c5f882e52b2a0c0a172c009172201cc17282b9004a0a2c370832f1b9659049d6865b00421a4c1b685f10c46434c86d8cd31532518429d930486db0ae415d8b0885cb1b840048e1680e72e0c65e82b9004a1b8419780091b964104039874b051627cc2938b6116ae2d0a039c6e11c2d0096370832f0012372c01295eb17064e0c15c82b700420b94039862d271a0dd41c0842e85cb1d2c0ee8a6480e7150c9c180c9018a0adc26b896f0b56545417282d707fa10ba012cf6b03460aec370870f09ae1bdc039937080130cbc39f802511ae1d941c98008804b1cfc19780251552390c1c395ea804b) (q (ReplayFast.packedGroup 6 0x1a105c03f0a4e1d8c37a898b120a15142a589ff13c2117408c820f137e082c89289ec841701fc03c820a841f203c4b3420983762894509803f0a4e15145728b471212046489741bb841206ea105c4ab075213e43b9845a84131d8c37a845d12b9080601f85451311070e425934a838301fc03c807d1f5e451c31e41bb93261bcc0e0897703861ccc3f981ba838719a44bb41c18de607044218849253222e44b389cb038627ec3358a2e8387324432e8a3683831bcc512807f00f201f47d789fb03823a4451b41c180f601f464889cb0622199451741bb80f201f42a38a2e82d7151401f41018bfa2a82079c6192a59022e2c5867108f2120c04e824280e71c4401e40499b56367c3518db4804b1bcc95040218b12008426b802300920cbc0bc80a1073a0dca010c1c10012008401286f70046012407580f3065e135cab0928f276a022c339811d050205ac039870b0376266408091e88383022c0118049065e135cab08021276a19cc08e82811d6906ee004832f09ae1bdc385946903860b020b5caa306aa0c040b58006811700940108023251e03ac004808b06020ccc003835512e605ae97f943c8117135c01093b507260024010802500e6135c9da80f3023a008c37b808b1e6e2fac105408b8046022c2b08ce28117002497f819b09ae0cbc0249561023a0024010802500e600b49da808b0dfa4e6c10780a1053601aa045c4d7065e0124ab0811d001200840128073005a4ed4011816b226e234c045416b89ae0cbc0249561023a0024010802500e600b40cf93b5004608248a4808b81723622039c4d7018a4e0c0d1933101161c2cb27402589ae00849da811d065e0124ab08589001200940cf840f00e657bc0088d590692068c60d8bcc80e7135c1c993b4804b30641c980108043008427f8541023a03ac26b832f009255842c480230dee01cc01286752bea08ca039c673082a0a040fe821b247e1d9c0438eeb033e155a012c0210a82047407584d7065e0124ab080230012009466980732bde0044198830b147205ac4d7407381d6008c2a0802519a613141ed868d0c5634e42f890fa804b008c2a084c50012008c075928f09fe4ba40128b2e804313fc011928f01e603ac00486f700420d548f38c7d109e01ca0b5c7010401008627f854100464a3c075800902d6008433a84c500e71a64012c2ff00e5008607980490b12067c27f8541065e008c26b9561251e047407580090dee08cc2628021004a06ec1bd9204804b4d9c8a74021804615042c484ff033e08cc01080eb00124104012402181e601242c4819f09fe1504197802309ae558408e80eb00121bdc339841505024ebc1198699038206ec28a85111756288c010802c8383008c2c4854109fe067c079867304661bdc947837b038106ee004832f09ae1bdc3858fd7058206eca004233814252b473b41c18ce6150407580490b12008c2628c630a2218ac74d848682d713fc2a0832f0046162402484d7251e03cc08880eb00121bdc1288301066625cc85b8efd02d60f9c85c80f11b2e125428a851117564ac44a5416b99523164a638c0481e703ac02480230012135c398872d01e6150427f816b06020ccc4b98e6282d703cc0cf928f10761f6c397872d0a2e14448c289970fde22744a583391b2e1f3443986871d4103ce39786d50e5a1cc48c2806f1ab20d5463e8525034651b2075c0230012135c37b8545007e03ac39887350dc20d54a5d832500dd03aeae0858924ce002426b87070a8a0e4c08e803f065e0124ab080230dee05ac3b095eb08d2004479b92fb1f5a082a024c1630091039607984c50cea52b2024c4d725a60e4c01184d725a607041e48009009203940e0823309ae4b4c2c49267065e007404d80eb2ada45cc12b873f1cd654ba119c58924ce3dac011862d2366123a0e0c04909ae162493380230dee19d4a779179038230dc70041c189ae53bc0508675065e4d2497340e58092020c2c4832f09ae1bdc398815901ca19d4a7780a10382380403540e58466008c26b837302aa3dac2c492670046039431691b305c903962c4832f09ae091c130806b01c9091e2c492670092008c26b92d300121cfc1e48d892ada095c055952e8093135c969858924ce3dac0048e490106008c1978301048e0ccc145804902ba055415683c906e655b4a558257275a2fc462d92690b56334c3498a1e855b3dac2c4832f09ae19d40508abb295601aa024c009066616249338f6b065e25cc0248675014252ac5f8922b1341012600483550b12499c18084d725a6008c11783c906e601247c7894928923bf2145c4d707264b4a123c58924ce124a119c4d725a6162401183c906e603acab6850e838745942f082d0832b4f3c12c416b865e372c715802387ae37841d281c300464ba422040259a721a3417f8c30804737841e083b90a8636fc19784d7004a19cc25f811d00460a041458219244e195c24f914102da01aa012c1c30a8636fc0049467004a05ac8e592771946550a0b5c025038636fc0ca816b24ed06566f08dbf02c631420b5c009032a328c6df953080d74d1c13040258346070c6df800900d608cc0b58333048e0092119c1c325d208ca0b5c32f0ce63dac6f083c1077236fc08e828100460a2c10c92270042195c24f914117ba05ac6a14247aa1238ea035c06b25d201ac0e182339bc2) (ReplayFast.packedGroup 6 0x127c1ac819301ca094421a913e828f02ac07580ad028e064c1978f4103820a8489f41c1819609fc6a194f0832702b47a0807900fa35fc05580eb065e1bd40e0932b06aa064c4d08d430e1255920e0c0ad017e07b20a3c707015603ac66786f5028e401c072927d288e0944396910281cb02fc056807b00f203920a3c0bf015603ac66780ad00f601e4603818901cb0a6c7b140bf831e03acb2640ab81d602b40e080e5065e02ac2c5814700f601e403e80bf019a05547ad817904364fa4a6e8395077a08ca072c0ad01d60704055807b00f201f40728f5b04364612072c1c101ca0c5c5f689a081cb32ec0ac80ad01d60704055858b028e03940608f871f5a268480981dd04fe08cc649908a81cb056405680eb03820cbc37a8dfd028e03946c394910721039603b81591f6e02ac2c5846301ca487c1cd8c108157051c03b807f00f201f49a78f7d1ebe3b2c10b821302aa02ac95f8fb51f363e9c89d81568383070439880eb015a1bd40e1818d041e3d040c993ad1d46563c90f870924fd083e10d93ad1d45070e05680eb0382070c1cd844683db01e403e8f831f021d5c7bd41c38a1e324c9ca950483834eb4056807900fe3d7c03e8f7d062e3e6c0aa821b01d601e403f807d1efa4d8c2d5815b9f4e055e3ab8fa481d702b40ab89df275a03ac03b815d1ebe01ec03e80791eb6085c10981c100ee458c0ae8f5f08ba5374b0a815a838315fc8b186f5028e10cc21b80eb02b6063c3b48ba90e0e47249d090c907ae115a0adc57f065e05748b186370ae24a9c373826123064f120abc0eb02b602b489081c102ae070c33a832f00ee01fc03c807d087612a49a78c531ef9070e0e1807b00fa28ac4e390e515d5070e03f807d1d21070603d807900fa3d7c7ad843b1ca6301c7b28f5d0eae1d5433e807b00fa271c18789d882b703ac056807b00f201f417881c302b63d6c6038f5d06663d7c03d8079048612bc21e942f1ec1056e07582f10386083c0b1815b0381070e03d807d13e22c2c5a38667230e1bc46c7415b8ad601dc03c807f00fa02b47be821511ea08642bf86f5040e056c0ab80012196467475e81c31f3e01540f641c3814a003403f80790f523e8c38f8f90838319cc0ad80eb0afe02b403b81c3199208540e041c3955610fc2bf8e4509be0cbc05681570ce64c3437a820702b603ac39780790182070410c8d350c9e32940b180012956561cb2082c1048a09240e14245848a092616b8f851f261a8c7cc424587ae545438f8ebb1f263d5c09b8a988387545438f8c1e83830cbc12f825d254e52aa0d9c1c322e902b6050822f014a02b405780b100f601fc03e81c1048a09244ea89f114262c2c33391870366204c35d8e8c849301ec03f807900fa0ae44218faf05a2273a122c32f02ca070404a809b014201ec03f807d048a284c12482b31441092604a809b065e01dc124424580ee0914124d1550ce6086c37282bf29260c7a122c07f055a27b444c89f8838305942bf82e5060e15fc04d80a100f601fc03e81c105e20c441a49033203e40ac12482450506401c60794b1019a357422f434980f601f425884af13b626dc8c3881511d252241eb89408623028418884af06670cd44db4311865e1bd403d807f00fa40cc80f824d048a394c9e6902120721a84813871d206d0c1e7a2933685e301ec03e89cf1362199c1888980838315fc03b89df227a2c0c1d1858d00221394ab482f1139e07044ec42f180fe01f417889f9133a1c0419b948e85e345d40e08843294e26aa172c57f02ca026c05086f500fe01f44ea89f10cce0b9417889df227a0e8c51092890cfa18f4ab48895134a2394a6842f18afe0b944ea89f500ee01ec03f807d1616461c4088815112a23a431e87a11442250421f85d905e2266c936858d14ba40a44d242f180f601f410c8dd70e650b964ea807700f601fc6f185750ae6139c272858d0022459c58542d1936e27b48cf9186857301ec03e92990572274c8c389be8573202403d807f22710a0614081fc856718f444f886b1cde03ac5a342ad855a070450b42ad80f601fc89c8869109245d2038c095013602844ef815502b2086c666810500e20a04886420f841e090e03d807f00f201f47d78843253207044e3918713b1083e03d807f00fa273c4fc863d113222844f6881502ba461c4db410982120cbc7a5820f04850946a6694e523ad083e03f807900fa1cc439789f5041e35fc1288d8a841f27d45cd872f0e62028495b80ab045a01bc0678ea2821301e403e810913ea4b7c758410983761174084820e85373d743ab8f64841f25c43b086f51ede059c7af8bdf227d042622e8761021215440d08585097a496c673861312821bd403d807900fa25c47b781671eb624343408f648213246c1218329055a0a6c08c820f136a14c48978109137d0a6e194807900fa0acc4e88961053626ea159c58502de499a156c07900fa23fc47988fb0537259c408828b8f4608f2128d4e506fd090e22e8970837706ec4a3820b8a9200fa104d23f040319cc10d84c0837706ec10489470416090c100807f00f644e401f87630dea01fc03c886910da212440a89670a8a26ec6fe8faf13d1091e2a5803e848701ec03f8e6f10d222541218247130e424c5758e7d131d091e01f852700fe01ec43183a90a962612121c07f00f639bc43388592c22))))) (q (q (q (ReplayFast.packedGroup 6 0x5b4381426b8536356c0208d4884bb1bd412e840d0c45097607f800f1ad2397470580db006a27743b485bf07c23654033844b08e61e146c89287012503fe15a80fe841b1b3c3a293d30ca105ee0cf819b01a103fe07f937502f503fe0bd83e10396003c3a387490e7a1bd437b8745080610049fd8d691cba3a9401b825d0e0638143c19249254e03f407f8dcf1bda04ec61c820d14a909760bd8403080253fa0c8cd7d03b105ee1598aad0086003c3a48745092a0af46b48e5d00b20ab406d82a103b24c5c11783df0bde144428b8ea91b9e06140c886091c5205ec2468e9328aa394c12e417b84ce05ec6d28156832306140078e5d01b601643a386cf0d961d2439e87451d5e18341358491247206443819177026e50aa15ec6f523650ace15982b51cc90ae637b83f91a890ad602a800f0e921bdc3a281d9262e07741e6847300d50ace37a81d91aaa0acc6148e6c83d7099c0f58e048567003c723822f0dea1bdc7278785250e328c5b38b4f075e2d0c45680a11b090ab61f983e91d0d0a8674283eb1d490a6e01b80351bfd011637a8b42801f011436586d30536003c98d83750089003e0078601008a0e0400786f5192a39b214dc00f07ae1bd431691b3294903ce37a8c94808b003c1eb86f50c5a46cc1818e6c801f1bd4312800e80731bdc68880f3177d003e37a9241001e0e04736400f8dea4904a679357001e00e436786cb0da61d148be804503de33e499482ec808b1bd43468d391d5d003e974800f26da1bdc97b88bf1a2a0114931400f8dea4904367829b0e8a2e9c00782a11ca61a0475742a18d9e1d1414d8ca10946194214dcca30d1a3abc3408ca30d1a3abc97482998cfa34ca122c7470d9e1b4c3a486f50dee1d140428087018e0324185933b179a195c7208e930d224d347578635146628e45058aeb1392286451686fb05560912145d2511b310a2674e8d690512010a0bbc6f503b21bdc17f8df924a205dc0a992e916924e4457342899ad60f9c743407d8a5a164403e428386fa48f213fc6ff11b902fe39880bf029109f608c81c484bf11242a642558ba20a62128c0950136555c15b835122aa48fc0ac87b684931bcca8f424589a6268a06bc0d704720a5a121ca7f136650b211fc2bd25c108f66ab8669178108d6334865d172d08ce2c28a28845b16141034223a70e010a059ca1501663da47c2415183b2054210cd5a51109083e95c840715c907b61cc848083cb1c4460041d7a4f24e7a0e2d1a50d8e2c9a0e1cb4715ca2c2c08c828883831c4403182fc83772c4c58680f3158106ce13e8dfa801b00345394017801a005a0c9c00d0ed50646006879a82f7003446c415b801a49520abc00d23e1051e214938f27dd04b6a398254824f4c7c5b541098cda247a072d3c1084903665c88545007e0be205fc32912e102d608c95588167285440c8235208d02c61f0920c815f02bc86a90a4815f1a7c350909e815b530c3fd40ab8b1619c4396843b1b7e075c6dd84d9025a0eeca3b914b2786295c0e281e4814b086c2ec81050412133a04bc11101b101fe378873280fb02d45f0887d1d5501ee16a962a801b0034974893c80f31bbca124077842655ca006c9470376042449c80ab01ca025c006893500ee01ec03f8951017e25ea03bc33700f601fc89c91b91865003605982b70e1202940558149001a193cab48077062e01e428e82ee80f301dc052800d016602ac0a4864d0dea1cc40aa812708ba02bc7c3832900f205a40b2919d17da3dfc3a880010e3e1c74890807d194e04f49148ec0814b02cc03b815508ba02bc05583290e621bd403f8079014a00047c88169233a2fb43a88ebd1f121c7c71a80ac814b059403b407d80fa23cc0a980ad14c2446203bc0af001a02cc15b82cb014a02c403d807f1b3a01dc7d98f5f204a0b6416d933d025240747f29019056a3b6203bc0af01660adc384809706521cc437a807702f2162c9d6958e80ef051c37a80b3056e1cc438493a3012e02ac0a4800d044601dc016809d227d051e05780b302b247ba093c58924ce02be0558111028d003605982b7065246040b180ab03b202cc19482b70636055c16d950723020b2c00680af00f201f40b280011ea63d9c5f6919d1eee3adc09b812682af0adc194918100f201f40b28f7881d704645a34097816602ac0a4809701ca03ac9798331122e246c49686f30cde34f20a3c07900fa245c48d823f127903ae05980ab0292025c0728077028e03ac5a3896b134a1bc4a908293225503ae075894d12be1bcc0d9414782ba525c19484d906a65584578920681d701fc03c807d01d619a411e87f110963ebc1e7898681d701e403e828a81cb02ac059814912b6275407289d3012e273c3378911130103964ea80ab12b6260403d807f017f08ec4359138816702ac03d89230166255ca54894c816759c403c807d0fd608f2056c8f3052623fa055c147015a03947af807900fe01f47be80ab01663e6c55c8376816701fc0728079015a02cc05f8fa68167051c07580ab015a03947af807f00f2354c7cd807f00f23d7c0c88f5900fa3df464d80a5016601fc03c85ef0c1205ec7b940bf817e055a0a3c0eb015602b407280bf00f201fc03e8f7d019e3d7c06691d7004e08b4086927d1b161bd4a708f9b028e192ca3a414780fe01e40ad40e5815603ac0a380cf019a) (q (ReplayFast.packedGroup 6 0x8b4050867519ce12f42184127808e0d7c9594047808e2d6207fc28f0662129c2c68b2281eb0ca415b835106363674110815501a103ce33c8681024d03a6256804281cf19943348bc881a70eb402140c58dda22fc45e88c9110a442c4118d710eb502de17987c6812719740e240698bce2d12033c5270389012e0068180809302d443e4047a5d22d4a01cd2e900722c7a022d31f0bb2523201ccca315fd003e08d81e0801b0034025840b009600342028039001e1bd402283d7009501169208eaf1cba1a8c74e4039801a1d143a4803903b2011c0ee81b9016d00e60258039001a003c3a387490dea1d140248417082204a4130848324a235e40224049809213ac01c800d001e1d2437a87451c0e49440948260809300349818745001e1d24024826100721bd41454039801a03a400787470e921d1401c804b1946118409495252a2e120c20c84171d49012e4fb800c8073012c006852700724aa40338b728073149c0069311001e1d243a2803926ee098412c84a3050a3982033c527001a1014954404b8cf21634651861c809304a4006403387c6010a006c04b001a003c37a80690bde034c0248d511c623854a409275246e1e0c01983e128b618b472e4033801e1bdc71380671bea00bc01992d70242367a024c6f501a601a42f7804b001a003c3a487450126076496b822f1afa00740d380c529020124710826728064abc91b87f90f060a5c1af80e707c2516c3168e9c8093003ca4087450e9207646be81a7003a08bc96b85ef0e8e1cf437b86ab01e603d41af80ff00ce00cc09087030bf6012207fc7830f1648dc3bb9403052e099470840f581e61bd43a2800f0e9207646be81a7003a4b5c2f780e70f0648dca018303000503ce37a83e10c5a47ea073c6f700ce00cc0908da2818b01a400680c481a71d14069933d0e8e00340dc81dd00aa120c01781d9045e01a4025800f223a039c1da80c50e8a1d1c24185ef0dee1bac0798e211d06099c3ea83e100ce07ac3c587772a3e0a5a079c6ab0d4603cc74385fb1d1103ce0cb8785250e38e46c885fb1b25039e0078e551aa23604726922d032d034e034800f0126034c0798e5c81a7003c0498df5009638540d48d51001a520437a80690bde18b41f08e270f0648dc0f485fb284d024e034800d012603166b086ab0d4635a42fd8d6c812701a4025800d0126388435586a31c5217ec716409380d21bd404980350bde0034a0687d9246e4a1c3c18e0507c2516c3168e9d030e065c9cb8e868127003470186ab0d46382c2fd8e0c80d3012c006800f0dea18949208d691cba3a74714948104ce1a8c757828907c201a4a378e930126382c17d8e2705961e2ca67877706be0a5c11781768127076499e822f1b221e0499992ba80d31bd492086251d3a003c72e86a31d5e1aa4a4087470e921cf437b87451c8201a40d68093039603145b58b67141e224440380d3059635d401984510e05034e37a8aed001e3974a67835f17661e72062c6f50c4a490472080690d1a18bc4518c3b25ba4c54573409380d2003c3a486f50e8a382c12c8c870f61012e006800f0e921bd43a281e30096189492093131cba3a7403480931c1609649288ad1159e1a8c2fa4093801e1d243a281b7032101a611781d9001e397470582311c81012e034804b001a18043048e9d0d463aba034c00f0096180472e404b801e012c0068e550d3e182472f404b801a1a8435586091d3d003600683d70095003615e800c80974db4006c0c508021254062800d08063a92006c04b01a603141f0800d01fe003c20183f91cba382c13580db00ce1e0c3c29237250e503471480d71c8201a43178f4f01263abc31a8e9281af03c450d4093801e100c72e950929d6112c0498d90809703141f080ff07f209ac06984031c16003c72e80db00ce1e2c3bb8785250e4fec2f78059001a1d1c36786d30e921cf43a2824507a213ac381818701ce012c06b814d1d2638a41c6826705f606a40c982cb01ea533c016835f0aae072414b820d045e47da0c3ce0b001e39743a486f50e8a09846c892512a2e112c04940d7801e397406d814d1c52099c17d82cb299e0d7c14b80d7045e47b46c8414d8da22e1401393bc81a71bd46b4862507ae031637a80d30c5a35a40628ea4801b0034200800d01a71bd437b85c50aa5003600680d30dea30a2069cd691d4a0f5c062c7470e921cf43a28043055a0ae402984eb0e05003606985c5018a03fc9b08d691c16003c72e8ea5226a0ab400684650d1a3904317806881a7031407f80d3098a36541f0849926c20032069c0ff001e1d243a280d304c2039c7a2820d26b6031434680ff0dea061a069c44b0e7a031407f87470e921b3437a8745092a071c0a68c9b01a6061e1f08625001b003c6b48e5d1c1639ec7548eaf01b600d4134818709220032069c0c501fe003c37a84cd0c46034c0738d691cba382c73d8ea91b223abc02c803504d2061c11c81b0838f1d14119851f038e1b3c24a8745046632847a2844b01fe003c1f093611ad239747058d912a8e024a119c0c50dea1a343128e7b1d5e1d5c75440c58e8e1d2437b849704ba02f406280c704662ea212ec49701fe003c12e826b26c23a1c6b48e5d1c16036c07889dd0b7e132c1f0844b00ce1e149438827012636447a28e93071a0ecc20087470e921cf43a28ea509de) (ReplayFast.packedGroup 6 0xdf21d9c2bf2a910dde69e8b1882af34f41bb40398072055a1d8c03916cd02b601c80ac81e700e40794151807205421d6c03916d50ea601c9250865700e4195421d807208721d1c0391a110e7601c947a873300e45ec4395807234e21c8c03914610e3e01c8994871b00e46614381807233ca1bfc03918c90df601c8bba86f700e46064377807232c21b9c03919fd0dae01c8c6e86d300e45b0435380722f521a6c03912f10c5e01c8c7e85d300e45cc42d180722c4a14cc03916850a3601c8b8084d300e456a424180722bb2113c0391601085601c8b4e83fb00e450641c180722db207fc03927c1031618b94e281331a0414c40978e620adc0c8406d8b060b42034c591018900a633985d9042a2e9c345828c804f1cb40c8923f03fa2e1c19381fd043609a200dc027003600a48b04063801200f201cd0410072447c4608e590072447c01c92e91192208c0348b1f00c64ba4a6b8241012e2bea01cc03925d214d4295834d008501a645e910b25d224fc031803928be535c648809925ea004a031c03925d201a45868063169214aca1f957b022203fc03694d681ff4ba403194350071018e974806301fe00245678039008614d40e040ff80d24ba458682e9117e1ffc9788111044d018e03492e9161a0ba445f87ff25e204442c484ed00c503165028012812f0ba445f92e90dda5174062959316c900e601c82e911824ba438886ed15ce0d4c58f803d012e45fc59e409785d2232441188bd221623143be88bf101a1ffc65192e9012e028458686f906be2d94a2f92352c1253d407f95d486bf487c8e09556807300e41a9d2e903462d6a01cd2e900722bea1a6cdbf16910c8e16c832328810c6e1dd831a86974d549b84349865a162c16842e78ade004a133c489154909860c691832af909661d4804282af3224ae78c6480bb0d2439b832d05ce098409483490e6e0cb4173825926720984973822f101606d43fb805d04ce1cbc396835f06e2059403787db1d4658ec94a9245090a055a173c737069230b4196872d0e620d2ca25801d05cd0d2e094838e86934c440da872f0e5a0dc479840999926086c33986550132539a19fc82300fd0cf62c895a1119e1afcb1a428182b2086c14081fd0caa01942ec917c86671bcc467432581420cbc33a806b04c2524496b8d8686370f0ca1941c7864e55cc33f412b8142066c39881c7064e0c6c9d9833d0255071e33a8583038d0c4686390c10ab2408a187ced70ab23c4a04bcbb325e2072c04b41ed8a5a04648d5400d801a07b2183c00d1ea908b6006822c820f00340834195801a06520efc00d03bd0bf60068324840f003410342fb801a2112179c00d188108ae006822a85e3003490742ef801a4e8a176c00d22e10b96006892085a300346a742c1801a465a15ec00d27950ae60069350856b00348f242b3801a2a22156c00d1bf90aae0068d6285430034443429b801a37ca14bc00d06d50a2e006860a851300347124285801a2972135c00d246509a6006856c84cb003490c425d801a47e2122c00d240508f600691ae846700347e3420d801a3dba0f5c00d1d1d07a60068a1c83cb003479d41e3801a44920f0c00d1d3107260069452838f003489441bb801a4b1a0d8c00d0b79065e00687508323003437440ad83762bb45b38b6d15aa174497888030f460aac0e780ad1e79061e00686e3156105fe4b68b4882d7007400f85e281cb1a8c78540ab8afa004a039c00d2ada1f0a031c0ab00c601ca055c02100c6010c29780ab17ca018c021852f01562fcc021852f29d102ae055954d18d653a458c40aba23e232453b89631509018e021806901ca018c974852f0df202ac530958881574ba4297911f117e55ec05a823c80c7010c031853b000d018e03180e500d2447c45f94050dda22143b2865b171a1cb4693406380864ba407280ab002653e40b58063179d05ae88f88c71106473a055d04101ca4ba42c094f9270602ac19f40e583464ba438894f9236618b40f280210aa501a69748ae6808f1c24392401381ca05ac034844b008e00fc29381870086151400984ab098a2d4c1d5861b078a43aa009c16b008e00fc2a2800700d2149c0c38013008631c45728b47055204641d4937c82d7082c023406982d605fc0239093000e06440238665030e010c30d803f0a4e01a20c8c013183a31cc690846f1a1905fe0c38043008e00fc293816b19d2531467b416b82d6011a009cb53008e061c072801302fe011c07286ef007e149c0d18b3916ae2d420bfc58b264e27dc0bf40138cca07649e0801301ca068c02380e505ee061c02184c51fe24172009d3c1008e03949f8860f2126004a0c3c0470a9600fc072cb1b01ca2b8a0bbc665049103965a980e5285231e440d41278c2e010a072c007024e03940108b5302ee2d1c08c86651aae107c170881b075e072c8788cf482ef0394010800702ee2d120c0c2510a1d05de33288b4829b0aa419b877a81cf14dc02140e59792001c02380e70a4e152c2a2804301ca2ef2073c00d008e1c1c0938bc712d2001c07388b5177a16248ad84d72b820444029811d298e23f45c48b9502920adc7f341279596001c5a98127001a010c19780470ec2161463485490042183c5a2853108aa1d4432d85e6824f049c5a980470e12184c0a68fcf0c1e00845a28b391a4a2d520a6c00d0ec2))) (q (ReplayFast.packedGroup 6 0xf4002c0050346003c0aa81590022031400681c1004e0d3c1289319243d009e3398c1924fe327c032400d801e00140d18011018a05740aa8145076218bc006948506b649fc9db8287134210dc01085d10cbe08bc18282990cfa108c151936f215a426c842859b0b322c640fe829517a50036317800f00220c5400281a3018a05740aa873118320d3c38780270b0a068c33a80a113420034a608ec700e9009e0088331001e057435b800503460ec432f801106621bbc0ab401180420044689928503fe0f0c1d84011801e057400281a307620adc120801109a62c640bb836a8023001400782b702ba05140d183b10022219c4718dcd038219cc1408c93083a19e47378b1929a20daa008c241001e0c6415b82a702ba05141d886ef233600440e085d1058652d40e58fad112e0dfa008d19b000a0904153800f034654443398c1900e2143a007c0050e620ec4194800f063e4f1c18e81ff0436090415382bf038203fc2e888b31136466c0088021033a04d42c2812102f209340cb85c70b822f12008c5850136536a007c005001e009c1d881a325a207042e880ff00220ecc12081ff290622ca013c199034630642c283290136192401381a1244612841a84011800a068c00792d101fe0cc460c801104820f6c05c400f8042003a013c2b7062649fc12b400f801e00140d18c190b0a1cc41d88329004e19d405081b102f253748a6934f02220e9496d898d083a57941d9915503fe0704739889b10b2305c10a4027866200140d183b10dde0e740138377000a0e740d183b10dde0ebc0ab4027800a068c1df839d0662003c1d88027056e0c848aa81ff03821744459889b1142227c44588591046212c51a8039182e0e0458c842308b21aac1b24039848204641b18b18804f00140d181a10072009c0078c190652488ca4283010db61b9415f8313011a4c1c09a8437062250ec1e24039833a0012013c005033a138400786e722aa00140d18c19004e00e419480ff0642085c1098331010e026c04a801109ba4b0c289824100d602e61d6839504fd01ae03583d50439021e2c281a302f2068450d950102060f4c10e806b86060c4201cc3a10869009e373832104261614194867501420e5c0a592db2299003e0028585001e101c009400f800a068c60c80270342003a013c58506520c7c18e82130dce3a5420b8012801f00140d1800f25a2105cacc8026801f0334002c329000a003c33a82ad0ece0e1c72180d0801f0014206815d071a003c002840d02ba0ca43b381e100720c7c18e824d0dce0afc0bc84290026585400f8021024100e61d8800f07460014206815d0e620cc40138313064e063401c8317275a100201cc1c1083a27ac1d6870d05de4eb42214027881a057419491810dce5424214400f800a10340ae83290436057c103831f010e10641008766800b0014194800f0cea0ab414b8767070e390c035400f800a0ec400781c10cfa009c9bc8372804f070433e83b10ba21bbc19485912b9e00841c084d3004e07fc1d3890101c20dfa013c591063e460419882a7056e1d743808038801f0ec433280050dde0ca4339821b22aa26a418f80f30dca0adc198820904820454124400586d20514002800f0382009c2c880b92c3e089a05cc8e111ce21944419139083a02e42539152804f07042c880392b9e587c470886500424b241c0400f8482051414b839d001e324c33c8410801f0a5c1ce814507621bbc198833c800b0ec400780050dde568a002c00f028a44e41f0841d038219cc0028280801f008415b8159028a020c1d88329004e0ab414b876703820d1409583c1001d009e15b859107024b24434886b112a239c195870d082a07042ec8026882b19f43e492650ebd10463ac833287c3108c89c911300422d1a1c6c0ef033e0c6e203838d002501ae2c580a103360ab433a832902f203bc0cf838706f24764591806b063a12dca5682bf06362632068c19b02ba03bc0cf91d901a2109c18b406580ca4dca14bc21b0ce61cc4050858b055a26843b3829707c109fe379827e871b104420a8ba8862f0574206843084930e341248316819b0a6c39880a1065e162c33a815d02f217040d88013020639da061c0cd018603243f4444d952e2a6a224cf2f1e423b72223cf93213e08e482e44418c1e49047e7870915fa184457d443f8e1e025a1fac40705cd010e1fa804287ef0fdc02143e787ce010a1f8c3f100850fa61f4804287db0fb402143e587ca010a1f5c3eb008510f62988042887712c402143ef87de010a1f9c3f3008510e62aa85aa886f155475144358aaa111a219c55523ad004e2b88012886315cc00944298aea004a213c4330025109621d8012883310f400944178b42004a20ac5a7002510462d48012881f167c009415d82ba004a206c57f0025101e26f801285f71cbc00941bb83760bea202c65d2c11100e123965486470b5419141819d7206020c3c6df030d09460408250820b449c08243b386520eca200d3370b550ffe3329320864f0c9c68d43f98e0e267a1f1c6ef0d090f86a5993b287b3066c94643d18cf23774aa5429d8bae1bfc14e842309a6226c9b794bf13d50f3e33283b080d3163403443c99f62499491a43c388fa07021e0c61b008505ae0b5819087570eac02143bd99d6000a1dac3a91a990df65728b0b257223aa1bdc37b039e) (q (ReplayFast.packedGroup 6 0x2d5c076909300ba519412380f281db002459b409580d603fc076800503460354379803f0a4e025495040ff800a0354379803f0a4e424c02e8a6301d74a84123843a80d7068c58581a300d6001a04ac247153101ae00280d500122d1c379803f0a4e1d8c08c809501d64bc4030806b2336196c3bc40a1800a035401f85270ec6046404a91a9038a018405040f3800a002406a86f3007e149c8a18b4708764a82076c005221e424c55a40eb800a035401f8527001202e48bd8b4681c30014123819f03464d6a06cc20b00090176002876300ba08ca06acae7000a091c0048ae101a6035401f852707fd03560028247018903461f584f915c1033600496328193164420340c587822b9a061c43b27b902f62c68591081a482417340b981d62b92059c0d5231102b6002806f0505029e123800480df0014123800527e21b54101806f01da01744fb81d9008a265c24a841d171e4be44d6406f984e265c20e837100dd01163e2883b07ca21ca013c045014e02b405983eb004e3b6a059d0e10ab240ba056c3f107ca0c3a053c0a707e20f9478c40a79e4a0fac8744045889240c41f38044813f001404f8763007e0b3c2938b0b22f64d0417d80a18cb601aa04fccbf013e2c2c9a0833504ee29b4a57409f997e1bc404f94af2ce62f3a04fc329056e32fc378809f11721ccc46791a505c22254411910b0d8a1b040e583c926be34aa04fccbf0cba09dc69580a103020d7c0e5953681330d8c5af833116f20cdc585955715f1025608c80b52659023643e86bf28d5021e037849d171d001600480050481020e45c877910f221640534005800a0f3c10a808305a1021627b82c50d8a18e2041d143077d01ce212847e80e3066421c406b865a10340cb40659afa06dc1524063885258540094021880e103c46982e68023101c2079514801f0574009400d83fe2f8a004c00d002246cc010800d00220024316800e808b40dc87c855921e500e67648fd907e63f72011cffb219e04ec9478f028023008c006800907ae0042006cd03001a57044e1854500121c1c006803f09ae161c3ef8c4f00720be406c9179036a22ec39f82650c4e4d0c17695e500420d540038aa32176416407392b8807b063c21c403980121d8406c40279e3a1564792400d8a8a00fc00484030e82027c4b740098b1200e449f8039001a009cacd811d00a6151401f81110012135c01e860f00e631a474b8f490f6e018c14f86d90d1a026482b806515cd00f601c8ae700720034013959b023a014c2a2803f0222002426b803d00c6011414f86d900ca076482a4045801a009cacd84d70012014c08e803d00c600e42a2803f022201140ec84130fea019636c94bd19162c32022c4d700120034013959b00a6047401e806300ca00e43798545007e04440228e970c4e36fc5db86d905c23394a5e403d801a009cacd811d00a600f436e8e970f6e05bc387925d001225c43138dbf0ced00f600480270a8a0764acd95330e1e00e40068053007e044426b809700ca2d9402287f5297a00f447e8ac0807b00f458640458e1e01c201ec205234e0cd4a5e86d9084100e600680272b36014c1d28545007e0444387800909ae00e42e686c50ba2025c0ec807300d6097ca0b804500ca2bac162880310f200f2022c70f012e0e9405e80c701922eb41ac804507fa138c2bb940f1dbe25d2035c4d7004e566c2a2800d00a600e42e680730e1e025c2e8806b15d6247403240738e1e183c18587230e6a01c60c88393155101ae01c86c5001a0444162880310f21c3c26b80390b9a025c2e880272b360e942a2803f001a0024af58065007b56947df85ec807300e426b8009001a009c2a2803f2b360e9402981d9007a047403180650cca1bbc10c8d4d103652f41b38b7929a5019608e80530012336428f83b92b29018eab487b7029100f614f811106162474332803c8073009cacd85450e1e49741e38009004e15143b081d9001a0474acd870f24ba104c307941700a600fc08884d71b7e0ae482d829f0072020c04280c71b8e01144f2803c808b253c4c189bd12fd00f6285891880730eec6df8aa903920bf44d6402780c600240d180391bc2009c01c8de109ae00140068009023e04443879179007a06d403983a9236618b4830403d870a0d240564039801a0014004839900120e9401c811f023a0ec41c98cd9038217441d283b5076100e61d8830b138a0e44437838e801b499c7b5800907320ec438784d709da14241e091e1074a0034146834d06a610ec01c82e910de00f4417887d07ee4a0c030837b29de053c55481910b9a4f2201ec889207e4b9451a837b075a07040a78a74801b090426b8cdb07610016002800c804f10bc8d9802680234904312800f85fe0542002c03d000a129417f8005001e49043128150801f00f400284a50292003c3a5801107b20112007c005007a05242528065001e00440aa928d00890196002803d02921764194873f03360194a59838923aa067c0a393ec80cb001401e84a506520d1c1ba80652bc60f740bd4065800a00f40a485d900720ca40b1816d047e07d48d093350c8602ca01ec005034600f201cc00504d1009e31684c507520764833400f801e00143988329032e05241bc831d0dca030a007c0050292003c0bd80118e62306416089a90291003e1948f8723020c7c37294a2801b) (ReplayFast.packedGroup 6 0x18840968b1f16c61a047ef868d199a2c3445292f0825b001401c80550012003c03386210c1e36a4012866501060284a268b3e80cf0094002803900aa1884108860f001236a414f8fc50db207647dc94bd0cca510c149808315a22af44a28ac72b3a4fe4673405580aa019c095c00518d22d6a033c00500aa002401c854b1692013c7ec4055801200e47ee86110cca02dc007812b00ce0152095c0eb024f0f5c5ae40559fb20024007804f8a5a001a01cc00500723f740048211001e00ee21e800680730014012860f00723f146348d3a807304b4012803b1f72013c7e8805507260c2c3078dad002a35ac30194990072143414282f8809f0faca4c8ec8807700ec7e883eb13ee3b2201dc12d1ad604ac304804f1f7a00040d4803b024d04b63508fde82570e4c00483ca824f049ca06403b807608e43ec87d107820752090c0250db1003e0028121001e2d1c3b08585025619743348bc1040e345a095c66502432d24002800f168e02dc00a81050e12047e00287610b0a0edc3799325004a1ad42029443040e2d32082c02505f1003e012800f016e2c643798af7029a0cdca8f81cb188619943338bc1289a33b2007c025163202dc0828331001e0d8a08ec0250cba510c01f8b4c820b031405b40ff8e5a08ca062c02516321bcc00783631fd22d2415b8329063a199471e815c801f009458c88211106454c2da8407081a16340078013028a52a458340b795c2001451e80b7011a031429680ff1f9a437c2a589f71e1e04dc28b8ffe81ff009456d80c501b228f429680b7066a16dc43e886515b20adc6ce8145267e057205bc0b7004a350400a40b7804a03142d680b701fe05745e840ff804a03142d6808d147a4eb403840b7804a023406285ad147a0344038840d080e004c535832917a101c62d6859100e202da068c025275902de0128fdb201604dca438f24811b28f457080c5016e0cc46558111235610340b18407002616342d8808d18e902de0628a3d1956044406280b723562b8205bc0d9147a03fc0b182cb022203142db887f0f7e04fc068817d01f602dc19c40d1800a005406285b710fe1efc0a1887d10ae1c8481b854b01a103fe51e80d902c60b2c08880c521be40d42db887f0f7e04fc07d83390f8e49649ce40f3804a320456d40efa1be42bc8438fd91e461d4c80440ed804a38ca062c025000a00545728a3d01ce03b4570843d018a2b9c06982c715d63d2c14f8abd052642bc39090b081db001406c82cb0aa21d841a1844122422b9c0508ae881d731a400240e7804a2b6a070c0050ec2160c50485ca81b3009417c801481ab00946bd812c802b0054003405188ee0832011c3df0012537200ac01501aa01441cf802302e2058c06c85110a1a43442c8801281b300140048805168e014406a839f002a008c6a390c301a62d6a06ac005002a00244028517219e022621e80e7168d0056012800500a23c0c00a82cb0112062c00488050a96441c09893ad17e234ec86786211cc2427c09e8f931f9258cc95381f7077a4172044c00500a23c0c7fd813b0a96433a028ce6900a20254012800513ee4c0c0948bf1233a46fcac3818d008e188460f4051a606076c4fb8fc91ff604e420490ce802b017c04a8051002a3e4a028c02502ea05b40b991a3073d005600a8ffb25fe3f2409e8517219d00560128d3b17e2017c7348123073e058caf59027001258cc0fa8003002a014400280092c661c1c3038264802b05f407d8137213e022482e8447017631843c9878f24b21f4c0d7812f03a60ac400a40ad916a001a053c549000902965a380d3168e2b9405c843d26f901be21d8bf880bb07fc3e48b4c807f00941988b191fd2555c57b4025800a091c002805d001203645a38b490cca035401f85270049017602e80d50232001a02ec00500ba0bdc05286690cca01bc5c580050cb600fc02e872101aa149c1c18bb7015602b2037c00500ba00fc390806f0cb653b429380d50cba199c33280a7070602ac88e40a7800a017417b80d5007e149c05380ab22f64e2442f8807058a0b2415381cb190630fc1b78d12814f001402e82f718bd0296002803f0a4e071406a40a18cca37aa012c43b00490256402800480d702ac155405d800a00240d180d5007e149c3b1805d055a029c9f2860f00d6025421d91cf10fe20c405280a103da1132050c0050336067c00481a300ba1d8c15680a727ca183c01f806b012a164429380c3239e21fc41888810efa0354441823b08761014052887b22160b3c19680a117fe0eac1478389066246b463540a5800a10ec01f8527008502865d88cef020a33c204ac00500ba068c004803f014e01ac3b193e50c1e0b3c156832d01aa149c5a380a12872025442f885d10ae2a640748807047602e462e94d9176a1c040e583092a8233f2050c005034600245a38763014e017415680d304b233ea04ac005034600245a3805d007e01ac3b193e50c1e067c19680d50a4e50e442d885d0efa08ec20280951216297c55780a507f1025600280a70ec6068c02e82ad01c2002401f80b921862e747e4400f8b1a1644206800e80d7067c0d1806b111e10340ae80ef063501ae196840d02ba0c6c1a38221063d0176002800901aa1bcc01f852700d6025405080ed16ae325c849805d046a03aa076c0050012068c035809501420354379803f0a4e)))) (q (q (ReplayFast.packedGroup 6 0xfbc055857701c9071e2bb90d8838701a49ed88e711062ee400341b7812a06e209cc0550271054611184c500290436086803307de3bfa086d0c507ce3c12085c10d02160642095c03307de3302055c01507de3bca039c0ab00e50286a57837c80e300740038071017102363ea82231f4242a483f93b920c5013e5a3843b001d00c602781c2803b0024000c01d000221340508517003a00040958031000e023400781510faa06dc06982ad02d723f458641518002005408282cb0142149c80193e310be201c0b192f1153a40ba050c01d000221340508006824f001c3ea8127001d04ae053812a828f2cf40e78ac682570074000800700122134050c00f0142049e21e90e68143003c3ea843d01a639dc0268121215d013e21e8b4680630054096802b0002007494780070012003ca6e843d1e4643d41f590c921cd007600a801d0012071c0188103005604b47918f27001e001c29681270c2204aa018c1c710e60004027813702aa00e430785850b9605bc2c681470cb64b140188009000202340e3801d009e0554007912101d6183c0a886650106028459f88fd05722c3a0a8c0eb0c1e44845b186811e5205ac3468ef702420cbc036911d1bd5013e004800f003a071c890813500720544791860f009e2d6c0508b5c838f4c0c00041538382054c8274025804a071a023c025069500160238004817f02fc00241e1804a474a0eec02526b1076e0128bf083ab0094a2141d3804a588a0e8c02504b50726186800483830094ac241bd804a2f420dcc0251a7506de01295708363009476341af917600120d3c0250d2906960128aa283470fe4002419f804a561a0cdcc1f00090666012895883170094a8c4183804a32b20bec025289905ee0128c0e82ef490c0024175804a39c20b6c025297905ae012917c82c300946f2415f9f9e00120acc0251831055e4b8800482ab184c0024151a4ae00120a7c0252be1053601295ea829700948034147a9aa00120a1cce7000904ee9978004827327bc00241378aa2001209ac54b000904c63918004825b1c7400241038ec20012080c71b000903f6384800481f71c1c00240db8e0a0012066c025198d031e0128b1e8177009458c40b3804a2c5a058c02506b102a601281a4811f00945414067804a2fd202fc02517e501563108004809b009414f4035804a2c72018c025164100be3908004805b0094561402b8e3e001200ec02d003a036400280250e123f3c69d401d81b200ac00e8001002a0b2c01882db1fee05b40b1802f20421e0c0be80fb249204ba018d06d214e09cc165816d1cae3e2c01780310f061e1491b928728ae079c047904f034e311a017ce571f1600c48c4401d800a00ac0308001002a001c00e80d905aa0b7416c8035214e1c7c0b8816d02c605bc0cb8e571f1640846ce804d211e2334017404d99660c8a00ec025002a0be4016806100be000400a82d5009a0074081828a803b001402f802d00390136002827b04d607dc08196330a9e106a017d239209d00b6002802b000200543908621005e036401682dd009a00d4003404d84f603340fb4035a15e04ec7fb402d800a009400a80d90c421c6c390806120da421c9ac829f006a0994003813b00120cbc7f794dd2c6605b48a280fd05ae00b41ab816a806b14746e8942c805f0014310860f005600bc01a93ff114e1ad43598665026900d65748ae70cca5994507402f804a005401a81a9005e1f3c3e892370f0a46240548d64805f00940d480350c1e00ac01781d5045e0a7c137402f8c1e00ac33286ef23e500ae015804d005e0b2c06c404d800a0024015800101b2152c003804d2c66114401280150596036c832813b02de05b40b18bf11fd63db49a282d7006202cc0b0831d0f0a410c9438def0449013600287610aa2161422885cb20ca04ec2908fea80731e7c002402f81b600d40589418805700240009633000a000401783a500560a3c030801500721c6c310804d222e0bc405b800f000e4b9ca6b841e809b036c0264039800200bc01580db0072013681e8035009900e60028025007207dc0fc87091f9e2fc201cc0250002018400a82f9020600de16a828a805f001402f801d000a00ac01780db0002188401c907f207a00dc026d1890f0a4a1c05d816d1ee900e600280150e42036c02c8101170a4c4c0fb81f9018e0304067826305ba02dc00780392012437c832909d21ee060c0d58231257900e6003813b1fd63fcc8078035046e002c340914301ea2c3a017d633000100ae2288000803b152c20d40018072019c117812d02623f1400e81391d92036c0ee802f009a00049529188803b04b400e93111d91007609681b91f8206dc7de802b003a050c7ea81311f8a019c117803900aa183c0048da9026e3f441e6844b08da000478f88ad266602ca0a1c00502623f140968067045e00e402a86210c1e00246d4841d02723b2498b8143003a06f40db81b91f7a3f0409b8fd1079a374c346800b1fbd04de06d8037026e46220a1c039025a04e476481311f8a036c20e8067045e077493d802f009a3f440009513115a1e4c3c39188827300e42058054826f06b43c187e1246e09b40e8940282630094002812d00ce093c1298dad12e234ea096c005004a04c47e2803900aa18848be812d1fbe04d63408b6282630a3c0028025001202dc033803900aa) (q (ReplayFast.packedGroup 6 0x1d0c3a087350e7e10fc0c88195006e0b5c35c95b52a2a063c2008163011a001a027c10300ca2b9200dc00907ae006a023c1450abe057200dc0db0262040caa2801b01b604c4081804d13ee011c06c843b03a5011e023804f21620fcc77b404f87de0fb477d40479df242bc1f890b28037000c06d813102060f5caa280ad0e6a1cfc023804f05b20b5430280370c121344203912100a605246ce8e4b028a058c20e856310d6235400d8a6080a744844d980a10ca61644ad2843b1001013e06d813102060f5caa2804701a2076c39f804f0d26180c02986e7056e2f1415a80a12242163401e8425176e088c400405381b604c408181db07ae5514023804f0cf21cd417a82890662101c89094d71a7a045401a404f81b604c439f8d2f2122455c17a80bf02f5011e001804d01b604c4081873505ae147414480070112329a010c003000e036c0c8828505ae014c07e80110262040c1eb95450012006e07e8131020644840448d0f003619a439988232852039c13e80ba8037040c0448acd009e00b455e86a511690046023800300ae004401081d9009a04b407e86e700e6275c17a81f100ee090c00d407780060ca4159807a80e7000c37380770022162c02b812d004200240ec804d031a01cc0ac82ad069e172c2508e9480ef000c02b812d0042004400481d9009a0154aa2819d097201dc06b8bc300e60ae456740778006004402a954509720674078805700420764026812d01fa275c17a81f31cea3a549568f8d17860662023c04702c25452039c14b17862b240168abd238a2b02023c0210022002402b8003009a076402394d703ca015407e85f705da025c16982bb13ae062c0ba843d178608ac0458671074a554c03940578006011c096802100220764040816501c601442c59011041a043c23a8601003e0f6c142401fa85a14642e580ec8023508400180470042013402a812d01fa02542c281a10bf6015c040820d014619dc00f85d9002207245ed87711abe03d432c851904ba02940c589d680af01541e2802103b2015c00180550bf6011c01080950b0a013409683db0bee07243b88d5f0a320a1405289328043000c09680770041029621e8087878a1f5485540778466011e43a92d90fdd00860018021014a3dac02a83c5033a0684096822d065e011c11780fd002214941ed85f7086a18042fd8229087e01dc0a5808702ae0a14125824d00ad01de02a83c500ee387409380e9168101de02a85ef059601dc21e8ec3001e00cc09581d71dcd01de7678ccb03ae3ba2010c0a50b0a0cbc0238021039201dc74a40218dc603f436f832f014a16140558179021601540ce8433004102ae00180a5065e1b7c0ab812d008e077c04d824d1aee061a052c055037255141928009012b0154aa280d101fa18042fb808d056e10fc17a8407044601c2046c0892a8a06e40de822301dd01969a08b0a80c3146ca16405b81ce02ec0b688de807b034401e4041820a000a018c2931579008e33492632ce1006e5e18174800702540014015889a034c12c950a800b0adc159832902ba562a001c0030a2e0192001c003011a001400a80a505d6180403281d1037202bc8514015800a00540528d0b00c900563048002800b029400281b50006019400a801b0a2e54e40de401b85c60a2a00ac50d00c9001600189f7014a015405680048007019409a80032932019409a81d10062029403281350006006c0118eff05963b1428b8ecd01ee14447838185025e1ecc94393a924123c0400a8ea1174a278c0b28eba804700246d0401b814a000c004801b254d000e01880650a22143428b8135014a0abc21f8061004602f4899800280471cd40d14003814a0b2c01183df003e0e2c8bc8eff1d9a3c1c762804100b6061407b812f0f66064c0d481ab00064c4c776406183663b8c05e92c08063019409a81d100c2019409a801507ce03040528511218e145c286800901fa001c15080ab056e00c2060c065026a034489940bd814a033c0f0819a811f10ec04740a990fa5272052c065026a02540548ae515f20aa40038b5b00120292058cc5503b102b60949303033d02a60328135015102ae06480bc815310ec061408d826a019609d873f0e86023405580a9236a02b403281b11e9a148a056c08d035e02b43008626815b04ec39a80a9011a03ec09c81eb080e025405581f91d1606fc00491210e7e46d40d787dd0dc6194cad287792336083c2c881fb019e10e40d290bc8153023409d8735012a06bc07d8601015214740ed82f2815302340d7860102761cfc39a874301560abc0f780ad0336030404a80ab015102b614391e30162035405f40ab811a04ec39a81af019602ac0568601031a066a056c0cb011a06bc30081fa8157023409d8735035e03ec0998601047902360468139012a0024055911d0cca517c5ad8b4903862d8a055c08d0272025400480ab16ba2d2c0568ae88157002489081af0c1e02ac004809516b62d240568ae68157173c44288930be50236055808d021a030e00a80952a8902360db813b0e7e4e64055808d29324a5a046c1d90012025409d873f035e1d048de9399088a189c2f7808c8157309c0d7860f012a00240db8da1224202ac09d873f02a200542399297139a000c07290a120be24547ca81d315a64ee403480c281cb002404a8089000d02ae0d784a7038e) (ReplayFast.packedGroup 6 0x355c44586c30d7e208c43e88e10bd216540b6852d164e13543bc87bf06ce254c07c8d3d027e0a442cb833702b500be004802f05262ddc5ba8b7d0de2163a017c009066e16741b0833f18290006075800900362b9421d9545000100a607d815e803703ac00d4021881a05740109155005100ae20682b700531cc4203815d08520bbc0314021801201f40ae8053029d006e004801b0176008429681c5016a289c43e88e10126199434d80cd00d2060a010c01b0069007e0048b37169203a408f401d8a5a00748d480b50b1a101c3de86a72a29006e00480eb01f6006c5a380210a4e04c40208029003e199404f401f845e1d0c3798333110a4694027910b10ee206c36282a70d820f2400f4029a8fa52bc1704021801203ac00d8b47016a206c0e286690126007e04c8acc8037002400d86f3008200845ab802706ce0d8c00f828f03aa2cdc08e953f0649009e40e88210f7e220c09f91cf0b6e16cc09184070876163409a95148043002400d80fb0a4e14b4098873f0e86008440d8d5716910086004852d00821bcc1b3836303aa0cc47f4811d1692555c06288b9169a1aac3518d1c803f22d405a80a8803b14b402485b280370b2c0204019818e18cc58640178a5a02e2001c12d000500560808002802300bc00140058012000c0028017002a01544fb802f0bde0f142fd86010bee004400c801b003e0074010804d228a07740d8918304f208bc0149509004e3c347778cc103ae0b2c16681071da1009e1f790ed212e438431a88a280433bd41f790a8803f41fc1f78ee6803b006400a805513ee005c00283c50bf6007478a86a31e35007600d801500aa005c1f7801d027a001a00dc003002a00bc02a8017000a17ec0438003002a01544fb8005078a17ec00c802f21de005c300908104ea439c78b80dd00b2122c2f7828f009a45140ee81b123064264117802921ba06b4a8490e30c6a075c1a08c488033005402a80050fa9004643a8873006620ea002c003002e005402a89f7005e002400286df0dc221d4439803305fa20ec0489384800b000c0828003002a015400d8009109a04b4119805128c604942c5801707ba00149a7865b00ee004415682b7037605da008c00303120054890804d002e01544fb802f08660fd4290840f002207040a995af011d0016001858b00360e4c004801500aa351400c85f70bf6180409694b70466005c4fb802f08d6065c0f18167000a4c7c53f822503b605dc0308020800b000c1ee812d0466001200dc003002a04b4119804d0b16002400b805513ee00bc06d85f707ba0f6c02080b10036120c23d80070ce201d4203843f05da0af402b82d71785001600395a500ea4bac002840f00e1006e0018041002a00bc00b83db0bee1804636858b025a038c04e82850a3a007a00bc009002a005c0788228802f125400d8017002a03c432d85fb2b4a392c138805513ca1254a648003002a0764096806d00aa27dc0b78e952022041410f836d05c9005e001801525aa015425389f7005e183c00b802b03b2009c82883e91dc100ae0018017002a4b54253860f03b2009c001801500aa27dc40580f1092a0d744ee812d20a6412c1388471209a065c1fa855902ce4052013c55b02d9005e0ea801500aa04840788601089617bc0e0800301a6129c017860f087a010c4178837106a0b1c44488570f8222bcaa994710bda050435686c30ba6175434184f5022e044c0c980170fb21a1c9df842d210209c4841401b8006005402a89f7025a08cc0be82fb0d2e4c5c9f540158006006c01580150072074200ac003003601cc01b802b004e00e4206858b0b12149c00a403780060104039801b008a0ca40de816f029a076c01392ed02e6059c39d874d03b2034406d851107b600dc28b82f5285a34bc55482450026370c38a844f0e9e01ec02b40378006006c022873b006e0102022c003003601cc0ed80d1005601140cb922128260e6c5c740458e6e196c0208045004e01cc003800900e310ac1be88851036016c1b18fe916f222d456c405780ae00b2022c027003601cc0a482b70bb20c1a01ec0bb03aa56ba01bc50d006d009e001801b005601cc022829b065e03440ed80db020a0adc013811102e2058c00e8207278e4604a33869305b207fc30685cd0856548c33e9352804f000c00d8073008a041415b832f029a00ac14d80d103b601c43a58589081a05a401e93c722aa460413084370f724c5c6ea802680e3000c00d8073008a0414015829b0e62034406d80090a1a00dc0018105056e053c0ae81350a2e088c03882f4808b0024001801b00e6034401581bd008a39dc9778232804f00e40134045803601141fd83c4808b000c00d8073037204140de832f029a03440ed802b01b604d44fb80450a1a145c28883db006e0bd45548d2f01361a4c6a182072b6a10340b4802680f71a240034057800e015c55e40778e9a0b7c0bc4015a2422edc00a859112a500565a39553002a35ca022c003008a48849774073814e006a02bcac1238a2b2200dc00300360412029c45102f9006e1eb801b01b604c408181b92a8a0c9400480070112014c301808680a7002406d81310206551400d81b9064a001c04483c5015a03440ed87410e6a014c28c929b07ea07a4013818902ca10cc90f8693194d014e00180db0262040caa28009003606e419280ad01a2))) (q (ReplayFast.packedGroup 5 0x46401686811a4a0484455400f8012002c5db8007224200340048bb70002183c0ea8b3701d247ca005c00900020054005802700222cdc33380e9001e007c2624011800e046421e911d0389003608c843d0389002e0048041000e448400b80010006183c02a80230022002c00e8019004a003437f811b16d10096004811b169900360008003002e19d402a800b0046001c0e58119116a00bc0258025001a2d7a017c023000e22d408c80650053050c2c68c8c803300245b18b49116a1bfc5ad804b0031007600491210c1e00740038029045e00b437f802f01662cf44958b41039a4d049b588ab11ba32345f180df0676099a017c083243601fc3bc91a526d62d9444a880710b21b1c042402d96c6020c59f401d80120072014c0090232007659b8b4904aa2d32008c009008200040118055000e0b2c890801102322d2c01f855c8023002400b81cb008206040008023000e000c008822d26822c1c00e8b0a804f005c0e5817c80470024003801703961994a2f80c71692060408c816a8043039c002881f0d022ba200bc009002e0004307802115922b840848b488043005c003802101ce00b408c866905c1008600b800700462af408c94d705c1005e00480010c1e005c5708ae707c645b4574805501a5005e00380010006183c00b945f01fe447200bc009123e237c5a440138d020f445744001800e0004009811900821bcc00b8009059602ec5a486650fda23e469e8877160e0cc401f82b700ba4a1200bc0090002004c08c86f3007a19a43328bc0802701040048ae10026005c00dc63101cd005e0758ae50a5a004c19882b7008e3672009c00901d62b9400b801b0042379c63a80b7081a101c2c6801305ce076c7bf402181d62b94253843b026a00e405683d708362b9c1d2872b15d1005e004800101d6005c570401b8dfe0014574400181d600240138041000a000400d80212aae0604198912103962b9c82286651a7a019a010c00900362b940138041056e03ec00280012a962b84574852d0dfe17fc0104027803603ec013815f005e04d4014402f801232ac5724029803603ec013815f15ca00a4000802f0062002457040318de22b6435288f8805f00247f08005037203440d38053285e329a014c01b01cd009e00d80e701f600a400d802715b100a600485270112040c0984027866a006c075806f15c90006004801b2242009c3328001017659cc5bb402780be2dec33482930012017c89095ae8003002400d80010cca00a4308802f15ca14b4020805b0062009c1b3402f82be04dc0aa80fd00ce2f9c01784bd01c100a600080290012006c890866515ca14b43bc8b2700f2) (q (ReplayFast.packedGroup 3 0x2b9c001805501a60ffc004800715c22b9c000800b157a001400180550075000e004866500062b84890801515d21a04006833101e6006caab804b15d62b7c14e802a801b002434086ff0cca448446e4005800e2b9457380090002000c003800b157a039c890860f0cca003447c800515b22ba400986ff236e17fc0358ade801b0024662400b800e00043078020800f002400080170016003c008800729ae00640068b48803300244b680d3083d004600480072242183c02a94d70022073c4b68ad1116a1bfc3408029257100460b68acf2b222d8a007c0090016001c89080170002003c02a817f002e051c5db80010c1e) (ReplayFast.packedGroup 0 0x24000800700162af4570860f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39558 : (runProg 6 (evenMask 217) (s39558,get4 s39558 0) p39558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h76 h78 h80 h84 h90 h99 h107 h114 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39558 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,Z7261,(R u1 Z4 1)⟩,⟨Z1025,Z4563,Z1025,Z1025⟩,⟨(R u99 Z1849 99),(R (R Z5357 u90 90) u114 114),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u99 Z2649 99),Z6380,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3761,Z7608,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R Z4830 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,(R Z5494 u114 114),Z1975,Z1975⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6608,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4008 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5100 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2180,(R Z5738 u114 114),Z2180,Z2180⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6842 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4263 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1649 80),(R Z5206 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 Z2386 126),Z6058,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3341,Z6979,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,Z7348,(R u65 Z28 65)⟩,⟨Z1064,Z4659,Z1064,Z1064⟩,⟨Z1876,(R Z5395 u90 90),Z1876,Z1876⟩,⟨Z2700,Z6430,Z2700,Z2700⟩⟩,⟨⟨(R u78 Z293 78),Z3809,(R Z7693 u28 28),(R u78 Z293 78)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4863 u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5590,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u56 Z2885 56),Z6688,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4136 u20 20) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1498,(R (R Z5122 u20 20) u84 84),Z1498,Z1498⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z5824 u114 114),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3117,Z6872,Z3117,Z3117⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z4332,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u65 Z1703 65),(R Z5241 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2429,Z6128,Z2429,Z2429⟩,⟨Z3386,Z7011,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,Z7503,(R u1 Z45 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z4754 u20 20) u76 76) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1919,Z5427,Z1919,Z1919⟩,⟨Z2746,Z6486,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z321 71),Z3860,(R Z7742 u28 28),(R u71 Z321 71)⟩,⟨(R Z1282 u90 90),(R (R Z5059 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2071,Z5634,Z2071,Z2071⟩,⟨(R u57 Z2941 57),Z6730,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4171 u20 20) u84 84),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u63 Z1572 63),(R (R Z5144 u20 20) u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u107 Z2269 107),Z5956,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3202 126),Z6892,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4392,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1753,(R Z5271 u114 114),Z1753,Z1753⟩,⟨(R u80 Z2490 80),Z6192,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3439,Z7113,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z159,Z3729,(R Z7529 u28 28),Z159⟩,⟨Z1128,(R (R Z4778 u76 76) u114 114),Z1128,Z1128⟩,⟨(R Z1950 u46 46),Z5459,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2780 62),Z6532,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z361 71),Z3882,Z7803,(R u71 Z361 71)⟩,⟨Z1377,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1377,Z1377⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5691,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2960 121),Z6795,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z651,Z4215,Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5176 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6010,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3302 126),Z6927,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4483,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1818,(R Z5319 u90 90),Z1818,Z1818⟩,⟨(R u121 Z2551 121),Z6264,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3517,Z7168,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,Z7283,(R u1 Z9 1)⟩,⟨Z1041,Z4575,Z1041,Z1041⟩,⟨(R u99 Z1853 99),(R (R Z5367 u90 90) u114 114),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u99 Z2658 99),Z6392,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z247,Z3776,Z7625,Z247⟩,⟨(R u71 Z1174 71),(R Z4836 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),Z5504,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2863,Z6626,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z428 65),(R Z4023 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R (R Z5107 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2187,Z5748,Z2187,Z2187⟩,⟨(R u121 Z3048 121),(R Z6846 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4275 u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1654,Z5214,Z1654,Z1654⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6068,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3355,Z6986,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R Z7360 u28 28),(R u65 Z32 65)⟩,⟨Z1073,(R Z4676 u114 114),Z1073,Z1073⟩,⟨Z1893,(R Z5401 u90 90),Z1893,Z1893⟩,⟨(R (R Z2716 u84 84) u114 114),Z6442,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z305 7),Z3828,Z7707,(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),(R Z4879 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2031,Z5596,Z2031,Z2031⟩,⟨(R u56 Z2894 56),Z6702,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4144 u20 20) u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z5128 u20 20) u84 84),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2253,(R Z5838 u114 114),Z2253,Z2253⟩,⟨Z3121,Z6877,Z3121,Z3121⟩⟩,⟨⟨(R u1 Z814 1),(R Z4348 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z5251,Z1723,Z1723⟩,⟨(R u107 Z2440 107),Z6149,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3413,Z7029,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,Z7513,(R u65 Z65 65)⟩,⟨Z1108,(R (R (R Z4758 u20 20) u76 76) u84 84),Z1108,Z1108⟩,⟨Z1923,Z5436,Z1923,Z1923⟩,⟨Z2757,(R Z6496 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z326 71),Z3864,(R Z7746 u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5063 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2079 u120 120),(R Z5641 u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6743,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z618,(R (R Z4184 u20 20) u84 84),Z618,Z618⟩,⟨Z1582,(R (R (R Z5151 u20 20) u84 84) u114 114),Z1582,Z1582⟩,⟨(R u107 Z2274 107),Z5974,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3206 126),Z6897,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z859,Z4408,Z859,Z859⟩,⟨(R Z1761 u114 114),(R Z5286 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u80 Z2500 80),Z6216,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3446,(R Z7132 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3738,(R Z7568 u28 28),(R Z165 u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z4789 u76 76) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1954,Z5466,Z1954,Z1954⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6552 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3886,Z7809,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1386,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1386,Z1386⟩,⟨Z2136,Z5709,Z2136,Z2136⟩,⟨(R u121 Z2964 121),Z6814,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4224,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1633,(R (R Z5183 u20 20) u84 84),Z1633,Z1633⟩,⟨Z2332,Z6022,Z2332,Z2332⟩,⟨Z3318,(R Z6949 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z940 u20 20),Z4515,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1833,(R Z5323 u90 90),Z1833,Z1833⟩,⟨Z2582,Z6280,Z2582,Z2582⟩,⟨Z3527,Z7204,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,Z7288,(R u1 Z15 1)⟩,⟨Z1049,Z4584,Z1049,Z1049⟩,⟨Z1859,(R Z5375 u90 90),Z1859,Z1859⟩,⟨(R u56 Z2667 56),Z6402,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R Z269 u14 14),Z3783,Z7639,(R Z269 u14 14)⟩,⟨(R u56 Z1191 56),(R (R Z4843 u76 76) u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1997 7),Z5524,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2874 u120 120),Z6664,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z440,(R Z4035 u76 76),Z440,Z440⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5111 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z5768 u114 114),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3071,Z6852,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4292 u90 90) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1678 1),Z5223,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2404 63),Z6094,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3373,(R Z6995 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,Z7375,(R u1 Z36 1)⟩,⟨Z1077,(R Z4688 u114 114),Z1077,Z1077⟩,⟨Z1898,(R Z5410 u90 90),Z1898,Z1898⟩,⟨Z2725,Z6450,Z2725,Z2725⟩⟩,⟨⟨(R u7 Z309 7),Z3832,Z7725,(R u7 Z309 7)⟩,⟨(R u57 Z1248 57),(R Z4887 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u56 Z2047 56),Z5606,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6712,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4151 u20 20) u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1553,(R (R Z5133 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2257,Z5848,Z2257,Z2257⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6883,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z827 1),Z4371,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1732,Z5258,Z1732,Z1732⟩,⟨(R (R Z2475 u46 46) u64 64),Z6162,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3422,Z7052,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,Z7518,(R u65 Z69 65)⟩,⟨Z1114,(R (R (R Z4763 u20 20) u76 76) u84 84),Z1114,Z1114⟩,⟨Z1928,Z5446,Z1928,Z1928⟩,⟨Z2766,Z6512,Z2766,Z2766⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3874,(R Z7760 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1364 u28 28),(R (R Z5068 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2083,Z5653,Z2083,Z2083⟩,⟨(R u121 Z2952 121),Z6756,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z624 u14 14),Z4195,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1591,(R (R Z5165 u20 20) u84 84),Z1591,Z1591⟩,⟨Z2285,Z5986,Z2285,Z2285⟩,⟨(R u126 Z3210 126),Z6903,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z884,Z4431,Z884,Z884⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5293,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u57 Z2512 57),Z6232,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3489,Z7147,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3752,(R Z7589 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z4795 u76 76) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1962,Z5481,Z1962,Z1962⟩,⟨(R u126 Z2806 126),Z6572,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7815,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1391,(R (R Z5089 u20 20) u84 84),Z1391,Z1391⟩,⟨(R Z2157 u46 46),Z5713,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6825,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4237,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u80 Z1638 80),(R Z5195 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2344,Z6030,Z2344,Z2344⟩,⟨Z3322,(R Z6961 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z958,Z4527,Z958,Z958⟩,⟨Z1837,(R Z5344 u90 90),Z1837,Z1837⟩,⟨Z2620,Z6292,Z2620,Z2620⟩,⟨Z3533,Z7227,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7314,(R u65 Z20 65)⟩,⟨Z1056,Z4636,Z1056,Z1056⟩,⟨Z1863,(R Z5380 u90 90),Z1863,Z1863⟩,⟨(R u56 Z2677 56),(R Z6410 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z289,Z3803,Z7663,Z289⟩,⟨Z1210,(R Z4852 u76 76),Z1210,Z1210⟩,⟨(R u71 Z2013 71),Z5534,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u56 Z2879 56),Z6676,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z456,(R (R Z4124 u20 20) u84 84),Z456,Z456⟩,⟨Z1490,(R (R Z5117 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z5777 u114 114),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6860,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4316,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z5233,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2415 63),Z6114,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3380,(R Z7000 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,Z7391,(R u1 Z40 1)⟩,⟨Z1088,Z4716,Z1088,Z1088⟩,⟨Z1903,Z5420,Z1903,Z1903⟩,⟨(R Z2740 u61 61),Z6472,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z3840,(R Z7736 u28 28),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R Z4894 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,(R Z5626 u114 114),Z2058,Z2058⟩,⟨(R u57 Z2935 57),Z6720,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z550,(R (R Z4163 u20 20) u84 84),Z550,Z550⟩,⟨(R u63 Z1562 63),(R (R Z5140 u20 20) u84 84),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2261,Z5864,Z2261,Z2261⟩,⟨(R u126 Z3198 126),Z6888,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4380,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1740,Z5264,Z1740,Z1740⟩,⟨Z2482,Z6172,Z2482,Z2482⟩,⟨Z3428,Z7090,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R Z7522 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1124,(R Z4772 u76 76),Z1124,Z1124⟩,⟨(R Z1945 u46 46),Z5452,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2771,Z6520,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z338 7),Z3878,(R Z7765 u28 28),(R u7 Z338 7)⟩,⟨Z1372,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1372,Z1372⟩,⟨(R u121 Z2115 121),Z5670,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),Z6773,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4200,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1603 u127 127),(R (R Z5170 u20 20) u84 84),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2310,Z5996,Z2310,Z2310⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6911,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4455,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z5301 u114 114),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u121 Z2544 121),Z6248,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3500,Z7163,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3757,(R Z7594 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z4809 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1971,Z5486,Z1971,Z1971⟩,⟨Z2825,Z6592,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),(R Z3992 u76 76),Z7846,(R u1 Z392 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5095 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2162 u46 46),Z5730,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6835,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u78 Z703 78),Z4248,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u80 Z1642 80),(R Z5200 u90 90),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u126 Z2377 126),Z6046,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3327,(R Z6972 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4539,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1845 99),(R Z5350 u90 90),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2643,(R Z6362 u28 28),Z2643,Z2643⟩,⟨Z3547,(R Z7248 u28 28),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,Z7267,(R u1 Z5 1)⟩,⟨Z1028,Z4564,Z1028,Z1028⟩,⟨(R u99 Z1850 99),(R Z5359 u90 90),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u99 Z2651 99),Z6382,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3762,Z7619,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z4831 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1976,(R Z5495 u114 114),Z1976,Z1976⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6610,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4012 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5102 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2183,(R Z5739 u114 114),Z2183,Z2183⟩,⟨(R u57 Z3033 57),(R Z6843 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4264 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1650,Z5209,Z1650,Z1650⟩,⟨(R u126 Z2388 126),Z6060,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,Z6981,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7354 u28 28),(R u65 Z29 65)⟩,⟨Z1067,Z4660,Z1067,Z1067⟩,⟨Z1879,(R (R Z5397 u90 90) u114 114),Z1879,Z1879⟩,⟨(R (R Z2713 u114 114) u120 120),Z6432,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z296,Z3823,(R Z7695 u28 28),Z296⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4866 u76 76),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5592 u114 114),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u56 Z2888 56),Z6692,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z493,(R (R Z4139 u20 20) u84 84),Z493,Z493⟩,⟨Z1499,(R (R Z5123 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u107 (R u99 Z2235 99) 107),(R Z5826 u114 114),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3118,Z6874,Z3118,Z3118⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z4340,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u65 Z1704 65),Z5243,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2432 107),(R Z6130 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3388,Z7023,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,Z7507,(R u65 Z62 65)⟩,⟨Z1103,(R (R (R Z4755 u20 20) u76 76) u84 84),Z1103,Z1103⟩,⟨Z1920,Z5429,Z1920,Z1920⟩,⟨Z2749,Z6488,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z322 71),Z3861,(R Z7743 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5060 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2074,Z5636,Z2074,Z2074⟩,⟨(R u57 Z2945 57),Z6736,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4172 u20 20) u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1574,(R (R Z5146 u20 20) u84 84),Z1574,Z1574⟩,⟨(R u107 Z2270 107),Z5960,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3203 126),Z6893,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z853 65),Z4396,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z5273,Z1756,Z1756⟩,⟨(R u80 Z2495 80),(R Z6196 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3441,Z7114,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3733,Z7541,(R Z162 u20 20)⟩,⟨Z1129,(R Z4780 u76 76),Z1129,Z1129⟩,⟨Z1951,Z5460,Z1951,Z1951⟩,⟨(R u62 Z2781 62),(R Z6536 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3883,Z7804,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1378,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1378,Z1378⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5696 u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2961 121),(R Z6796 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4216,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5178 u20 20) u84 84) u114 114),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6012,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3303 126),Z6929,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z917,(R Z4491 u114 114),Z917,Z917⟩,⟨Z1829,(R Z5320 u90 90),Z1829,Z1829⟩,⟨(R Z2556 u114 114),Z6269,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3519,Z7169,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,Z7284,(R u1 Z11 1)⟩,⟨Z1044,Z4576,Z1044,Z1044⟩,⟨(R u99 Z1854 99),(R Z5369 u90 90),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u99 Z2659 99),Z6394,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z263,Z3778,(R Z7633 u28 28),Z263⟩,⟨(R u71 Z1175 71),(R Z4838 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),Z5513,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2864,Z6628,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z430 65),(R Z4024 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5108 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2188,Z5761,Z2188,Z2188⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6847 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4283 u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1659,(R Z5216 u114 114),Z1659,Z1659⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6080,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3357,Z6987,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,Z7365,(R u65 Z33 65)⟩,⟨Z1074,(R Z4679 u114 114),Z1074,Z1074⟩,⟨Z1894,(R (R Z5403 u90 90) u114 114),Z1894,Z1894⟩,⟨(R (R Z2717 u84 84) u120 120),Z6444,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),Z3829,Z7708,(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R Z4881 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2041,Z5600,Z2041,Z2041⟩,⟨(R u56 Z2897 56),Z6704,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4145 u20 20) u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 Z1541 126),(R (R Z5130 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2254,(R Z5839 u114 114),Z2254,Z2254⟩,⟨Z3123,Z6879,Z3123,Z3123⟩⟩,⟨⟨(R u1 Z817 1),Z4355,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z5252 u114 114),Z1724,Z1724⟩,⟨(R Z2451 u127 127),Z6150,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3415,Z7041,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,Z7514,(R u65 Z66 65)⟩,⟨Z1109,(R (R (R Z4760 u20 20) u76 76) u84 84),Z1109,Z1109⟩,⟨Z1924,(R Z5437 u114 114),Z1924,Z1924⟩,⟨Z2758,Z6500,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z330 71),Z3866,(R Z7755 u28 28),(R u71 Z330 71)⟩,⟨Z1341,(R (R Z5065 u20 20) u84 84),Z1341,Z1341⟩,⟨(R Z2080 u120 120),Z5643,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2949 121),Z6752,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4189 u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1584,(R (R Z5152 u20 20) u84 84),Z1584,Z1584⟩,⟨(R u107 Z2276 107),Z5976,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3207 126),Z6898,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z864,Z4415,Z864,Z864⟩,⟨(R Z1762 u114 114),Z5288,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2501,Z6220,Z2501,Z2501⟩,⟨Z3447,(R Z7135 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3739,(R Z7578 u28 28),(R Z166 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z4791 u76 76) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1956,(R Z5467 u114 114),Z1956,Z1956⟩,⟨(R u62 Z2789 62),(R Z6560 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z366 71),Z3966,Z7810,(R u71 Z366 71)⟩,⟨Z1388,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1388,Z1388⟩,⟨Z2140,Z5710,Z2140,Z2140⟩,⟨Z2965,Z6818,Z2965,Z2965⟩⟩,⟨⟨(R u78 Z683 78),Z4227,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1634,(R (R Z5185 u20 20) u84 84),Z1634,Z1634⟩,⟨Z2336,Z6024,Z2336,Z2336⟩,⟨Z3319,Z6950,Z3319,Z3319⟩⟩,⟨⟨(R Z942 u20 20),Z4516,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1834,(R Z5325 u90 90),Z1834,Z1834⟩,⟨Z2585,Z6284,Z2585,Z2585⟩,⟨Z3528,Z7210,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,Z7289,(R u1 Z16 1)⟩,⟨Z1051,Z4623,Z1051,Z1051⟩,⟨Z1860,(R (R Z5376 u90 90) u114 114),Z1860,Z1860⟩,⟨Z2668,Z6404,Z2668,Z2668⟩⟩,⟨⟨Z270,Z3786,(R Z7646 u28 28),Z270⟩,⟨(R u56 Z1197 56),(R Z4845 u76 76),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2007 71),(R Z5526 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6666,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z444,(R Z4036 u76 76),Z444,Z444⟩,⟨Z1484,(R (R Z5113 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u107 Z2222 107),Z5772,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z3092 u64 64),Z6857,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4307 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5224,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2405,Z6098,Z2405,Z2405⟩,⟨Z3375,(R Z6996 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,Z7383,(R u1 Z37 1)⟩,⟨Z1079,Z4696,Z1079,Z1079⟩,⟨Z1899,(R Z5413 u90 90),Z1899,Z1899⟩,⟨Z2731,Z6452,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z310 7),Z3833,Z7728,(R u7 Z310 7)⟩,⟨(R u57 Z1250 57),(R (R Z4889 u76 76) u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2048,Z5609,Z2048,Z2048⟩,⟨(R (R u56 Z2903 56) u64 64),Z6713,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4152 u20 20) u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1554,(R (R Z5134 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2258,(R Z5853 u114 114),Z2258,Z2258⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6884,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z828 1),Z4372,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1734,Z5260,Z1734,Z1734⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6164,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3424,Z7062,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,Z7519,(R u65 Z70 65)⟩,⟨Z1115,(R (R (R Z4764 u20 20) u76 76) u84 84),Z1115,Z1115⟩,⟨Z1931,Z5447,Z1931,Z1931⟩,⟨Z2767,Z6513,Z2767,Z2767⟩⟩,⟨⟨Z334,Z3875,(R Z7761 u28 28),Z334⟩,⟨Z1368,(R (R Z5069 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u57 Z2089 57),Z5661,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2953 121),Z6762,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z625,Z4196,Z625,Z625⟩,⟨Z1600,(R (R (R Z5166 u20 20) u84 84) u114 114),Z1600,Z1600⟩,⟨(R Z2294 u76 76),Z5988,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u63 Z3228 63),Z6905,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z885 u20 20),Z4439,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5294,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u57 Z2515 57),Z6240,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3491,Z7150,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3754,(R Z7591 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z4799 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1963,(R Z5482 u114 114),Z1963,Z1963⟩,⟨(R u126 Z2807 126),Z6580,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z3983 u76 76),Z7835,(R u71 Z370 71)⟩,⟨Z1392,(R (R Z5090 u20 20) u84 84),Z1392,Z1392⟩,⟨(R Z2159 u46 46),Z5715,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6829 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4239,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1639,(R Z5196 u90 90),Z1639,Z1639⟩,⟨Z2345,Z6032,Z2345,Z2345⟩,⟨Z3323,Z6965,Z3323,Z3323⟩⟩,⟨⟨Z961,Z4528,Z961,Z961⟩,⟨Z1838,(R (R Z5346 u90 90) u114 114),Z1838,Z1838⟩,⟨(R Z2634 u35 35),Z6356,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3534,Z7233,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z7322 u28 28),(R u65 Z21 65)⟩,⟨Z1058,Z4644,Z1058,Z1058⟩,⟨Z1870,(R Z5390 u90 90),Z1870,Z1870⟩,⟨(R u56 Z2678 56),(R Z6412 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u78 Z290 78),Z3805,Z7677,(R u78 Z290 78)⟩,⟨Z1222,(R (R Z4853 u76 76) u114 114),Z1222,Z1222⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5543,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u56 Z2881 56),Z6680,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1495,(R (R Z5119 u20 20) u84 84),Z1495,Z1495⟩,⟨(R u107 Z2228 107),Z5781,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3106,Z6862,Z3106,Z3106⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4324,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5235,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u63 Z2417 63),Z6120,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3382,Z7003,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R Z7491 u28 28),(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1905,Z5423,Z1905,Z1905⟩,⟨(R Z2741 u61 61),Z6476,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z3854,(R Z7737 u28 28),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z4899 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,Z5628,Z2061,Z2061⟩,⟨(R u57 Z2936 57),(R Z6721 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z555,(R (R Z4164 u20 20) u84 84),Z555,Z555⟩,⟨(R u63 Z1563 63),(R (R Z5141 u20 20) u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2262,Z5886,Z2262,Z2262⟩,⟨(R u126 Z3199 126),Z6889,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4383,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z5266,Z1743,Z1743⟩,⟨(R u80 Z2487 80),Z6180,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3430,(R Z7097 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3712,(R Z7525 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1125,(R Z4774 u76 76),Z1125,Z1125⟩,⟨(R Z1946 u46 46),Z5456,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2772,Z6524,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z340 7),Z3879,(R Z7768 u28 28),(R u7 Z340 7)⟩,⟨Z1373,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1373,Z1373⟩,⟨(R u121 Z2117 121),Z5680,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),Z6774,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4203,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1604 u127 127),(R (R (R Z5172 u20 20) u84 84) u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2313,Z5998,Z2313,Z2313⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6920,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z4471,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5308,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u121 Z2547 121),Z6252,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3501,Z7164,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3758,(R Z7595 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R Z4811 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1972,(R Z5488 u114 114),Z1972,Z1972⟩,⟨(R u56 Z2826 56),Z6594,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3995 u76 76),Z7848,(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5096 u20 20) u84 84) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2171,(R Z5732 u114 114),Z2171,Z2171⟩,⟨(R u57 Z3020 57),Z6837,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z705,(R Z4255 u90 90),Z705,Z705⟩,⟨Z1643,(R (R Z5202 u90 90) u114 114),Z1643,Z1643⟩,⟨(R u126 Z2380 126),Z6048,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3333,Z6973,Z3333,Z3333⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z4547,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 Z1846 99),(R Z5352 u90 90),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u99 Z2645 99),(R Z6364 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3550,(R Z7252 u28 28),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,Z7270,(R u1 Z6 1)⟩,⟨Z1032,(R Z4567 u114 114),Z1032,Z1032⟩,⟨(R u99 Z1851 99),(R Z5361 u90 90),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u99 Z2655 99),Z6384,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3763,Z7622,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z4832 u76 76) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,(R Z5497 u114 114),Z1977,Z1977⟩,⟨(R u63 Z2836 63),Z6614,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4019 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R (R Z5103 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2185,(R Z5741 u114 114),Z2185,Z2185⟩,⟨(R u121 Z3046 121),(R Z6844 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4267 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1651 80),Z5210,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6062 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3352,(R Z6982 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7356 u28 28),(R u65 Z30 65)⟩,⟨Z1070,Z4667,Z1070,Z1070⟩,⟨Z1885,(R Z5398 u90 90),Z1885,Z1885⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6436,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),Z3826,(R Z7696 u28 28),(R u7 Z302 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4876 u76 76),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),Z5593,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u56 Z2890 56),Z6694,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z499,(R (R Z4141 u20 20) u84 84),Z499,Z499⟩,⟨(R u126 Z1530 126),(R (R Z5125 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2238 107),Z5830,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3119,Z6875,Z3119,Z3119⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4343,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1712,Z5245,Z1712,Z1712⟩,⟨(R u107 Z2434 107),Z6136,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3390,Z7024,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,Z7508,(R u65 Z63 65)⟩,⟨Z1105,(R (R (R Z4756 u20 20) u76 76) u84 84),Z1105,Z1105⟩,⟨Z1921,Z5432,Z1921,Z1921⟩,⟨Z2752,Z6492,Z2752,Z2752⟩⟩,⟨⟨(R u71 Z324 71),Z3862,(R Z7744 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5061 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2077 u120 120),(R Z5638 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2946 57),(R Z6738 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,(R (R Z4176 u20 20) u84 84),Z599,Z599⟩,⟨Z1580,(R (R Z5149 u20 20) u84 84),Z1580,Z1580⟩,⟨(R u107 Z2271 107),Z5964,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3204 126),Z6895,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4400 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1759 u114 114),Z5275,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u80 Z2498 80),Z6200,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3443,Z7123,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z163,Z3735,Z7557,Z163⟩,⟨(R u7 Z1132 7),(R Z4782 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1952,Z5462,Z1952,Z1952⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6538 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z3884,Z7806,(R u71 Z363 71)⟩,⟨Z1379,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1379,Z1379⟩,⟨(R u121 Z2126 121),Z5698,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R Z6808 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4221,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z5179 u20 20) u84 84) u114 114),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2323,Z6016,Z2323,Z2323⟩,⟨(R u126 Z3306 126),Z6931,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z935,(R Z4492 u114 114),Z935,Z935⟩,⟨Z1830,(R (R Z5321 u90 90) u114 114),Z1830,Z1830⟩,⟨Z2576,Z6272,Z2576,Z2576⟩,⟨Z3521,Z7182,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7285,(R u1 Z12 1)⟩,⟨Z1046,Z4581,Z1046,Z1046⟩,⟨Z1856,(R Z5371 u90 90),Z1856,Z1856⟩,⟨Z2661,Z6398,Z2661,Z2661⟩⟩,⟨⟨Z266,Z3780,Z7634,Z266⟩,⟨Z1177,(R Z4839 u76 76),Z1177,Z1177⟩,⟨(R u7 Z1992 7),Z5517,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6656,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4027 u76 76) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5109 u20 20) u84 84) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z5762 u114 114),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R u121 Z3059 121),Z6848,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4288 u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1666 1),Z5218,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z6084,Z2401,Z2401⟩,⟨Z3359,Z6988,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3641,Z7366,(R (R u65 Z34 65) u67 67)⟩,⟨Z1075,(R Z4680 u114 114),Z1075,Z1075⟩,⟨Z1895,(R (R Z5404 u90 90) u114 114),Z1895,Z1895⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6446,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z307 7),Z3830,Z7722,(R u7 Z307 7)⟩,⟨(R u57 Z1244 57),(R (R Z4883 u76 76) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u56 Z2042 56),(R Z5602 u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6708,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4147 u20 20) u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5131 u20 20) u84 84),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2255,(R Z5841 u114 114),Z2255,Z2255⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6880,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4356,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z5254,Z1726,Z1726⟩,⟨Z2454,Z6152,Z2454,Z2454⟩,⟨Z3417,Z7044,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,Z7516,(R u65 Z67 65)⟩,⟨Z1112,(R (R (R Z4761 u20 20) u76 76) u84 84),Z1112,Z1112⟩,⟨Z1925,Z5439,Z1925,Z1925⟩,⟨Z2761,Z6502,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z331 71),Z3868,(R Z7757 u28 28),(R u71 Z331 71)⟩,⟨Z1358,(R (R Z5066 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2081 u120 120),Z5645,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2950 121),(R Z6754 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4191 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1585,(R (R Z5153 u20 20) u84 84),Z1585,Z1585⟩,⟨Z2280,Z5980,Z2280,Z2280⟩,⟨(R u126 Z3208 126),Z6899,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z873,Z4416,Z873,Z873⟩,⟨(R Z1763 u114 114),Z5290,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2507,Z6224,Z2507,Z2507⟩,⟨Z3449,Z7140,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3741,Z7583,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z4792 u76 76) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,Z5469,Z1957,Z1957⟩,⟨(R u62 Z2790 62),(R Z6562 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z3977 u20 20) u76 76) u84 84),Z7811,(R u71 Z367 71)⟩,⟨Z1389,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1389,Z1389⟩,⟨Z2145,(R Z5711 u114 114),Z2145,Z2145⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6819 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4228,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u80 Z1635 80),(R (R Z5188 u20 20) u84 84),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2339,Z6026,Z2339,Z2339⟩,⟨Z3320,Z6954,Z3320,Z3320⟩⟩,⟨⟨Z943,Z4523,Z943,Z943⟩,⟨Z1835,(R Z5340 u90 90),Z1835,Z1835⟩,⟨Z2586,Z6286,Z2586,Z2586⟩,⟨Z3530,(R Z7217 u28 28),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,Z7309,(R u1 Z17 1)⟩,⟨Z1053,Z4624,Z1053,Z1053⟩,⟨Z1861,(R Z5377 u90 90),Z1861,Z1861⟩,⟨(R u56 Z2671 56),Z6406,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u78 Z287 78),Z3789,(R Z7650 u28 28),(R u78 Z287 78)⟩,⟨(R u56 Z1202 56),(R Z4847 u76 76),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5530,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6668,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z450,(R (R Z4121 u20 20) u84 84),Z450,Z450⟩,⟨Z1485,(R (R Z5115 u20 20) u84 84),Z1485,Z1485⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z5774 u114 114),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6858,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4308 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z5227,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2409 63),Z6100,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3376,(R Z6997 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,Z7388,(R u1 Z38 1)⟩,⟨Z1082,Z4704,Z1082,Z1082⟩,⟨Z1900,Z5418,Z1900,Z1900⟩,⟨Z2735,(R Z6456 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z311 7),Z3835,Z7729,(R u7 Z311 7)⟩,⟨(R u57 Z1251 57),(R (R Z4890 u76 76) u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2052,(R Z5611 u114 114),Z2052,Z2052⟩,⟨(R (R u56 Z2904 56) u64 64),Z6717,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4159 u20 20) u84 84),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u63 Z1557 63),(R (R Z5136 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2259,(R Z5855 u114 114),Z2259,Z2259⟩,⟨(R u126 Z3195 126),Z6885,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z830 1),Z4375,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1735,Z5261,Z1735,Z1735⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6166,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3425,Z7083,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,Z7520,(R u65 Z71 65)⟩,⟨Z1121,(R (R (R Z4766 u20 20) u76 76) u84 84),Z1121,Z1121⟩,⟨Z1936,(R Z5448 u114 114),Z1936,Z1936⟩,⟨Z2769,Z6514,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z335 7),Z3876,(R Z7762 u28 28),(R u7 Z335 7)⟩,⟨Z1369,(R (R Z5071 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u57 Z2093 57),Z5665,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2954 121),(R Z6769 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4197,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1601 u127 127),(R (R Z5167 u20 20) u84 84),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2295,(R Z5990 u28 28),Z2295,Z2295⟩,⟨(R u63 Z3229 63),Z6906,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z887 u20 20),Z4443,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1797 99),Z5296,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u57 Z2516 57),Z6244,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3495,Z7158,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3755,(R Z7592 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z4805 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1966,Z5483,Z1966,Z1966⟩,⟨(R u126 Z2818 126),Z6584,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z387,(R Z3984 u76 76),Z7844,Z387⟩,⟨Z1393,(R (R Z5091 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2160,Z5725,Z2160,Z2160⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6831,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z4240,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u80 Z1640 80),(R Z5197 u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2346,Z6036,Z2346,Z2346⟩,⟨Z3324,Z6966,Z3324,Z3324⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z4531 u114 114),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1839 u35 35),(R Z5347 u90 90),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2635,Z6358,Z2635,Z2635⟩,⟨Z3545,Z7234,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z7326,(R u65 Z22 65)⟩,⟨Z1060,(R Z4651 u114 114),Z1060,Z1060⟩,⟨Z1871,(R (R Z5391 u90 90) u114 114),Z1871,Z1871⟩,⟨Z2680,Z6416,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z291 78),Z3806,Z7678,(R u78 Z291 78)⟩,⟨(R Z1229 u84 84),(R Z4861 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5545 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 Z2882 56),Z6682,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u78 Z473 78),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1496,(R (R Z5120 u20 20) u84 84),Z1496,Z1496⟩,⟨(R u107 (R u99 Z2230 99) 107),Z5784,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3115,Z6869,Z3115,Z3115⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4327,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5237,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2423 u43 43),Z6124,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3384,Z7005,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,Z7496,(R u1 Z42 1)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1911,Z5424,Z1911,Z1911⟩,⟨(R Z2743 u61 61),Z6480,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z3858,(R Z7738 u28 28),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,Z5630,Z2067,Z2067⟩,⟨(R u57 Z2939 57),Z6725,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z561,(R (R (R Z4167 u20 20) u84 84) u114 114),Z561,Z561⟩,⟨(R u63 Z1566 63),(R (R (R Z5142 u20 20) u84 84) u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2264 u43 43),Z5918,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3200 126),Z6890,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4384,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1749,Z5269,Z1749,Z1749⟩,⟨Z2488,Z6184,Z2488,Z2488⟩,⟨Z3433,Z7102,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,(R Z7526 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1126,(R Z4776 u76 76),Z1126,Z1126⟩,⟨(R Z1948 u46 46),Z5457,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6526,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z3880,Z7772,(R u7 Z341 7)⟩,⟨Z1375,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1375,Z1375⟩,⟨(R u121 Z2119 121),(R Z5681 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2958 121),Z6777,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4204,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1605 u127 127),(R (R Z5173 u20 20) u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6000,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6923,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4472,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z5315 u90 90),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u121 Z2548 121),(R Z6256 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3503,Z7165,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3759,(R Z7596 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z4820 u76 76) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1973,Z5490,Z1973,Z1973⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6596,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3996 u76 76),Z7851,(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5097 u20 20) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2175,Z5734,Z2175,Z2175⟩,⟨(R u57 Z3022 57),(R Z6839 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4256 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1644 80),(R Z5203 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u126 Z2382 126),Z6052,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3335,Z6976,Z3335,Z3335⟩⟩,⟨⟨(R Z969 u67 67),Z4548,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1847 99),(R Z5353 u90 90),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2646,Z6368,Z2646,Z2646⟩,⟨Z3563,(R Z7255 u28 28),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,Z7279,(R u1 Z7 1)⟩,⟨Z1038,(R Z4568 u114 114),Z1038,Z1038⟩,⟨(R u99 Z1852 99),(R Z5366 u90 90),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u99 Z2656 99),Z6386,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3775,Z7623,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z4834 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),Z5499,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2839 63),Z6622,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4020 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R (R Z5105 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2186,Z5745,Z2186,Z2186⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6845 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4271 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1652 80),Z5212,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u126 Z2391 126),(R Z6064 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3353,Z6983,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R Z7357 u28 28),(R u65 Z31 65)⟩,⟨Z1072,Z4668,Z1072,Z1072⟩,⟨Z1888,(R Z5399 u90 90),Z1888,Z1888⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6440,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z3827,Z7700,(R u7 Z304 7)⟩,⟨Z1235,(R (R Z4877 u76 76) u114 114),Z1235,Z1235⟩,⟨Z2030,Z5594,Z2030,Z2030⟩,⟨(R u56 Z2891 56),Z6700,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z514,(R (R Z4143 u20 20) u84 84),Z514,Z514⟩,⟨(R u126 Z1535 126),(R (R Z5127 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2242,Z5833,Z2242,Z2242⟩,⟨Z3120,Z6876,Z3120,Z3120⟩⟩,⟨⟨Z811,Z4344,Z811,Z811⟩,⟨Z1720,Z5250,Z1720,Z1720⟩,⟨(R u107 Z2438 107),Z6148,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3412,Z7026,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,(R Z7512 u28 28),(R u65 Z64 65)⟩,⟨Z1106,(R (R (R Z4757 u20 20) u76 76) u84 84),Z1106,Z1106⟩,⟨Z1922,Z5435,Z1922,Z1922⟩,⟨Z2755,(R Z6494 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z325 71),Z3863,(R Z7745 u28 28),(R u71 Z325 71)⟩,⟨(R Z1312 u28 28),(R (R Z5062 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2078,(R Z5639 u114 114),Z2078,Z2078⟩,⟨(R u57 Z2947 57),Z6739,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z615,(R (R Z4183 u20 20) u84 84),Z615,Z615⟩,⟨Z1581,(R (R Z5150 u20 20) u84 84),Z1581,Z1581⟩,⟨(R u107 Z2273 107),Z5968,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3205 126),Z6896,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4407,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1760,Z5285,Z1760,Z1760⟩,⟨(R u80 Z2499 80),Z6212,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3445,(R Z7128 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3737,Z7559,(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),(R (R Z4787 u76 76) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1953,Z5465,Z1953,Z1953⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6548 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z3885,Z7808,(R u71 Z364 71)⟩,⟨Z1384,(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),Z1384,Z1384⟩,⟨(R u121 Z2128 121),Z5703,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z6810,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4223,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5181 u20 20) u84 84) u114 114),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2330,Z6020,Z2330,Z2330⟩,⟨(R (R Z3315 u120 120) u127 127),Z6947,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z938 u20 20),Z4499,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,(R Z5322 u90 90),Z1831,Z1831⟩,⟨Z2581,Z6276,Z2581,Z2581⟩,⟨Z3524,Z7203,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,Z7286,(R u1 Z13 1)⟩,⟨Z1047,Z4583,Z1047,Z1047⟩,⟨Z1857,(R Z5374 u90 90),Z1857,Z1857⟩,⟨Z2666,Z6400,Z2666,Z2666⟩⟩,⟨⟨(R Z268 u14 14),Z3782,Z7638,(R Z268 u14 14)⟩,⟨Z1182,(R Z4842 u76 76),Z1182,Z1182⟩,⟨(R u7 Z1993 7),Z5519,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6660,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z436,(R (R Z4028 u76 76) u114 114),Z436,Z436⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5110 u20 20) u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2219 107),Z5766,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6851,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4291 u90 90) u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1677 1),Z5220,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2403,Z6092,Z2403,Z2403⟩,⟨Z3372,(R Z6992 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3653,Z7372,Z35⟩,⟨Z1076,(R Z4687 u114 114),Z1076,Z1076⟩,⟨Z1897,(R (R Z5406 u90 90) u114 114),Z1897,Z1897⟩,⟨Z2719,Z6448,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z308 7),Z3831,Z7723,(R u7 Z308 7)⟩,⟨(R u57 Z1245 57),(R Z4885 u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u56 Z2044 56),Z5604,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6710,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4149 u20 20) u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R (R Z5132 u20 20) u84 84) u114 114),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2256,Z5845,Z2256,Z2256⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6881,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z825 1),Z4364,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1729,Z5256,Z1729,Z1729⟩,⟨Z2459,Z6160,Z2459,Z2459⟩,⟨Z3420,Z7047,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,Z7517,(R u65 Z68 65)⟩,⟨Z1113,(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114),Z1113,Z1113⟩,⟨Z1927,Z5441,Z1927,Z1927⟩,⟨Z2764,Z6504,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z332 71),Z3873,(R Z7759 u28 28),(R u71 Z332 71)⟩,⟨Z1359,(R (R (R Z5067 u20 20) u84 84) u114 114),Z1359,Z1359⟩,⟨(R Z2082 u120 120),Z5648,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2951 121),Z6755,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4192 u90 90),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1590,(R (R Z5155 u20 20) u84 84),Z1590,Z1590⟩,⟨Z2282,Z5984,Z2282,Z2282⟩,⟨(R u126 Z3209 126),Z6900,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z882,Z4427,Z882,Z882⟩,⟨(R Z1764 u114 114),(R Z5292 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u57 Z2509 57),Z6226,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3488,Z7141,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3750,(R Z7588 u28 28),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1143 7),(R (R (R Z4793 u76 76) u90 90) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1960,Z5471,Z1960,Z1960⟩,⟨(R u62 Z2792 62),(R Z6568 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7814,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1390,(R (R Z5088 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2151,Z5712,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6821,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z4231 u114 114),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1637,(R Z5193 u90 90),Z1637,Z1637⟩,⟨Z2342,Z6028,Z2342,Z2342⟩,⟨Z3321,Z6955,Z3321,Z3321⟩⟩,⟨⟨Z954,Z4524,Z954,Z954⟩,⟨Z1836,(R Z5342 u90 90),Z1836,Z1836⟩,⟨Z2613,Z6288,Z2613,Z2613⟩,⟨Z3531,Z7222,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R Z7310 u28 28),(R u1 Z18 1)⟩,⟨Z1054,Z4635,Z1054,Z1054⟩,⟨Z1862,(R Z5378 u90 90),Z1862,Z1862⟩,⟨(R u56 Z2672 56),Z6408,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u78 Z288 78),Z3801,Z7662,(R u78 Z288 78)⟩,⟨(R Z1203 u20 20),(R Z4849 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2012 71),Z5532,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2877 u127 127),Z6672,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z455,(R (R Z4123 u20 20) u84 84),Z455,Z455⟩,⟨Z1487,(R (R Z5116 u20 20) u84 84),Z1487,Z1487⟩,⟨(R u107 (R u99 Z2224 99) 107),(R Z5775 u114 114),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6859,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4313,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5231,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2411 63),Z6104,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3378,(R Z6999 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3660,Z7390,(R u1 Z39 1)⟩,⟨Z1083,Z4715,Z1083,Z1083⟩,⟨Z1902,Z5419,Z1902,Z1902⟩,⟨Z2738,Z6460,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z314 7),Z3837,(R Z7733 u28 28),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),(R (R Z4892 u76 76) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,Z5613,Z2057,Z2057⟩,⟨(R u57 Z2933 57),Z6719,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z548,(R (R Z4160 u20 20) u84 84),Z548,Z548⟩,⟨(R u63 Z1560 63),(R (R Z5138 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2260,(R Z5858 u114 114),Z2260,Z2260⟩,⟨(R u126 Z3197 126),Z6887,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4379,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,(R Z5262 u114 114),Z1738,Z1738⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6168,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3427,Z7084,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z87,Z3708,Z7521,Z87⟩,⟨Z1123,(R Z4771 u76 76),Z1123,Z1123⟩,⟨Z1937,Z5450,Z1937,Z1937⟩,⟨Z2770,Z6516,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z337 7),Z3877,(R Z7764 u28 28),(R u7 Z337 7)⟩,⟨Z1370,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1370,Z1370⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5666 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2955 121),Z6771,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4199,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1602 u127 127),(R (R Z5168 u20 20) u84 84),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2306,(R Z5992 u28 28),Z2306,Z2306⟩,⟨(R u63 Z3231 63),(R Z6907 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4447 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5299 u114 114),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u57 Z2518 57),Z6245,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3498,Z7159,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z194,Z3756,(R Z7593 u28 28),Z194⟩,⟨(R u7 Z1149 7),(R (R Z4807 u76 76) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,Z5484,Z1969,Z1969⟩,⟨(R (R Z2821 u114 114) u120 120),Z6588,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3988 u76 76) u90 90),Z7845,(R u1 Z389 1)⟩,⟨Z1427,(R (R Z5092 u20 20) u84 84),Z1427,Z1427⟩,⟨(R Z2161 u46 46),(R Z5726 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6834,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z696 78),Z4247,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1641,(R Z5198 u90 90),Z1641,Z1641⟩,⟨Z2347,Z6040,Z2347,Z2347⟩,⟨Z3326,Z6971,Z3326,Z3326⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z4532 u114 114),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1844,(R Z5348 u90 90),Z1844,Z1844⟩,⟨(R u99 Z2642 99),Z6360,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3546,Z7243,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,Z7338,(R u65 Z23 65)⟩,⟨Z1062,(R Z4652 u114 114),Z1062,Z1062⟩,⟨Z1873,(R Z5393 u90 90),Z1873,Z1873⟩,⟨(R u56 Z2683 56),Z6428,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z292,Z3808,(R Z7692 u28 28),Z292⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4862 u76 76) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2019 71),Z5562,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 Z2884 56),Z6686,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4131 u20 20) u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1497,(R (R (R Z5121 u20 20) u84 84) u114 114),Z1497,Z1497⟩,⟨(R u107 (R u99 Z2232 99) 107),Z5818,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3116,Z6870,Z3116,Z3116⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z4328,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5239,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u107 Z2428 107),Z6126,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3385,Z7010,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R Z7502 u28 28),(R u1 Z44 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z4753 u20 20) u76 76) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1914,(R Z5425 u114 114),Z1914,Z1914⟩,⟨(R Z2744 u61 61),Z6484,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z3859,(R Z7739 u28 28),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),(R (R Z5058 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2069,(R Z5632 u114 114),Z2069,Z2069⟩,⟨(R u57 Z2940 57),Z6726,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4168 u20 20) u84 84) u114 114),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u63 Z1571 63),(R (R Z5143 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2266 u43 43),Z5942,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 Z3201 126),(R Z6891 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4391,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1751,Z5270,Z1751,Z1751⟩,⟨(R u80 Z2489 80),Z6188,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3434,Z7107,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3715,(R Z7527 u28 28),Z141⟩,⟨Z1127,(R Z4777 u76 76),Z1127,Z1127⟩,⟨(R Z1949 u46 46),(R Z5458 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2777 62),Z6530,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z344 7),Z3881,Z7787,(R u7 Z344 7)⟩,⟨Z1376,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1376,Z1376⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5687 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2959 121),Z6794,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z641,Z4211,Z641,Z641⟩,⟨Z1606,(R (R Z5174 u20 20) u84 84),Z1606,Z1606⟩,⟨(R (R Z2318 u46 46) u61 61),Z6008,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6926,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4475,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5317 u90 90),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u121 Z2550 121),Z6260,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3505,Z7166,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3760,Z7607,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z4822 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1974,Z5492,Z1974,Z1974⟩,⟨(R u56 Z2828 56),Z6600,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3999 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5098 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2177,Z5736,Z2177,Z2177⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6840 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4260 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1646 80),(R Z5204 u90 90),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6056,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3337,Z6978,Z3337,Z3337⟩⟩,⟨⟨Z1023,Z4559,Z1023,Z1023⟩,⟨(R u99 Z1848 99),(R Z5356 u90 90),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u99 Z2647 99),Z6370,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3564,Z7260,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39558 ok39558)
