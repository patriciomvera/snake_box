import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s37207 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 425991) (lf 972878686393663536) (lf 155653)) (node (lf 59926403964965) (lf 8265042150715703230492) (lf 59926403964965) (lf 59926403964965)) (node (lf 15034097868) (lf 954873077803057210) (lf 15034097868) (lf 15034097868)) (node (lf 8523800679) (lf 104465953677374) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000833945388945089052676) (lf 1117004865827602443) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 954868679756480552) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 981894678385999944) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 747672309632122888) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 868404) (lf 1269787) (lf 1269787)) (node (lf 141300197744825) (lf 8265060173910305767468) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181492323) (lf 1130493675550572552) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 7010456383720266088468) (lf 3211569) (lf 3211569))) (node (node (lf 12886220956) (lf 15436071014) (lf 12886220956) (lf 12886220956)) (node (lf 48933166948361) (lf 1035947767908483124) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261412394) (lf 137999044624410) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3440987) (lf 7969714100451206758426) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106663500726404) (lf 864776894657298443) (lf 114362766786634) (lf 106663500726404)) (node (lf 130304007577741) (lf 981870489130188828) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 1117009263874179130) (lf 14698569875) (lf 14698569875)) (node (lf 141303956185273) (lf 1130531062570352702) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 647199) (lf 94568469331996) (lf 647199) (lf 647199)) (node (lf 100617327796375) (lf 116555346772008) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 1008918473831350348) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 8781695088973470040072) (lf 3162383) (lf 3162383))) (node (node (lf 14631002258) (lf 13690830906) (lf 14631002258) (lf 14631002258)) (node (lf 9445602263833815416992) (lf 1035922479409578028) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 129757943185572) (lf 666609718919331852) (lf 129757943185572) (lf 129757943185572)) (node (lf 3473723) (lf 6272631656766815633428) (lf 3473723) (lf 3473723))) (node (node (lf 15235063971) (lf 6715389547731715719196) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874296242312) (lf 1008906378532044854) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449960527) (lf 1130525562998865952) (lf 7449960527) (lf 7449960527)) (node (lf 3359079) (lf 101165807747104) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 136347495235595) (lf 10000375941) (lf 10000375941)) (node (lf 1564839) (lf 981879282806915112) (lf 1564839) (lf 1564839)) (node (lf 990910679573102740) (lf 7822320312737077985344) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2105595) (lf 1130534361910591562) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 12214255656) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115739) (lf 819749693805723692) (lf 34638576115739) (lf 34638576115739)) (node (lf 12913153249393756454942) (lf 1035944469642133588) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 8559955859918876213260) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682637) (lf 12885934144) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412161093) (lf 100064014286900) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526567) (lf 1130488178797658132) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195205) (lf 7969786154746709934100) (lf 3195205) (lf 3195205))) (node (node (lf 10847144904496058220550) (lf 7084369465202851627036) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14631395522) (lf 8043699250522946633782) (lf 14631395522) (lf 14631395522)) (node (lf 974965) (lf 138001058676774) (lf 974965) (lf 974965)) (node (lf 3539313) (lf 8781442902787499622436) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9740205152082650513412) (lf 100059450884103) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 900819985864507432) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 9150566950839874437184) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902398014) (lf 6493920521460625080328) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10182836931262867980292) (lf 116559775957036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 69823216705567) (lf 981879282807029804) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345490641) (lf 1117019159479009382) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162407) (lf 936838891842076684) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 123159530176596) (lf 4228112407) (lf 4228112407)) (node (lf 13758931077) (lf 105560230330420) (lf 13758931077) (lf 13758931077)) (node (lf 66527500509225) (lf 1130496975025029142) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342667) (lf 936859783100186644) (lf 3342667) (lf 3342667))) (node (node (lf 10920940892388331929636) (lf 1035913683047759900) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130306155323533) (lf 1008906379203444790) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 138002669322282) (lf 2023635) (lf 2023635)) (node (lf 3391869) (lf 972878685722574886) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286731) (lf 14227767307) (lf 972891880533196848) (lf 286731)) (node (lf 11068532859376786292748) (lf 8486421093999130017820) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5704933443) (lf 109959619084346) (lf 5704933443) (lf 5704933443)) (node (lf 2040055) (lf 13960151163) (lf 2040055) (lf 2040055))) (node (node (lf 112710479093893) (lf 116556688949259) (lf 112710479093893) (lf 112710479093893)) (node (lf 11437512784544503578662) (lf 1116998268757737512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696389844703002650) (lf 1035937873914544200) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3383707) (lf 8781397851398063046664) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 105565330604086) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557171377) (lf 918828890439909420) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859779) (lf 138001058430984) (lf 1859779) (lf 1859779)) (node (lf 3391797) (lf 8781343814799604269076) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 774704900767809564) (lf 1335331) (lf 1335331)) (node (lf 12101532535098123517960) (lf 1035951066443415604) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 893035) (lf 1130522264061280282) (lf 893035) (lf 893035)) (node (lf 3162463) (lf 7969759136447480545306) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483101701) (lf 1008892084880637959) (lf 130855843856494) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 1008892086894460956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544308436063486623812) (lf 119853881704506) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153058410315186360) (lf 1130522266879852612) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3288473613) (lf 105563585773596) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 119853881704488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 1035940072937799756) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 6051198665889813790732) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 15435874362) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644342851) (lf 94566456573996) (lf 6644342851) (lf 6644342851)) (node (lf 1892455) (lf 1130491476795719692) (lf 1892455) (lf 1892455)) (node (lf 3211583) (lf 8560027921910960783380) (lf 3211583) (lf 3211583))) (node (node (lf 15235113123) (lf 774704904928591900) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 100064014319670) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324303) (lf 1130500274499485732) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359083) (lf 6494001601647080685604) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 94561892663307) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 94566456066088) (lf 1450033) (lf 1450033)) (node (lf 16577667223) (lf 7822338327135587500096) (lf 16577667223) (lf 16577667223)) (node (lf 2105581) (lf 127557308473448) (lf 2105581) (lf 2105581))) (node (node (lf 14161207443) (lf 13690830888) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 1008900880973856812) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321435) (lf 8486511200076538052698) (lf 15101321435) (lf 15101321435)) (node (lf 3326235) (lf 7010456379322219577356) (lf 3326235) (lf 3326235))) (node (node (lf 8117288054694580748428) (lf 126457259802696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 117111478853827) (lf 116553870164020) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108013067185963174) (lf 1130496974890811412) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3211591) (lf 882806691967041556) (lf 3211591) (lf 3211591))) (node (node (lf 15503646887) (lf 8043600157037493141532) (lf 15503646887) (lf 15503646887)) (node (lf 59928551661581) (lf 918834387998048310) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007735) (lf 1130514568285077542) (lf 1007735) (lf 1007735)) (node (lf 3506547) (lf 936856485638996004) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13422895236) (lf 112155286781963) (lf 13422895236) (lf 13422895236)) (node (lf 3557187603) (lf 1035927976698888232) (lf 3557187603) (lf 3557187603)) (node (lf 15101272277) (lf 9150620994035402981440) (lf 15101272277) (lf 15101272277)) (node (lf 17248821441) (lf 5903651732698609958920) (lf 17248821441) (lf 17248821441))) (node (node (lf 85771907383428) (lf 11543593004) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575607) (lf 8043645201829859950636) (lf 12953575607) (lf 12953575607)) (node (lf 123709890896033) (lf 137998105485324) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309863) (lf 7969786150348663422988) (lf 3309863) (lf 3309863))) (node (node (lf 35736342749213) (lf 14228111444) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027628456416746422278) (lf 1008916274136809524) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16712016073) (lf 1130514567211335702) (lf 16712016073) (lf 16712016073)) (node (lf 3490125) (lf 8781623037976501747732) (lf 3490125) (lf 3490125))) (node (node (lf 58827831861283) (lf 7379562406379015110684) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854107422429315212) (lf 100064014712886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 138001058758704) (lf 2056371) (lf 2056371)) (node (lf 3506557) (lf 882796791127900198) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 868363) (lf 972881985465417790) (lf 548899)) (node (lf 103915460059301) (lf 8043735265026314502172) (lf 103915460059301) (lf 103915460059301)) (node (lf 1745107) (lf 1035940071326974010) (lf 1745107) (lf 1745107)) (node (lf 2023607) (lf 138004280049768) (lf 2023607) (lf 2023607))) (node (node (lf 112160656171140) (lf 119855223881739) (lf 112160656171140) (lf 112160656171140)) (node (lf 101717107957927) (lf 109958276907048) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350219) (lf 8265096220299510841420) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 101164197134344) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 119858981978166) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197695665) (lf 954857687458938924) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906709731) (lf 1130514566271811592) (lf 15906709731) (lf 15906709731)) (node (lf 3522869) (lf 828750302298767380) (lf 3522869) (lf 3522869))) (node (node (lf 6644080675) (lf 900805692213231644) (lf 6644080675) (lf 6644080675)) (node (lf 128107668906181) (lf 126452293746740) (lf 128107668906181) (lf 128107668906181)) (node (lf 892973) (lf 1130493677161185312) (lf 892973) (lf 892973)) (node (lf 3318163) (lf 972862187813519386) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 1116978477548142603) (lf 972891881875374148) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 85770363551772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307530389) (lf 123152416636986) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056315) (lf 16846028870) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 119857237147676) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 123152416636968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 8486484175180238897236) (lf 14832738461) (lf 14832738461)) (node (lf 3227925) (lf 828743704692031500) (lf 3227925) (lf 3227925))) (node (node (lf 1279038238836817932) (lf 109964048269376) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 900819985864507444) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 1130500272888872972) (lf 56631493189671) (lf 56631493189671)) (node (lf 3350935) (lf 7969741118750436147220) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 900805692213329948) (lf 29140078370853) (lf 29140078370853)) (node (lf 99739700883462732043010058) (lf 864791191127326774) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449976881) (lf 137999715713060) (lf 7449976881) (lf 7449976881)) (node (lf 3506539) (lf 8781397866791225835556) (lf 3506539) (lf 3506539)))) (node (node (node (lf 188423) (lf 94566456066059) (lf 188423) (lf 188423)) (node (lf 4362477613) (lf 112155286732840) (lf 4362477613) (lf 4362477613)) (node (lf 122060287918230) (lf 8043735284817523802176) (lf 122060287918230) (lf 122060287918230)) (node (lf 1941693) (lf 1130534363923857512) (lf 1941693) (lf 1941693))) (node (node (lf 1220629) (lf 15435874344) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 7379517379178834346028) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818520) (lf 1117012562409242714) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473693) (lf 6051252709085342334988) (lf 3473693) (lf 3473693))) (node (node (lf 8117414157133615890572) (lf 116561923440716) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14295802051) (lf 136347495383092) (lf 14295802051) (lf 14295802051)) (node (lf 7047274569) (lf 1130514567077117972) (lf 7047274569) (lf 7047274569)) (node (lf 3342663) (lf 999900282278887444) (lf 3342663) (lf 3342663))) (node (node (lf 57727112241189) (lf 9150404801462079504412) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495254455082844172) (lf 954863183674900534) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1007699) (lf 1130531060959739942) (lf 1007699) (lf 1007699)) (node (lf 3424633) (lf 828759099599880230) (lf 3424633) (lf 3424633)))) (node (node (node (lf 221195) (lf 136347495383051) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 109955995090984) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 1116998269160849472) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 6272631650169745866760) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 475188) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 7822320301741961707564) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345375905) (lf 138002266234954) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195179) (lf 972878683977744396) (lf 3195179) (lf 3195179))) (node (node (lf 53328528777233) (lf 136354072559706) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027736546106338197510) (lf 1008918473160097844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030211084331) (lf 1130491477735243802) (lf 61030211084331) (lf 61030211084331)) (node (lf 3473749) (lf 855785094336987158) (lf 3473749) (lf 3473749))) (node (node (lf 10994736881380117200906) (lf 8265006121918684200988) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7449731147) (lf 954868679756480570) (lf 7449731147) (lf 7449731147)) (node (lf 1126035161941164210) (lf 1130514568956166192) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 3408255) (lf 972891879862108198) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 819740897712504839) (lf 1044942878038360132) (lf 1597573)) (node (lf 103915728511141) (lf 954848891365916700) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794259) (lf 981901273039798330) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583256) (lf 1130514569895690302) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 253969) (lf 136347495776267) (lf 253969) (lf 253969)) (node (lf 135802505339063) (lf 1117004865827602472) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956933029675210) (lf 8486484170782192386124) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195149) (lf 114358336667656) (lf 3195149) (lf 3195149))) (node (node (lf 10470252690) (lf 136351656640566) (lf 10470252690) (lf 10470252690)) (node (lf 9445602264933595545776) (lf 9150566939844758159404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906709701) (lf 1130525561388253192) (lf 15906709701) (lf 15906709701)) (node (lf 3522871) (lf 7969714097152671875092) (lf 3522871) (lf 3522871))) (node (node (lf 6644129827) (lf 1035913683047612444) (lf 6644129827) (lf 6644129827)) (node (lf 119311039013001) (lf 864791188308705334) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906480301) (lf 1130507970812559392) (lf 15906480301) (lf 15906480301)) (node (lf 3440993) (lf 828755800662294560) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9463472261) (lf 100059182333959) (lf 127557308317766) (lf 9463472261)) (node (lf 1958065) (lf 94561892663336) (lf 1958065) (lf 1958065)) (node (lf 990910679573217476) (lf 126452293746746) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1007675) (lf 138004682096710) (lf 1007675) (lf 1007675))) (node (node (lf 3422773267) (lf 136349911810076) (lf 3422773267) (lf 3422773267)) (node (lf 136352328261814) (lf 126452293746728) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034719) (lf 8486511196778003169364) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 123158187999296) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 1008906378532012084) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 138002669076492) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506497) (lf 7969759133148945661972) (lf 3506497) (lf 3506497))) (node (node (lf 94569074278532) (lf 1035913683047710748) (lf 94569074278532) (lf 94569074278532)) (node (lf 119860459299010) (lf 7822320307239519846454) (lf 119860459299010) (lf 119860459299010)) (node (lf 1657385143260479536) (lf 1130496976098770982) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3408241) (lf 792723699068698660) (lf 3408241) (lf 3408241)))) (node (node (node (lf 40134925950981) (lf 116553870114827) (lf 40134925950981) (lf 40134925950981)) (node (lf 4362477585) (lf 126450682724392) (lf 4362477585) (lf 4362477585)) (node (lf 135254830104726) (lf 9150539929242110165056) (lf 135254830104726) (lf 135254830104726)) (node (lf 69826975096895) (lf 5682263782215928414216) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 29139004465157) (lf 11543150636) (lf 29139004465157) (lf 29139004465157)) (node (lf 35738356244511) (lf 819749698637578284) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025212113) (lf 1035951068054077536) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211553) (lf 7231844329804901122060) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 13691076684) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 954868679756480564) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273269289) (lf 1130488178931875862) (lf 57731273269289) (lf 57731273269289)) (node (lf 3162443) (lf 7969876226739257507860) (lf 3162443) (lf 3162443))) (node (node (lf 26940786647049) (lf 918820090991296540) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 981884781439172662) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 1130507971483648042) (lf 679987) (lf 679987)) (node (lf 3539321) (lf 882806693175001126) (lf 3539321) (lf 3539321)))) (node (node (node (lf 42333143965709) (lf 1008911876090232839) (lf 42333143965709) (lf 42333143965709)) (node (lf 1387172460461703188) (lf 126450682773544) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136903762026697) (lf 8486457146985404858440) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260675) (lf 8781388844198808289288) (lf 3260675) (lf 3260675))) (node (node (lf 1252017190627065862) (lf 14227767348) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106115691421873) (lf 9150485875051465343020) (lf 106115691421873) (lf 106115691421873)) (node (lf 9445746397716005126304) (lf 1130484879457419272) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326251) (lf 6051225691885624573972) (lf 3326251) (lf 3326251))) (node (node (lf 10625756950164884652048) (lf 136354475212896) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 40136939708425) (lf 1008922871206674484) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 1130500273828397082) (lf 61030076604459) (lf 61030076604459)) (node (lf 3227993) (lf 828750302701420570) (lf 3227993) (lf 3227993))) (node (node (lf 26941055131685) (lf 864776898818342940) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556937) (lf 105560230330426) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 1130525564072607792) (lf 2023543) (lf 2023543)) (node (lf 10469212167) (lf 855785095679164458) (lf 10469212167) (lf 10469212167)))))) (node (node (node (node (node (lf 286725) (lf 475147) (lf 1044936280431722544) (lf 286725)) (node (lf 26941055082509) (lf 8486403079600620503068) (lf 26941055082509) (lf 26941055082509)) (node (lf 15034097864) (lf 981894675969933370) (lf 15034097864) (lf 15034097864)) (node (lf 8523800631) (lf 138001461477438) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017446539126980612) (lf 112158642372619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 981890277923356712) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 1008916274808094792) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 936839991085285384) (lf 3482023) (lf 3482023))) (node (node (lf 32437673631771) (lf 16643981364) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691323553) (lf 8486421102795223040044) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024067) (lf 1130494775062216712) (lf 6913024067) (lf 6913024067)) (node (lf 3244337) (lf 7231817312605183361044) (lf 3244337) (lf 3244337))) (node (node (lf 15033704604) (lf 16643981418) (lf 15033704604) (lf 15033704604)) (node (lf 57729259970569) (lf 119853881704500) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288167125515646877738) (lf 1130514567479771162) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3473755) (lf 8560009910810986151962) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1089541) (lf 918820090991050763) (lf 118761215950936) (lf 1089541)) (node (lf 103915460010125) (lf 8486511165991677591580) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 116556688949306) (lf 1744981) (lf 1744981)) (node (lf 141303956054201) (lf 1130534361105285182) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 9961593097067841011718) (lf 10469408796) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 105015642742935) (lf 1117009263874179112) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 9150593979034708475980) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 5534689831825006821388) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 14227767354) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 9150620983040286703660) (lf 1597507) (lf 1597507)) (node (lf 127558517031076) (lf 1130484879725854732) (lf 127558517031076) (lf 127558517031076)) (node (lf 3506491) (lf 6493992585651732906004) (lf 3506491) (lf 3506491))) (node (node (lf 12013854883) (lf 774704901707366428) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874766045320) (lf 1035927976698921014) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 8523735143) (lf 1130534359092019232) (lf 8523735143) (lf 8523735143)) (node (lf 3408231) (lf 909828290536620064) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074117765) (lf 8456044555) (lf 11074117765) (lf 11074117765)) (node (lf 1958055) (lf 1035922479140667432) (lf 1958055) (lf 1958055)) (node (lf 14564352151) (lf 8265042170506912530496) (lf 14564352151) (lf 14564352151)) (node (lf 2056429) (lf 118761215402072) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 475176) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 864785690750517292) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 1035944470984310868) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 8781316788803793485836) (lf 3244315) (lf 3244315))) (node (node (lf 103914386137229) (lf 112163608428616) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926090784102505085681668) (lf 105557411708980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941351) (lf 1130491477332590612) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227973) (lf 8560081965106489327636) (lf 3227973) (lf 3227973))) (node (node (lf 10847144912192706764806) (lf 7379517370382741323804) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1679437) (lf 8265060179407863906358) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 1130507971215212582) (lf 958563) (lf 958563)) (node (lf 3359091) (lf 114361558663204) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740205152083120300038) (lf 100064014286859) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3691421747) (lf 918834384642424872) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 981890280339488832) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544365527102) (lf 828743704423596040) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10182981046450943836164) (lf 119858310889516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11732417495893935570974) (lf 94565114003500) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 123710025113761) (lf 1117019159881777254) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211559) (lf 7969732107153134878732) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 126458065109076) (lf 6375596055) (lf 6375596055)) (node (lf 14295801989) (lf 1116998268757737524) (lf 14295801989) (lf 14295801989)) (node (lf 16712016103) (lf 1130500273559961622) (lf 16712016103) (lf 16712016103)) (node (lf 3375437) (lf 7969903248337021779988) (lf 3375437) (lf 3375437))) (node (node (lf 10920940892388331913224) (lf 85769020981276) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 121509793800333) (lf 9150593966940080570422) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 1130522265135022122) (lf 2023603) (lf 2023603)) (node (lf 3416479) (lf 999900283486847014) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 14630469643) (lf 1071971072335527984) (lf 548875)) (node (lf 11068532857727317475340) (lf 918820093004709916) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933395) (lf 954875276826345530) (lf 5704933395) (lf 5704933395)) (node (lf 16712130743) (lf 16846028984) (lf 16712130743) (lf 16712130743))) (node (node (lf 112711552835717) (lf 119853881704459) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 105561572507688) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696389844702937114) (lf 109959619362888) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178761) (lf 828759097586614280) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 109963377180726) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115557171361) (lf 8265096202707324796972) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859747) (lf 1130507969201946632) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 6051252713483388846100) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 85765396955164) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013061) (lf 123152416636980) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315742797) (lf 1130525562596212762) (lf 7315742797) (lf 7315742797)) (node (lf 3211615) (lf 7969786158045244817434) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630585349) (lf 1035913683047514119) (lf 1071975470918910040) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 1035913683316555804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486623764) (lf 1117012562409111610) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153058410315055288) (lf 1130525565414785092) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214731785) (lf 109961632350236) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 1117012562409111592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 1117004865827848268) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 6124985642184786214924) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 868410) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1116987274044571692) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 1130493675819008012) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244351) (lf 6494001592850987663380) (lf 3244351) (lf 3244351))) (node (node (lf 8338730055520019054755) (lf 9150359765465805717532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 7822284278442500816950) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438291535) (lf 138001058660388) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391851) (lf 828753601907441700) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 864785690750451719) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 100059182432296) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005335) (lf 8265060184905422045248) (lf 14967005335) (lf 14967005335)) (node (lf 2105565) (lf 138004682899566) (lf 2105565) (lf 2105565))) (node (node (lf 12013756563) (lf 14227767336) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 94565113954348) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15034212570) (lf 1008926170412744794) (lf 15034212570) (lf 15034212570)) (node (lf 3375389) (lf 7231817308207136849932) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615939732) (lf 13422641224) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13490495683) (lf 119852807700532) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365720846502) (lf 1130500273425743892) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227975) (lf 909828289731313684) (lf 3227975) (lf 3227975))) (node (node (lf 126456052375714) (lf 8264961085922410414108) (lf 126456052375714) (lf 126456052375714)) (node (lf 1495254455082893380) (lf 8043735279319965663286) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 974947) (lf 138002669289510) (lf 974947) (lf 974947)) (node (lf 3252619) (lf 8781623046772594769956) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13422895236) (lf 116553870163979) (lf 13422895236) (lf 13422895236)) (node (lf 3959873587) (lf 100062672109608) (lf 3959873587) (lf 3959873587)) (node (lf 14564368585) (lf 1035933475868033088) (lf 14564368585) (lf 14564368585)) (node (lf 141303889002688) (lf 7969687068957837836296) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 954848892909928580) (lf 136350985551916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12886466742) (lf 864785693569187884) (lf 12886466742) (lf 12886466742)) (node (lf 141302345441489) (lf 137999045009434) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326247) (lf 855785093665898508) (lf 3326247) (lf 3326247))) (node (node (lf 53328528793629) (lf 123159932829786) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217785703672605851654) (lf 1035937872303685684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093896) (lf 138002669158422) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375445) (lf 8781695095570539806740) (lf 3375445) (lf 3375445))) (node (node (lf 10994520700901422022666) (lf 7527136358968959959068) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854109071898083468) (lf 1116992771602710582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 1130507971886301232) (lf 1859795) (lf 1859795)) (node (lf 3539325) (lf 7969876236634862157862) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981319) (lf 1044939579503476798) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 8486457122796149047324) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 112157300195386) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 138004682702958) (lf 2039929) (lf 2039929))) (node (node (lf 112161729912964) (lf 123152416636939) (lf 112161729912964) (lf 112161729912964)) (node (lf 101717107957911) (lf 981896874993221672) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 954875278302806092) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 114361558433800) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897477251082) (lf 123157516910646) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197695649) (lf 8265123224305089069100) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638225093) (lf 114358337101832) (lf 15638225093) (lf 15638225093)) (node (lf 3359031) (lf 7010483405318030360596) (lf 3359031) (lf 3359031))) (node (node (lf 2886000675) (lf 918820090991149084) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 136347495776308) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315497005) (lf 1130494776672829472) (lf 7315497005) (lf 7315497005)) (node (lf 3342687) (lf 7969903251635556663322) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483200005) (lf 85770362912779) (lf 1044949475913433156) (lf 2483200005)) (node (lf 1450155) (lf 1116978477951549468) (lf 1450155) (lf 1450155)) (node (lf 117112149942421) (lf 1117015860944044090) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040507) (lf 138003205521478) (lf 1040507) (lf 1040507))) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 123153758814248) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 981901274113589332) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 7010429357724455305228) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305586188) (lf 112163071557696) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 918834384642424884) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780423) (lf 1130507969470382092) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375425) (lf 8560036929110215540756) (lf 3375425) (lf 3375425))) (node (node (lf 10773096719422698307588) (lf 918820090991247388) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291179273090748661770) (lf 9150449851752004452406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449944113) (lf 1130514568150859812) (lf 7449944113) (lf 7449944113)) (node (lf 3539307) (lf 765702101304426532) (lf 3539307) (lf 3539307)))) (node (node (node (lf 319495) (lf 3892740107) (lf 319495) (lf 319495)) (node (lf 35737416572945) (lf 116553870114856) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568621060246) (lf 8265096213702441074752) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1810621) (lf 5460866824533992112136) (lf 1810621) (lf 1810621))) (node (node (lf 29139004465171) (lf 868392) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992669) (lf 7527091331768779194412) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315872) (lf 119855224012890) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490077) (lf 6125039685380314759180) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 119860458373196) (lf 2214846491) (lf 2214846491)) (node (lf 117111747322053) (lf 8456192052) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274537) (lf 138002669142036) (lf 7047274537) (lf 7047274537)) (node (lf 3408201) (lf 1044936278552674324) (lf 3408201) (lf 3408201))) (node (node (lf 26940786663433) (lf 819740902544556060) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 9150539923744552026166) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007667) (lf 1130534359494672422) (lf 1007667) (lf 1007667)) (node (lf 3449251) (lf 936845490656772134) (lf 3449251) (lf 3449251)))) (node (node (node (lf 352267) (lf 8456192011) (lf 352267) (lf 352267)) (node (lf 100067571941522) (lf 116553870164008) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711885001) (lf 8265060189303468556360) (lf 16711885001) (lf 16711885001)) (node (lf 3219847) (lf 6493992579054663139336) (lf 3219847) (lf 3219847))) (node (node (lf 116558702747780) (lf 12885426228) (lf 116558702747780) (lf 116558702747780)) (node (lf 175926223028256) (lf 8265042159511796252716) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397716005191888) (lf 138003608412254) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244331) (lf 1044936278015803404) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293661) (lf 14630764634) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 112157300195380) (lf 1646665) (lf 1646665)) (node (lf 59930565173291) (lf 1130493676758532122) (lf 59930565173291) (lf 59930565173291)) (node (lf 3490133) (lf 1044936278686892054) (lf 3490133) (lf 3490133))) (node (node (lf 11611234467) (lf 8486367050803601473564) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 981890277923356730) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 114361021456432) (lf 991349) (lf 991349)) (node (lf 3441023) (lf 1044949473900167206) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335443) (lf 819740897712504843) (lf 13960151110) (lf 1335443)) (node (lf 97318390243469) (lf 8265123215508996046876) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 1008922871206674490) (lf 1728707) (lf 1728707)) (node (lf 1693419988130267224) (lf 138002669486142) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 647185) (lf 8456585227) (lf 647185) (lf 647185)) (node (lf 101717107859607) (lf 981901273039798312) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 981896876067078220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 972891877848842248) (lf 3244301) (lf 3244301))) (node (node (lf 119857237680274) (lf 12214845494) (lf 119857237680274) (lf 119857237680274)) (node (lf 9445602264933595545760) (lf 1008900881645305900) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906709669) (lf 1130531058946473992) (lf 15906709669) (lf 15906709669)) (node (lf 3359035) (lf 8560009907512451268628) (lf 3359035) (lf 3359035))) (node (node (lf 11208532131) (lf 85769020833820) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035209) (lf 900819985864540214) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 137999447277600) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 828759099197227040) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000343173) (lf 100059182333963) (lf 8781695125257353756746) (lf 10000343173)) (node (lf 1400999) (lf 864785690750451752) (lf 1400999) (lf 1400999)) (node (lf 990910679573217428) (lf 136347495776314) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056411) (lf 138002669584458) (lf 2056411) (lf 2056411))) (node (node (lf 5570256915) (lf 10470015004) (lf 5570256915) (lf 5570256915)) (node (lf 16644513974) (lf 136347495776296) (lf 16644513974) (lf 16644513974)) (node (lf 69825498701903) (lf 1008922871877861460) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 936830095748923404) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186389) (lf 126456722931776) (lf 103914386186389) (lf 103914386186389)) (node (lf 1017928978064244931) (lf 1035927976698888244) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 128108608643239) (lf 1130525561656688652) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522881) (lf 8560054943508725055508) (lf 3522881) (lf 3522881))) (node (node (lf 1368103) (lf 1116978477548339228) (lf 1368103) (lf 1368103)) (node (lf 13691871426) (lf 8265042165009354391606) (lf 13691871426) (lf 13691871426)) (node (lf 202317522370608) (lf 1130500274633703462) (lf 202317522370608) (lf 202317522370608)) (node (lf 3441009) (lf 936845490522554404) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740061023700435124228) (lf 7113965579) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11215908654132547092496) (lf 136347495333928) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777753) (lf 954868682575216704) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 5903624711100845686792) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46731190509573) (lf 105564659515436) (lf 46731190509573) (lf 46731190509573)) (node (lf 69823350956091) (lf 864785690750566444) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025212065) (lf 1117015860944126048) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244321) (lf 936836692818788364) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 136353133035596) (lf 2080595991) (lf 2080595991)) (node (lf 13490495621) (lf 981890277923356724) (lf 13490495621) (lf 13490495621)) (node (lf 8121032777) (lf 1130491477466808342) (lf 8121032777) (lf 8121032777)) (node (lf 3195211) (lf 114359141974036) (lf 3195211) (lf 3195211))) (node (node (lf 57727649128485) (lf 954848888547131420) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323589) (lf 9150566945342316298294) (lf 130306155323589) (lf 130306155323589)) (node (lf 111830139851395718072385586) (lf 1130511270018580522) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3187075) (lf 101166210400294) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42333143932933) (lf 105560230330379) (lf 42333143932933) (lf 42333143932933)) (node (lf 11363716796102272647188) (lf 7114014760) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930377) (lf 954873079279550536) (lf 136904298930377) (lf 136904298930377)) (node (lf 3318163) (lf 6494001586253917896712) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 14630469684) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691421857) (lf 900814491930394668) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397715736690848) (lf 1130485978969063432) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3375405) (lf 6125012668180596998164) (lf 3375405) (lf 3375405))) (node (node (lf 87046201075363972919820304) (lf 15033417824) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57730333745223) (lf 1035944469373550644) (lf 57730333745223) (lf 57730333745223)) (node (lf 58830516477995) (lf 138001058578458) (lf 58830516477995) (lf 58830516477995)) (node (lf 3277145) (lf 7010483408616565243930) (lf 3277145) (lf 3277145))) (node (node (lf 26941055131661) (lf 7527172387765978988572) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159329734856) (lf 1116998268757737530) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523817079) (lf 1044931878425788464) (lf 8523817079) (lf 8523817079)) (node (lf 10469212171) (lf 1044936280029069354) (lf 10469212171) (lf 10469212171)))))) (node (node (node (node (node (lf 548869) (lf 12885426183) (lf 1071957878195994672) (lf 548869)) (node (lf 11068262641749675245580) (lf 900805695837372444) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 1008916274136809530) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 16845832262) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017453136398098442) (lf 116555346771979) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 65425170161703) (lf 1035933474257109032) (lf 65425170161703) (lf 65425170161703)) (node (lf 50033349713947) (lf 1008916276150272072) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 7969741112153366380552) (lf 3514795) (lf 3514795))) (node (node (lf 32437539397651) (lf 1032244) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197744817) (lf 918828889097732140) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913024035) (lf 1130496974085505032) (lf 6913024035) (lf 6913024035)) (node (lf 3309873) (lf 936833394820726804) (lf 3309873) (lf 3309873))) (node (node (lf 15033958561) (lf 1032298) (lf 15033958561) (lf 15033958561)) (node (lf 57730333745161) (lf 1117012562409111604) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176132714901618730) (lf 138002669191194) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3490139) (lf 7969732114849716273178) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 981870486713761799) (lf 122059750834270) (lf 872488965)) (node (lf 130303739076749) (lf 1008892085552283676) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369429) (lf 1008926169741606970) (lf 48933972369429) (lf 48933972369429)) (node (lf 136904835801273) (lf 138001863196740) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1140957193) (lf 100066027552796) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 116556688949288) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853149) (lf 1008918475173527628) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 5682263784414951669772) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 14630469690) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 1035922480751755308) (lf 4765294659) (lf 4765294659)) (node (lf 129757540286628) (lf 1130485979237498892) (lf 129757540286628) (lf 129757540286628)) (node (lf 3522875) (lf 828752501322055700) (lf 3522875) (lf 3522875))) (node (node (lf 15235080355) (lf 7379472334386467536924) (lf 15235080355) (lf 15235080355)) (node (lf 8560262142083443753096) (lf 100062672142390) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438324327) (lf 1130494776941264932) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424615) (lf 972878685319921696) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221601413) (lf 94561490010123) (lf 13221601413) (lf 13221601413)) (node (lf 1958079) (lf 94565113888808) (lf 1958079) (lf 1958079)) (node (lf 16577716441) (lf 9150485886046581620800) (lf 16577716441) (lf 16577716441)) (node (lf 2056413) (lf 118761215451224) (lf 2056413) (lf 2056413))) (node (node (lf 10403111059) (lf 12885426216) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 900814488306352172) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357932668928030) (lf 116556689129556) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277083) (lf 6051225687487578062860) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 116561655005256) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953832472922519257092) (lf 109955995090996) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1108016365787996386) (lf 1130493676355878932) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342661) (lf 8781442893991406600212) (lf 3342661) (lf 3342661))) (node (node (lf 10847144912192639614982) (lf 7527091322972686172188) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 918834386655871030) (lf 42336231399437) (lf 42336231399437)) (node (lf 958547) (lf 1130511269750145062) (lf 958547) (lf 958547)) (node (lf 3391859) (lf 972878685588357156) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122436) (lf 105557411708935) (lf 1122436) (lf 1122436)) (node (lf 3959857203) (lf 954863182198259752) (lf 3959857203) (lf 3959857203)) (node (lf 1549291054346960968) (lf 9150593972437638709312) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 17249018081) (lf 936830095480487944) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108525670547) (lf 123156845821996) (lf 117108525670547) (lf 117108525670547)) (node (lf 11732696719620923932702) (lf 1116987273641410604) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 141302345490593) (lf 136347898544234) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227943) (lf 828753600296828940) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 14227947604) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 105561572507700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257865) (lf 1130507970141470742) (lf 15638257865) (lf 15638257865)) (node (lf 3391821) (lf 972891878654148628) (lf 3391821) (lf 3391821))) (node (node (lf 1400875) (lf 1116978477548388380) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 1008906380545622070) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 1130525563669954602) (lf 2056419) (lf 2056419)) (node (lf 3441021) (lf 1044936279760633894) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 15033171979) (lf 8781695110963702595632) (lf 286739)) (node (lf 97318390292645) (lf 9150503880653881835548) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 981896874993221690) (lf 6107586627) (lf 6107586627)) (node (lf 2023655) (lf 138003608961118) (lf 2023655) (lf 2023655))) (node (node (lf 112711552966797) (lf 1117012562409111563) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512780695877238806) (lf 918844280247222312) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696388194831515674) (lf 1117002667207360584) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211529) (lf 8560081958509419560968) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 112162400469046) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557105825) (lf 954857686116761644) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 1130511267736879112) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 6125039689778361270292) (lf 3473717) (lf 3473717))) (node (node (lf 2885984291) (lf 819740897712603164) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035269) (lf 1117015860944044084) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742765) (lf 1130531060154433562) (lf 7315742765) (lf 7315742765)) (node (lf 3277151) (lf 972878684917268506) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409392645) (lf 85769020735495) (lf 1071984267011932264) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 1035913684658733084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308434414017740820) (lf 119855223881786) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1121531562716496056) (lf 1130534361507938372) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3288473609) (lf 112160655638556) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 119855223881768) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 112158642618444) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 6272559594774731063308) (lf 3178773) (lf 3178773))) (node (node (lf 1279039888305635348) (lf 16643981370) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5570617411) (lf 100059450884148) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616103) (lf 1130494775330652172) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277119) (lf 828753600833699860) (lf 3277119) (lf 3277119))) (node (node (lf 1351717) (lf 819740897712701468) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 8043645207327418089526) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958118) (lf 1130507971080994852) (lf 1958118) (lf 1958118)) (node (lf 3441003) (lf 936839992964333604) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7231862348606289805445) (lf 864785690750451723) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055115281) (lf 3892740136) (lf 26941055115281) (lf 26941055115281)) (node (lf 16577716375) (lf 918839884214009920) (lf 16577716375) (lf 16577716375)) (node (lf 2105533) (lf 1130534362850115672) (lf 2105533) (lf 2105533))) (node (node (lf 14161240211) (lf 14630469672) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1116987273641361452) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 1035947768177016922) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 936833394283855884) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615939724) (lf 136352864600136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111747289283) (lf 123151745237044) (lf 117111747289283) (lf 117111747289283)) (node (lf 1908841) (lf 101165002874900) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 114361558532116) (lf 3260743) (lf 3260743))) (node (node (lf 26940786663461) (lf 8486322014807327686684) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495254455082893324) (lf 8265096208204882935862) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 974931) (lf 1130522264866586662) (lf 974931) (lf 974931)) (node (lf 3375481) (lf 8781695104366632828964) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1638537) (lf 119852807700491) (lf 1638537) (lf 1638537)) (node (lf 3959840803) (lf 1116992771199516712) (lf 3959840803) (lf 3959840803)) (node (lf 16711885013) (lf 1116998268758081600) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 828750301493461000) (lf 3162371) (lf 3162371))) (node (node (lf 116558702747794) (lf 11543756844) (lf 116558702747794) (lf 116558702747794)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 137999716098084) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457321) (lf 101164465569804) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293663) (lf 126458467762266) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027736542807803314182) (lf 109959619084340) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030211084387) (lf 1130525562327777302) (lf 61030211084387) (lf 61030211084387)) (node (lf 3391829) (lf 7969687076654419230742) (lf 3391829) (lf 3391829))) (node (node (lf 10994736873683535806474) (lf 7822284264148849655836) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302214727) (lf 900825483422728250) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 1130511270421233712) (lf 1859763) (lf 1859763)) (node (lf 3359103) (lf 114360349933606) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 1032203) (lf 1071961177267748926) (lf 1204357)) (node (lf 103915460059277) (lf 954848890023739420) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916739) (lf 1117004865827602490) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164312) (lf 1130511271360757822) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 112161730035853) (lf 123153758814219) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015777091751) (lf 1008918473160097832) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 9150539935839179931724) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 1044936277747367944) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 126456051843126) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197630113) (lf 8486484153190006341676) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638225061) (lf 138002669043720) (lf 15638225061) (lf 15638225061)) (node (lf 3408183) (lf 7231844334202947633172) (lf 3408183) (lf 3408183))) (node (node (lf 6644097059) (lf 954848888546983964) (lf 6644097059) (lf 6644097059)) (node (lf 128106595131529) (lf 8456585268) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941709) (lf 1130496975696117792) (lf 1941709) (lf 1941709)) (node (lf 3375457) (lf 972891879056801818) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630683653) (lf 3489988615) (lf 8781695121958818873412) (lf 4630683653)) (node (lf 1450151) (lf 94561490010152) (lf 1450151) (lf 1450151)) (node (lf 121510599237829) (lf 123153758814266) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007723) (lf 138003608223814) (lf 1007723) (lf 1007723))) (node (node (lf 1812111379) (lf 126454307012636) (lf 1812111379) (lf 1812111379)) (node (lf 12886417590) (lf 126450951569448) (lf 12886417590) (lf 12886417590)) (node (lf 53332690034767) (lf 9150566961834990714964) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397525) (lf 116561118134336) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 954863182198259764) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 137998105100300) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 6494019607249497178132) (lf 3408193) (lf 3408193))) (node (node (lf 11611185315) (lf 954848888547082268) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 864791192469504054) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315726385) (lf 138002669273124) (lf 7315726385) (lf 7315726385)) (node (lf 3285391) (lf 7969759141945038684196) (lf 3285391) (lf 3285391)))) (node (node (node (lf 581639) (lf 105557411659787) (lf 581639) (lf 581639)) (node (lf 4362477609) (lf 119852807651368) (lf 4362477609) (lf 4362477609)) (node (lf 135254427451542) (lf 8486457142587358347328) (lf 135254427451542) (lf 135254427451542)) (node (lf 1153058959399813308) (lf 5682227753418909384712) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 46731190509587) (lf 16643981352) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564735) (lf 8264961094718503436332) (lf 1564735) (lf 1564735)) (node (lf 193520556818464) (lf 1117012562812010586) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522845) (lf 828750301761896460) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 123158993305676) (lf 2214846487) (lf 2214846487)) (node (lf 13758963909) (lf 900825483422728244) (lf 13758963909) (lf 13758963909)) (node (lf 66527500755017) (lf 1044916485665652756) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457353) (lf 1071957876316946452) (lf 3457353) (lf 3457353))) (node (node (lf 57727649128487) (lf 864776894657544220) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323595) (lf 954863185017077814) (lf 130306155323595) (lf 130306155323595)) (node (lf 811091) (lf 1130500274902138922) (lf 811091) (lf 811091)) (node (lf 3473785) (lf 8560081975002093977638) (lf 3473785) (lf 3473785)))) (node (node (node (lf 614411) (lf 918839882200645643) (lf 614411) (lf 614411)) (node (lf 29140480991253) (lf 119852807700520) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622493385) (lf 918844282260521032) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227907) (lf 828752500516749320) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 13422362676) (lf 1237015) (lf 1237015)) (node (lf 175926222913568) (lf 8486403088396713525292) (lf 175926222913568) (lf 175926222913568)) (node (lf 8302034753247350751392) (lf 138004682154094) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260715) (lf 8781695091172493295628) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293649) (lf 126458870415456) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166964805) (lf 1117004865827602484) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930564976683) (lf 1130494776270176282) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539285) (lf 6051252716781923729434) (lf 3539285) (lf 3539285))) (node (node (lf 11544125602) (lf 864776897476165660) (lf 11544125602) (lf 11544125602)) (node (lf 7449731143) (lf 1008911876090232890) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 138002669371440) (lf 958549) (lf 958549)) (node (lf 3506559) (lf 8781695105466144456742) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597587) (lf 85765799510027) (lf 127555697705030) (lf 1597587)) (node (lf 130304007577765) (lf 981870487788011548) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 1035944469373550650) (lf 1728659) (lf 1728659)) (node (lf 141303956300009) (lf 1130522266477199422) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 253963) (lf 136347898544139) (lf 253963) (lf 253963)) (node (lf 135802102669479) (lf 1008922871206674472) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224362949183415074970) (lf 9150566957436944203852) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260685) (lf 1044949471886901256) (lf 3260685) (lf 3260685))) (node (node (lf 14631010459) (lf 12885426234) (lf 14631010459) (lf 14631010459)) (node (lf 9445602264933595480224) (lf 9150593961442522431532) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15637979301) (lf 1130534357481406472) (lf 15637979301) (lf 15637979301)) (node (lf 3391803) (lf 8781370836397368541204) (lf 3391803) (lf 3391803))) (node (node (lf 11476967587) (lf 1116978477548240924) (lf 11476967587) (lf 11476967587)) (node (lf 128107668906121) (lf 954863182198292534) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960551) (lf 1130514567882424352) (lf 7449960551) (lf 7449960551)) (node (lf 3514795) (lf 855785095008075808) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 105557411561483) (lf 1044953874765250648) (lf 11074084997)) (node (lf 1564843) (lf 900814488306286632) (lf 1564843) (lf 1564843)) (node (lf 972894631594852500) (lf 8456585274) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1007725) (lf 1130522267282505802) (lf 1007725) (lf 1007725))) (node (node (lf 10134659219) (lf 11543085096) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 8456585256) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451407) (lf 9150593983432754987092) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 7969660049559096819724) (lf 3326231) (lf 3326231))) (node (node (lf 88521223348365) (lf 12885770304) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 100062672109620) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1130534357749841932) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 828759098391920660) (lf 3547567) (lf 3547567))) (node (node (lf 56628540153895) (lf 85770363109404) (lf 56628540153895) (lf 56628540153895)) (node (lf 14631403723) (lf 9150485880549023481910) (lf 14631403723) (lf 14631403723)) (node (lf 202317522337840) (lf 101166210785318) (lf 202317522337840) (lf 202317522337840)) (node (lf 3457393) (lf 7969786163542802956324) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205138888510980100) (lf 136347495333899) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460909) (lf 8456142888) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332425) (lf 8265123235300205346880) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902529118) (lf 6051198663690790535176) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 46732801187861) (lf 109962706092076) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956087) (lf 900814488306401324) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025179345) (lf 123153758896224) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277089) (lf 7969714092754625363980) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 13691240524) (lf 4228112411) (lf 4228112411)) (node (lf 14295867589) (lf 1008911876090232884) (lf 14295867589) (lf 14295867589)) (node (lf 8121032745) (lf 1130493676490096662) (lf 8121032745) (lf 8121032745)) (node (lf 3244363) (lf 972858889278636052) (lf 3244363) (lf 3244363))) (node (node (lf 57727112224777) (lf 981870486714007580) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724033677) (lf 981884782781349942) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056439) (lf 138000118366250) (lf 2056439) (lf 2056439)) (node (lf 3219847) (lf 909828290939273254) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42334217805837) (lf 105561572507659) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716796102272647188) (lf 136347495383080) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1117015867454554312) (lf 954873080621727816) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3350935) (lf 828753600028393480) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 15033172020) (lf 12282159251) (lf 12282159251)) (node (lf 106115691389105) (lf 7822338316140471222316) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746396616225063072) (lf 1130488177992351752) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3457325) (lf 6493947549655459119124) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207516225552) (lf 15435907174) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166964745) (lf 1117009263874179124) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609034) (lf 1130507970409906202) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359067) (lf 7231844337501482516506) (lf 3359067) (lf 3359067))) (node (node (lf 59926672416811) (lf 7822320292945868685340) (lf 59926672416811) (lf 59926672416811)) (node (lf 123159329734856) (lf 105561572507706) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121147495) (lf 1130534360165761072) (lf 8121147495) (lf 8121147495)) (node (lf 327691) (lf 1071957877793341482) (lf 327691) (lf 327691)))))) (node (node (node (node (node (lf 155659) (lf 12885426187) (lf 8560145030894435418160) (lf 155659)) (node (lf 11068532859376786292772) (lf 7822338307344378200092) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 1035937872303685690) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 13960151157) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293049477) (lf 1117009263874179083) (lf 95118293049477) (lf 95118293049477)) (node (lf 65425170161687) (lf 105560230330408) (lf 65425170161687) (lf 65425170161687)) (node (lf 12765696389844703002698) (lf 1035937872572366920) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3547567) (lf 8560036922513145774088) (lf 3547567) (lf 3547567))) (node (node (lf 50029725442067) (lf 12214288438) (lf 50029725442067) (lf 50029725442067)) (node (lf 141300197744801) (lf 9150503889449974857772) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892579) (lf 1130500272620437512) (lf 1892579) (lf 1892579)) (node (lf 3375413) (lf 7969687075554907602964) (lf 3375413) (lf 3375413))) (node (node (lf 123158188531868) (lf 16644030584) (lf 123158188531868) (lf 123158188531868)) (node (lf 12101532535098123534404) (lf 119855223881780) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1941613) (lf 972862189759823898) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 828753601236353050) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409359877) (lf 981870486713761803) (lf 127557308973160) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 9150593952646429409308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972254741) (lf 1035947767908483130) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315186392) (lf 138002669535300) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2214731789) (lf 10469457948) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 1008926169741606952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 1035940071595622476) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 5903624713299868942348) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 15033172026) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 1116987273641803820) (lf 5033730115) (lf 5033730115)) (node (lf 129757942939812) (lf 1130488178260787212) (lf 129757942939812) (lf 129757942939812)) (node (lf 3162431) (lf 7969732111551181389844) (lf 3162431) (lf 3162431))) (node (node (lf 12013887651) (lf 7527046286976412385308) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1116992771199549494) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 1130496975964553252) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457383) (lf 8560262115688654241824) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 94561892663303) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176731369638) (lf 1116987273641295912) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14967054487) (lf 900825487046672448) (lf 14967054487) (lf 14967054487)) (node (lf 2056381) (lf 138003609157726) (lf 2056381) (lf 2056381))) (node (node (lf 12013723795) (lf 13422362664) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 918828887084269612) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913288357382577569822) (lf 1117009264277127252) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293467) (lf 6125012663782550487052) (lf 3293467) (lf 3293467))) (node (node (lf 6936696433977169445004) (lf 123158724870216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953868501719538221060) (lf 112155286782004) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266394278) (lf 1130494775867523092) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 855785094202769428) (lf 3162439) (lf 3162439))) (node (node (lf 127005875298467) (lf 7822239228152575868956) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928551710733) (lf 9150503894947532996662) (lf 59928551710733) (lf 59928551710733)) (node (lf 958515) (lf 137999849930790) (lf 958515) (lf 958515)) (node (lf 3424627) (lf 1044936279626416164) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13422895236) (lf 105557411708939) (lf 13422895236) (lf 13422895236)) (node (lf 3557187619) (lf 1008906378532012072) (lf 3557187619) (lf 3557187619)) (node (lf 1549304248486494280) (lf 1035933474525855808) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 17249018049) (lf 8559955857719852957704) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108525670533) (lf 126455380754476) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732696719070832541726) (lf 94566456180780) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 123709890961617) (lf 137997837049864) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260711) (lf 7969759128750899150860) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 918844280247222324) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915977) (lf 137998776188950) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457357) (lf 1044949472692207636) (lf 3457357) (lf 3457357))) (node (node (lf 58827831877675) (lf 85770363158556) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 1035927978309894198) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 1130534359763107882) (lf 2056403) (lf 2056403)) (node (lf 3473789) (lf 1071957877524906022) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 15435874315) (lf 114361961480254) (lf 548883)) (node (lf 97318390292621) (lf 918820094346887196) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 1008918473160097850) (lf 6107586579) (lf 6107586579)) (node (lf 16577781943) (lf 127555697860712) (lf 16577781943) (lf 16577781943))) (node (node (lf 94568470126724) (lf 119855223881735) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015777091763) (lf 954873077803057192) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825607806998102042) (lf 8043735291414593568844) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227913) (lf 8781442887394336833544) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 116560447045686) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288670369) (lf 9150539918246993887276) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 137997836664840) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 6493974571253223391252) (lf 3506485) (lf 3506485))) (node (node (lf 3422855203) (lf 85765799608348) (lf 3422855203) (lf 3422855203)) (node (lf 114912455598217) (lf 123153758814260) (lf 114912455598217) (lf 114912455598217)) (node (lf 893005) (lf 1130534358689366042) (lf 893005) (lf 893005)) (node (lf 3293535) (lf 1044936278955327514) (lf 3293535) (lf 3293535)))) (node (node (node (lf 2483134469) (lf 85769020735499) (lf 114362363199556) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 1116978477548781596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308436063486509076) (lf 1035951066443415610) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1153058409375531192) (lf 138002265882694) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 3288604689) (lf 116558702215196) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 1035951066443415592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 1117004866230616140) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 6493920523659648335884) (lf 3195157) (lf 3195157))) (node (node (lf 1279039888305635340) (lf 1032250) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 6644392003) (lf 864791188308672564) (lf 6644392003) (lf 6644392003)) (node (lf 57731273252903) (lf 1130496974353940492) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309887) (lf 747678906701889556) (lf 3309887) (lf 3309887))) (node (node (lf 29139809902627) (lf 85765799706652) (lf 29139809902627) (lf 29139809902627)) (node (lf 58829979607107) (lf 8265006136212335362102) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449976937) (lf 1130511269615927332) (lf 7449976937) (lf 7449976937)) (node (lf 3457387) (lf 8560036937906308562980) (lf 3457387) (lf 3457387)))) (node (node (node (lf 73735) (lf 1116987273641295883) (lf 73735) (lf 73735)) (node (lf 3288703017) (lf 109955995041832) (lf 3288703017) (lf 3288703017)) (node (lf 135254830153938) (lf 9150503900445091135552) (lf 135254830153938) (lf 135254830153938)) (node (lf 1941725) (lf 1130534363252768862) (lf 1941725) (lf 1941725))) (node (node (lf 7748434236364146507923) (lf 15033172008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 94566456131628) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 1035947769519194202) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440925) (lf 7969687071156861091852) (lf 3440925) (lf 3440925))) (node (node (lf 8117414155484147122316) (lf 13422805064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13758931139) (lf 7114014772) (lf 13758931139) (lf 13758931139)) (node (lf 8121032807) (lf 1130507970007253012) (lf 8121032807) (lf 8121032807)) (node (lf 3293511) (lf 972878684514615316) (lf 3293511) (lf 3293511))) (node (node (lf 22542605918217) (lf 819740901202378780) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124496039062568972) (lf 8486457137089800208438) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974899) (lf 1130525563401519142) (lf 974899) (lf 974899)) (node (lf 3408249) (lf 828755801064947750) (lf 3408249) (lf 3408249)))) (node (node (node (lf 106507) (lf 7114014731) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 100064014286888) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 105561572851776) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 6125057697579801018376) (lf 3187075) (lf 3187075))) (node (node (lf 116558232961156) (lf 12214255668) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356162593) (lf 7527172396562072010796) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345441441) (lf 138001460928574) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162411) (lf 114361558466572) (lf 3162411) (lf 3162411))) (node (node (lf 35736342732817) (lf 14630600794) (lf 35736342732817) (lf 35736342732817)) (node (lf 12027736546106405347334) (lf 981896874993221684) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030211084363) (lf 1130534358420930582) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424597) (lf 828753600967917590) (lf 3424597) (lf 3424597))) (node (node (lf 10994736881380184383498) (lf 8043645193033766928412) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 6375989323) (lf 918839882200645690) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 138000521019440) (lf 1728691) (lf 1728691)) (node (lf 3383707) (lf 972868784883286054) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 774704900767711243) (lf 114362364133444) (lf 1335429)) (node (lf 130303739125901) (lf 9150539909450900865052) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 112158642372666) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 138001460543550) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 918828892453707908) (lf 126452293746699) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015777091735) (lf 112157300195368) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 954875279644983372) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 936856483759947784) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 12214681654) (lf 120407060603027) (lf 120407060603027)) (node (lf 7121298999747529801888) (lf 981879283881033772) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15235326117) (lf 1130522262853320712) (lf 15235326117) (lf 15235326117)) (node (lf 3424567) (lf 936836693355659284) (lf 3424567) (lf 3424567))) (node (node (lf 3422904355) (lf 1008892084880736284) (lf 3422904355) (lf 3422904355)) (node (lf 128107668971721) (lf 136347898544180) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941677) (lf 1130500274231050272) (lf 1941677) (lf 1941677)) (node (lf 3408225) (lf 828753601639006240) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 3489988619) (lf 118761215164486) (lf 4630814725)) (node (lf 1564849) (lf 819749693805658152) (lf 1564849) (lf 1564849)) (node (lf 119311307415701) (lf 126450951569466) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007707) (lf 138004279394374) (lf 1007707) (lf 1007707))) (node (node (lf 1812127763) (lf 10469851164) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 1117019159478976552) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 981901275455766612) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 666609715362562060) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397517) (lf 119859653066816) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 981884780365135924) (lf 14161633475) (lf 14161633475)) (node (lf 65427854647335) (lf 1130514566540247052) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440961) (lf 828755799856988180) (lf 3440961) (lf 3440961))) (node (node (lf 11611185285) (lf 981870486713958428) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 7527172402059630149686) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317522370664) (lf 1130534359360454692) (lf 202317522370664) (lf 202317522370664)) (node (lf 3375473) (lf 828759099465662500) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122313) (lf 112155286732811) (lf 1122313) (lf 1122313)) (node (lf 3288670225) (lf 123151745187880) (lf 3288670225) (lf 3288670225)) (node (lf 135254830153878) (lf 954868681233039424) (lf 135254830153878) (lf 135254830153878)) (node (lf 69826975227967) (lf 5903588682303826657288) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 46732801122323) (lf 1032232) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356244535) (lf 819749697295401004) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556769312) (lf 1035951066711900256) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178785) (lf 7010483400919983849484) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 126457528238156) (lf 4228128799) (lf 4228128799)) (node (lf 14295834821) (lf 918839882200645684) (lf 14295834821) (lf 14295834821)) (node (lf 66527500754985) (lf 1130534358286712852) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490121) (lf 936856484565254164) (lf 3490121) (lf 3490121))) (node (node (lf 57727112241161) (lf 900805692213379100) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 8265123229802647207990) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 138001058709546) (lf 811059) (lf 811059)) (node (lf 3506553) (lf 855785095410728998) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1155085) (lf 981890277923356683) (lf 1155085) (lf 1155085)) (node (lf 1387172460461703204) (lf 123151745237032) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136904298930389) (lf 918844283602698312) (lf 136904298930389) (lf 136904298930389)) (node (lf 3252619) (lf 8560027915313891016712) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856606773254) (lf 13690830900) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691421881) (lf 900814490588217388) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746397716005191840) (lf 1130480481410842632) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309867) (lf 828744804740546580) (lf 3309867) (lf 3309867))) (node (node (lf 10625612834976808796176) (lf 15033253984) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259987013) (lf 112158642372660) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076801099) (lf 1130496975293464602) (lf 61030076801099) (lf 61030076801099)) (node (lf 3178841) (lf 6125039693076896153626) (lf 3178841) (lf 3178841))) (node (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1035933474257109050) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 1130522265537675312) (lf 958517) (lf 958517)) (node (lf 3539327) (lf 7969786166841337839658) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597603) (lf 864776894657298439) (lf 130854232637510) (lf 1597603)) (node (lf 103915728511117) (lf 9150566931048665137180) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 116555346772026) (lf 14698569923) (lf 14698569923)) (node (lf 136905775456473) (lf 1130525565012131902) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 647179) (lf 10469310492) (lf 647179) (lf 647179)) (node (lf 105015642841239) (lf 1035944469373550632) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305051) (lf 981896877409255500) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 8781623031379431981064) (lf 3293453) (lf 3293453))) (node (node (lf 119857237680274) (lf 13422362682) (lf 119857237680274) (lf 119857237680274)) (node (lf 9445602264933327044768) (lf 1008900882987483180) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 129757943185604) (lf 666609718516678668) (lf 129757943185604) (lf 129757943185604)) (node (lf 3440955) (lf 6125057704176870785044) (lf 3440955) (lf 3440955))) (node (node (lf 12013838499) (lf 85770363011100) (lf 12013838499) (lf 12013838499)) (node (lf 972891882211803272) (lf 981884780365168694) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8523735147) (lf 138002669240352) (lf 8523735147) (lf 8523735147)) (node (lf 3539297) (lf 882806692772347936) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221568645) (lf 112155286634507) (lf 1071975472529522776) (lf 13221568645)) (node (lf 1958059) (lf 918828887084204072) (lf 1958059) (lf 1958059)) (node (lf 990909030104334484) (lf 136347898544186) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 208915397509228) (lf 1130525565817438282) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10403094675) (lf 426024) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 136347898544168) (lf 16644571321) (lf 16644571321)) (node (lf 69825364451359) (lf 1008922873220038740) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162395) (lf 8191020978444014092300) (lf 3162395) (lf 3162395))) (node (node (lf 103914654638221) (lf 136352327729216) (lf 103914654638221) (lf 103914654638221)) (node (lf 46734143692867) (lf 1116992771199516724) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805324288167) (lf 1130485979774369812) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178821) (lf 7010555462912068419604) (lf 3178821) (lf 3178821))) (node (node (lf 10846928731713944436742) (lf 819740897981153308) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 119860459299010) (lf 7822338321638029361206) (lf 119860459299010) (lf 119860459299010)) (node (lf 202317388120112) (lf 101166210834470) (lf 202317388120112) (lf 202317388120112)) (node (lf 3482023) (lf 8560081973902582349860) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760605864921497911300) (lf 8456142859) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12886352044) (lf 100059450884136) (lf 12886352044) (lf 12886352044)) (node (lf 66526963769429) (lf 981890278997311552) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529086) (lf 6124985639985762959368) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 46732801122309) (lf 112161729380396) (lf 46732801122309) (lf 46732801122309)) (node (lf 69823216705591) (lf 918828887084318764) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 1117015861346893920) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178789) (lf 6493992581253686394892) (lf 3178789) (lf 3178789))) (node (node (lf 6375596059) (lf 119860995244116) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 1035933474257109044) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047028777) (lf 1130494776001740822) (lf 7047028777) (lf 7047028777)) (node (lf 3293515) (lf 1044916484390305812) (lf 3293515) (lf 3293515))) (node (node (lf 57727649128457) (lf 1008892084880883740) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510062301325) (lf 8486511180285328752694) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 1130514568553513002) (lf 2023651) (lf 2023651)) (node (lf 3375485) (lf 114361558679590) (lf 3375485) (lf 3375485)))) (node (node (node (lf 80999653353768227677749252) (lf 112157300195339) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387172460461588500) (lf 8456192040) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 8265123239698251857992) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 7231871349203642138632) (lf 3416479) (lf 3416479))) (node (node (lf 12215050386) (lf 15435874356) (lf 12215050386) (lf 12215050386)) (node (lf 106115691389089) (lf 8043699245025388494892) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 1130491476527284232) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 828747003763834900) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454621) (lf 136354877866086) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259986953) (lf 116556688949300) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609002) (lf 1130511268944838682) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391835) (lf 936836693758312474) (lf 3391835) (lf 3391835))) (node (node (lf 24741897609229) (lf 8043681221830785957916) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027423944) (lf 918844280247222330) (lf 14027423944) (lf 14027423944)) (node (lf 8121147447) (lf 104465953628222) (lf 8121147447) (lf 8121147447)) (node (lf 11543085067) (lf 114361558761520) (lf 11543085067) (lf 11543085067)))))))
set_option maxRecDepth 524288 in
private def p37207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44760f38a7f0b4a29e2889ca451492169452150eb85fa0a541754e13846e43821c9c393046e37f21c9ce130726191c321824921c308f411450d180a6028c86c86a505da19dc17586e5050206fa709c241222643ac09191231b1e44dc1c982131bce384c8688da305fe43bc6b7815b21c1434689b8393043637f489d8d1d015a084c6f38dd30326014c88990eb0246448c6c78043012201cc0fb90d105d60bb412d86ff1c9619bc1ee83d70cda1bbc7168e4103d600ac19381050025442688486e0a22744dc1c9821b1bfa010c1208dd303a6444a881c15b01ed440612082aca1d7440414091370726086c6fe913b1a3a02b402790eb1b46084c6f391030302090409e8dd31aae074c8748027223a1b82881d0eb2205444609b9122a20343ac6d1910105d543ae875913b1a3943ae89b83930426379c1208dd30326086c6fe807321a20bac17690eaa1a344dc1c9821b1bfa074c1098de703260a0488890d0a277445489b51398fb61b8289bc393226b08dc89851338fba1b02898c6470c8608f4116512f87ae392a896c7db0e8d44ae3ee86a287270e4c70951298dae05e2893c0af02ee449605190d30dad448e31d811ca243191c32082eb223f08dc190511d8cde1a2c02d511b81461a9488cc6770d6e03e288ac04300c90e4e1c9823d1bce01cc12082371ba637f40c981f903f636dc69e8043011e048c88a82eb05da0bfc6d190eb2225445e05e80fea1d7074c05790eb00a605dc36b86db0cde19dc35086e10d1e028c0e0806306ce38e288ac23d1bce0e4c11b8dfd03f236dc0fd8d3d0482374c0c98281052e44546b7511180a606fc370866f0d1602b487591110002016a88ac0430372006c86a8d8f02b602dc888911380ca3472888c05303a603dc0df910f8d721ed4373510d81ee016c885c6b322131f6c34551078db244163ee86aea207368c880c2ff1c2543fe1eb83bca1c343fc05880b721c143fe02882eb0502090407d8dd30d76064c0df90fd8cf61ba287dc03900c943e63f890f78fc61eaa87ac29701fd43ce37480a30cf61aa2878c63b21cd43be14b90ed85fe0baa875c63b02a605546c790e71add43a60c981bea1a343446b750e7818a048286cc25b01461bfc869c7db0d41433e020808e96470fcc71c4393872633d431885e50bba0b5412082371ba637f45918a471492413c2a685470a9e290a591c1d31a3a2bd6583806487270e4c1758af50ac62c8c00b8b07039634746e98e1305fa37f40e988bc96472bd42b4839305d62c8c70982fd037237f40cd88bd00d6374c0e98d1c96470bac6db8e1305fa37f445e81d900d6347257ac39305d6190c32085e50bba148428f8e510c52012c17e81b91bfa066c6e9854703aa290c2978e388727190c2f290cf15ea3474583806b073a0e4c28f4af595ea19042ee8b231ca218a414a8dd303ae22f2591caf5219e189470947bd8b721a0e34187bc95eb2bd4475854d219e116c31882d5160623b2583c6430bca00f401f8524960717ec32f904d0c292bd65838b231ca2190c2f2851f0bba153c2a2863b15ea2c8458a8355069643645814b238ab63942583c5e50c86147c72885dd160e2be452385591646434c2a34b078c762c64593835506962c1a872c019003e06e2871c03f20c9438686a8d8ea1bf180486ec65f21b71fb434487df8fbe18fa583cb0721b30efc1d58e40a19f434486750d78c8a179c1ab8438a1ab18ec090504f8bf6413a869c2951c25434614b8e12a19f179c2ee8454a133118c2ad9098a19b0d4c38cc4ad08711a1e3438718a15f42bc38d41a588da18aa0d1c1a3034a17c2342c6850fad432e2fe85550c294326084812ca18f17ec85950c58f9e430e3f187088d031f44340873705e142d631f84d5216a1f82860c60b0cce0acc31550bf8342008285ec6890e6542ee3018660a1730bcc14587330e271fbc38950b789a21db485ac7e30f2d42ce31986608e171c2c17986810e6d42c63f690af8fde1c1a847c27920f718fc83d870a8cff19fc3f0908ea15b17cc30c50ab84c606f414447c78f8e176a3b7c7d30edd42a63c2879d0e45429e3b5877d8fde1df2852c17f09f9428e340871705154286367909f8fa61c2a84ec2d10ca9426e319865d0b6e1fb43f787b6a133185484bc4d10f331f443e98798a12b147c849c64f0871424630182dd0511423e2c7863ea11b005400e8364a11703040745089817a03a2843ce9b1d3a0dec74c50858fb61bfa841c6090c591c9e3ed8726a1030b3c32a507f8e9a41f63da86b8a0f71f4c3f241a1833e06842f850798c12189a83bc39900cd41d6333862ea0e70e4c033507188fe419c83447898fb61e22837c0bd01d541b625483eaa0d70e6c0344395872a01a222bc4570bc21142278c4f109d21952270c4e109b21952834cd110906346226dc181030619a426d8654a0c70cc4831506789c6132a832c38f00cd418e1e983b8a0c318fc17887e10fc61cd282fc4b105a6195282ec4870c7e1df482dc7ef0fbd416631f86fd0f7e1f9a82bc5e70b3241562548654891f18dc25e848f07e21972829c63707561232828c5f30bf618cc2a4854b0a9a166c827c6170cbe41363e6904b8fde1fb208dc0cd023541262f9856108c6186a823c5f30bfe186220bc415082e0082822c59104a216fa821c63904d60b5c16350418b1e0f2a30ac5f30c29) (ReplayFast.packedGroup 6 0xe4c59281bb21a2435400d80150372470469550d1a33a35640a98d5a83770e4c04f8b25037617942ee90f121de054c8688cfea1df06ec2f285dd19fa43460e9854b222536be6ca815302aa35dc8788d60964b027c04e8099072608f48778b25228634140e9919e964b15e459281d31a57167c5244b258c7633ec688815b078233f400e90d4813f092404f4ab981ee02dc0598d40956b07b4339c0a322561bc2337c7db0ddd027e1c9882d1aa2014c12085e50bba027c0578673156a2ae403a80a30d4219bc34b854b164a008c01c803d007e44c411e9071222607346958daf078a020a838d1bf233634ba592c0650ce52ae6339882d0c762ae471d83c10032019255cc2410bba17942a583930c7601940368019007200f41cd91311c6e2c941e091b0956b18ec2f385dd07ee0fd471a8e310996262626e84548cef0fd48d491488ce7027c1c9882d0cee19cc1fa8d0e8ce70e4c416809f0cee02bc0298241047a341403980a30b561a8c33986f11312093c2f285dd1a1e14d42a58b249313064c03981f7226207b42bc8d1122c6345233bc1d30ffa19dc46b85a911a519de0e980af00a6028c35086a50cde19dc34586e500b6235c46980030b4a07022d5c05301461a9433b86e50326459c8688529223a44da04fc82d072609042f285dd1312027c67f81d30a96366c29a8ab50b3e2ae204fc9891aa218ec17f823d05d606041408123013e4564898808d22220ef42d5915b015a45146828cfd20e215e462f82531551456e8a391c48b57451c6c18d691a2202dc05680fa813f18ec04d809f07e20fdc1fa915b1a1e16ac3378697235a472671d90671c7d46b631d83bd23520f0c0128080a2b30bfc1758281047a014c31d9159078246b400e90d5228e028c35286770dca47240e98d051a1e064c29a81c4a393014c87481c30a6a37728acc2ff05d60a0411e805322b234446ef80ad03a601cc051914d21d146863e586e4a2b30bfc1758281047a35440298075239244448ac8579234247168e281d319f633f48d1c0b701f5468631d80ad228a33f48388aa9049a2c5a8accd6122b246848d151c980ea014c8e380a30d461a9433986770de21adc37291cb1ac245648e451cb80ea014c0c990e90af2074c0f681fb19ed472607b8d60a38f02b40548cf6a36346c46d951c5a28e014c05186a50cee1b948748d6122b2468c6ef51c39492167c52251c1839a074c68051bf840607ec6d3498993120bfc0c08065236f45d46c8c01521a9262603286470c8a005401c803d007643548988d29029a36446a18d710252080c0e689889aa30a5c87782eb05da08f46a880af0152469c87d8d289aa343c48a386470c8a35446bb8d9501fe005405e80651a92052c682812503a6227a8d5c6db0d1f1f2c3474d519aa243c431d80ff002a007403283c119fa360c0e9857911a5354687886470c8a18ec07f8015003a02f403283c1029616ac337868b0dae46ac67c8d5103a615e453d8aa90212266a8d5d19719fe04940bb45ab80a61a8437080a307ea343c0e991670b4e16ac55e519780a6074c8cb482d872609048db91bf23560a5c87782eb05da08f46dc80ff21e235d46c981532372191c322863b003a02f41e08d47029637240928579105a287405184830d42373c33784cb0dae13340bd51ab848246fc8db863b1abe46ac0aa81631b26373c8338dcaa37f01cc11e8db8a35709046af8051072646e405186a50cee1adc8d591bd80a203e28ddc5791b9146e61fa8dc681f7014407d51b7815a02a468190fb1a5946ae05880b7235546d613b90af059146ce3f7871a9c6f14b429a8e36a36307e411e8ddea35f13b40c251ad815a02a48a2916319ed46ae86a8d74a35318ec1de8d3507ae38c28d3c0af015a33fa8d2c5f704ee431430b51a380ea450c07d51a1847a02bc05680a91b2a37846828d2f05fe00e4033809307f206128cfc23d21aa02fc6a491230246014c17f911105d634bc140802d00fe1a5c33786e1038616742d18b28a33b05540ad8d70a33707e469551998076019a8cbc02700b546566e485351c5d1c063808082a3271f7434c51919b96458c696518f9aea14d46c0505b8bb618fc82d87c2a31b436c330518b8be6436c86346898d121fb48595071a0e233fa8c4c59d19a5461e021808ea30b01cc029819322ce07b437191838fba1bc28a6d14d0dc946060bf8320a2ff014c8b34b25964a2c828bec153024e45ee051808122f31a843ed8696a2ef30e42cf8c36a2eb191c32280390076053a592c59f164945261f883f51c5d19f63a880a30cfa1aaa33dc6e10dd219bc33d868b0e9e45228b9c67722e31a94051516f81461a84352866f0cee1a2c3a59149a292017a8b6c7cb0e9545ae37487910e9d45a602980551b8d38366d090ef1c19459e0c981c0a2cb37bc8b0c53522c1458e31d90fea2c30cac1b8515fa222365a8aec3f51bdd456e31d83f71bc2419c6f25159816202dc86a8d76a2af016c00080f6a2ab00f48354d4580ca00ec01e8d448e031a643ee8700a2a700ec03251518f961ada8a7c59f11ad45363e586a481f7028c35286770d6e03ea382c67b0e09452e0ad815f1ad94526002836aa28f01c40398d76a28b02b468a51439aee056c6b05141827a433a89fc7db0d6544f602d90d38146434c345513b8f6a1b126f4cde903b2342289bc5a31579)) (q (ReplayFast.packedGroup 6 0x9f417087d104012e4e67780a28fa343c432385e90bba190c88891350fa11c6e2f9871a96c3435405f815085c32d841708dab05c22d84100827d2362369c48088e9233a47c25b0c27d1b22467c0dc47d1856208ec11a822c85c309f446981ad05c208048888b8b172a06c459442e185c20802330c2db05e10b8646981dd05c217cc38d87d10fa61cdc0ec81ad04fa43c42a3805702ce33ac8888b8b236219840d882f516c246741878dd48cc309f40d69111171623a2170c8d303b206b413e90f10a8e015c318820102ce4444675866103622e2c5948ae3164e0b841598aea9717191c321871d846208cc117466184fa43c42a38631172a2e4c5a78b8b05662d8417a82db0e6a1cec3f1873d0e3a1fdc16485cf0cc133ae2f485dd055608dc6f442e185b609940dd82c903b242f2100c54705c233ac15982ed009e015c13e90f10502234c31d85e90bba18c408e90d5024602c405f898512562044480898304ca473c8ea8d4323de03dc10091a7210a365a8f7c16302c2431c16491e38fe21c263f1871c8403009c13285f7009e1acc35c87db0f6a1a2c37a805d0ac21c6c3e787e30fc21c2438e863f04ee0b3410081af03d9475602780ab02aa05dc07b91510db5473e1708ceb04fa240449590f111a6191c3188641239e358c18e81d905aa06ea8e7c27d21e2151c2f485dd210b0bf411a82b09af71ed437a4ceb85c2191c32083210bd2177413e90f10a8e08dc15546198ac618a2170c8d323e624f417082f103b247c448042e18c7625bc495898504fa43c432286310c821cd439b873b0fc61f4c39e871d0fa21fdc16485c70b9e198425991e3096e260c4bb861908b613da13ec54711a6191c320827d1af233ac1708cfd03a635ec6ba82951afa0c748f942e185c2454c6a04ceb85c23504675915319f933ae13e8d790a8e234c2ee85e703a635ec6ba829b08aa234c13e8d791af60b840ef8d8d19d618948e790851309473e469854704fa35e46bd91ef1afa074c6ba824323a942164c1871b0f9e1f8c3849085120109f61708d4122a633f48fa91cf23ea08d4495898505c233ac2a388d30bd217741548d750566073c0eb898312021c6c13290c504f947d611b91f48d3f1bdc3c8869ea3df0a5411b91eea3f717ec25b9098a3f3086c8c351f7846e35e2875d1db0e6d0b8648090eb05c247c63188985125624f416d81baa1d70b8446989011af60afc8f88cfd03b2073c6bc8d7521d647d66be91f3930a24ac16d893ca3e3034432285e7157247ac21d843f08f2356601f806a957345d403242e185c22bd467e42e18a8e35ec15980d119d6234c4c2892b102224044c182e10fc61f3c2ae871a85c309940278ceb0a8e0a0446986310e121c7413b82c9059a06bc0d881cf05c207b46ba86f305361f2c6ac86b7157147be6ba81d31af147b648091eb92ca037445b51e986f235fa8f0c61723bf18fc3e787e30fc144660bb91190db546d638686ed8f7e1bb2892c0150072054408f5121a24a05ea677c7b50d4d151e4958547122e0b7c4c246858d0a1dca3ccc79909a5151e2a3892a967b0bf417545478a8e245a38dc5fb0c2d151e59e863104d61c6c0d6854705d633bc8da8b608a8f1c6c2a38e03224235ec11b90d52222006c00a91310371151e46985e50bba477c17e8241048a20b40de82bb12fa158c2a351df8e36234c6be91e11bd60c3c31d8121023a191c322801b002a02fc8ef81b8a3c3191c31d86410c86092418e81212222006c00a81b900ca08b468581d30476370a8efc21b02a120b64168dba8eff1f8c3bf471b930a180c13588d30c62477c2fb82c90e361c7c39287ef0fa61cf438387170fee09dc1458289039e03d40de91e105762bd468451e18c6242ec2f2864323ce12cc31d85dd0bce333425b91e119ad479e2b18520a3bf26148ef8b9323d218c48f38714a3d309ac3018631051603d45c590bb23ce1fc25c5c63b170617742f384b3096e47845c551df8c0618c42f991df0c2e1f3c8f3c7e30e3a45628efc5e50c8615342904b3d91a618c459e826b23bd47962ff86170512075417851e3896618ec2ee85e7130a25bc25b897723c311c42294b3d91a618c459e826523bf0b2438d87ef0e66477612a82f0a3b71f4c3e851d98d52028a6b2cd7d21e235923b6c7e30ed9475e2fb908584ca09e2377c6ef210a096a8eacd8f0c7630f432d8d8b23a7419c6c251d188d210ea8e7c2fd1af542f617890bd0e3547360f886f30f961b948e5d167238b14a42d651c384ca09da8dfce1907e2388a8d8c1f5233f006c86a519d83ca0c3c88890711a6207fc6d4519b8c76456e05f8139023d456613582df05911fb63f787ed218d1abe35787dd0d1902761228393013a470a708cd770af2360a04ec241013a37040e681d303aa36ac6848e1122aa382a834d06919f9451608584bf1b15027604e82451059450e1f98dc6a26f07646d25113817e4352877c19b03712c9659290ef1a46049469350ef8256049c6a04b259a8635c40948d28837717dc0dd409d848a027c04e8b2521aa434600a80649a5736740aa8d68964b019400a9175164a43d48684b2585fe06020ddc2652369027604f809d00a608f431d81bb162e291457181d303aa47040858d051a3633f40c990d503da007405880bf0de60f0467c87cb0a3a344433a8d0d064e00d400941bb813e) (q (ReplayFast.packedGroup 6 0x37f28c8c25514fd45ce31d9209187307ec9119226832b021414286f3187245cc05680a5241e08dc0ca51738de60a140428c391c4618ec1e0833106462c8c0af8071009e028c35287cb0e96464411b924722e614d441651918de6388c0278e171b8647c470a4c398c760f0419883230bba17942a58b2302be01c402782c3242a028c05291a92412196c61c8535232148562ee85e50a96490c35287cb0e962c8c02792151c7120b64168dc0a48f388c70b8dc70e5637ba921c65b248502160429247047609046ec52478de6021471182851646057c038863b249608f411983c11c2e370c6f583310a6a02b40e992471c2949362cf85a322ee04245154e238726388a925c0851bb20a1431d823707820cc49254085850a1bcc591815f00e2013c31d83bd07820f0c1918331010a08ec11a8ddd1bb637540158379015a028c35092498fb645ee39f8344810b0a1431d83c1003e45ec11981f5010a47360568195a4a2458c6fa408583ee1bcc2ee863b050a17942a583c1066200741de84811646057c038804f0bce028c35086a70fb61ed4345872d245e196c8e69163010a0b9c14080ff08b10216038804f01461a843ed86970c760ef41e1863102120b0404291ad1a5a33a4698853503a606528e6c6450c860fac0469249239948be0278dd31c7237f471681d300560de402f517b8de6379c8bd80a5245d49260849243987a167461c5227804a020a8e6ca310b3a28b28bdc65b0de62c8c038815f009e028c35087db0d2e177431d82850bca152c6ee8db90a6a30e4084922f004a488c040428589061bcc591815f00e239041428ddf244e38641208237239a45ea913c6f30906390432d82851bbe0b0c49742858de6120c7208b2302be01c4027823d047608cc70c8dc91be2196c05680a30d461a9c3ee87b50d821cb414282e705ca0a0414182ed05de489c6ce818101fe048c058810e850b1bcc591807102be013c24182331be202b411d8dc903a6390411e8e1919e2120431882c1232a065605186a50f961b9487981c3032a0a142d8905aa39b02b4921517b9b9237c4395c1d30b551bce038804f0c7645ec39591cd047e0f0471a8de5066238ac01583791c8e458c69d80a50472090c6fc8dcf03f6064c0e981eb00be1a3c37951cd8e5645ec038804f1c7e08e41218245047e37e46e78e1f1bca02b40c981d302ba49241d691cca493013c922472b80e218ec0af84830472090c122823f24921cac6ec8e171c3237ac1de83d3078202b419191c522e51cae924823f048608e4241815f22f601c431d924d077a458c1e983c10646492c928804f0b5a14a48b98dc70e5637ba8b9c04f07e645cc9275251815a0294698524f809e1d2c372836b06f237146f6819303a60702925c15f00e2013c9178dd51bba36e46ed80a5004a0fcc0e9924aa49b08fc1218239009e377c6f88dc9015a1cae0e9872aa42f02b41f9852f242d1cae0c985ad0a52070487986e5097a1f2c379872b03d609441725249848608e4241863b1c760f0419891c52491492e1bc9235a46a028a924c15f00e2372c6fa8e311c4e074c05683f3248f0de48b75245a38a43ca921c2371be1490669b822d247f07ec56d523d801e0da291cc1f9013945ee8bd9239048a387a91cc2c3047e37928bdd23922f6091470b517ba472120c084810b00e2013c31d83f3048a483c8bd8e18a4730b0c91c923b847e377291cc2c3090604240858071009e18ec1f9823f1bbe48bc8bdc3bd014a00941e1917aa46f08fc6f052358d4a1a3c02f523389da100a918cd3b22c6391a907ce1f1c3634cc241920ea45f37946978de10906458c6ef522d9ade388c05b82c3022948ae6cd9149024e46a2914c65b12e51aae35580a2a4330b0c3188579090612141d78c3d03de07c41d98cf30cae4862913cd6d090635a2912c7cb0d6e4882263c65b098d488e1e183bca443013c07c521f840238467088d8ea43b15e41da521b8c76196c2418a2093af049c4eb52198332065c2c9905a875f0b0c0078011022a0ebc0f8521783be0dfc8b7c04f22dd48561b483791c5947a6191833123d20da2909c1f915cd468e8d18d60a293452471c83ed1c81484635080a2a41f458c70c4adb85de0b0c56d520da28e35dc0c990f2a4170fcc6c052099a7a458c72552078c7637646ef865b0906333a8f8c53523e143ce87981c0a40b0fd46cd47c58fc61f142ed51ef8c7647bc16b82dd18592eb631d8bad18c60b7c5f95203808e03a2900c04f039e00a402d51ff85860b8a381c68f0e0544660919118a3fb02ac0e9910ca33700940138d2d2336351a8fad0f123e717742f38458a3e30de41b5510d809e455c3c886e9037e0034001910ca2af013c34986bb22ad2c8e1fb8b22a29b45340e151ef8c762f7416d8b9e8dcf37ac1418d628b4f0554891863b024202c4091819300e603dc35986b90fb61ed436b86a70dce05e405181c5099a18ec2d384cb04722c8c72751d5a2a21b0a895c013014644ac33846a98d5207ac37bc7910ded473e8e78d8e9b4f06746d351cf8586379a3a1c7cb0e8546761198db8a2f302f487a47518e621d42877d179014542f60218213033a06e2842c6a3014537a66ea82c31bd536ae87582f49b4f08340fa4d91a35605da6a1c04721dd33be02780a500fe0174675c68f0d351f4616181ea85c301cc0f542018a8e) (ReplayFast.packedGroup 6 0x190c6b582391bde46a4718807703f6419c1168d9b029a049c4d14dc58d1a1f743a083449ad718ec08086470c8a17942ee8e390a9646a4718807720ce48ac0a6924d13cd2b766788085032e19f416183f51b8a090c4ebc63b07820cc4191801d09960ef416181e505aa191c3208643047235ac8b1906709ba0fe4116831d13ae378c56e825117d9378e1be83791c51275e3238645020205346f68d311b2e0de44eb4d6b80e2013c6e58df51c4e064c0e9802b06f2017c34587db0cda1b8400990e9016e0a0407f8d6a9b8b18ec04283c10662132c1de81010c8e1914716912f2412392c1bc906707f2368c0a689d699e318ec042819709960f041988323077a0f0c33e815d00e2013c05186a10d4a1f6c3e586970e9633c4712802b1b8a371c11a8def235207ec0414dc5832e18ec04283c10662132c191867d00e2057402780a30d421f6c35287cb0e9633c4712802b0d461f7433886970326004c08391ac99e3013c1b4837d06f238a426e8e26832f02140cb832d1c5e19f40cb82c3075a24aa676c2d50c8e18ec3208e311bde419c6cd831d19d30bbc5fc432d8c76132c266815d009e0fb48a483af1c76419c6ce8239048637c46e481d305de018c8d5817c832f19f40ae8071009e028c35187dd0d821bc43ad832d19d2065c7174ce9865a38e4121867d00e205746e381931c7208e43d5c5ad0a6f013c29490f303a637ba196c67d00e2057402780a30d4a1f2c3a586a30fba1d6c37886c105860214259863b0c6214dc0cb8cf109960ebc1968368875f0df471e84dd1c750cb6378807100220cb40f8857120b9065e161815d00e218c424283af0af20ecc0f881ef187a0f0c2c9800d031a06640cb81f70cae043c091807d20b633a46768043012d14de29b87ab048639023d5c67d00e2057402780a30d4a1f2c3a586a30fba1bc436080850c760ebc1218dc5099514de6f1867d00e2057402780a30d4a1f2c37286a30fba1bc41618085096618c48b98dc91be2064c0e981f103d6459c2c685010afa14dc3d587e30fe2197453f51738cfa01c40ae804f01461a943e5874b0d461f7437886c103ca0b541d78247238a0dc26f1cde3047239026f1c67d00e2057402780a30d4a1f2c3a586a30fba1bc436080850c760ebc26582391b8b392c1b484dd0e030df4726467d82ba0214038863b1bc60ef41e083c3003e0cc433e86f3047608fc0fa823303ee37146e38def1c4a074c01591a90e0248626e2c3f51c5a4824917802b19d6020a379c63b07820cc426583bd05aa040432386450c8237746ed83f506f2379c6f0916320ce0fe4697814d0472365418e81271baa0bbc4f4467d8c760f041988323009e19f411d823f0466028c35086a50fb61f2c345874b245e1bcc9118dc68de7013c1b4837106f214d46e2467d8c760f04191804f1bba19f43794de3810a378c8a4815d010a01c402780a30d4a1f2c3a591730476377c6ee823b06561bce027863b09960da41be86f2a2e745cc04291cd046647c4042815d00e2371c02780a324471a943e586e50d421f6c37f804f1bde074c90c81f703ea006c0c481bf05020a0c07f8d66a43318ec12d82ef242b366c907d0671c6147c6038815d009e028c35287cb0dca1d2c8f88dc9232a37c40e981c100220dc28f8c071009e028c35287cb0e9618ec195819509960da41be8dcd9b9a13746e541958656013c05186a50f961d2c0ca51cd80e2057402780a30d4a1f2c3a58ddf1b7237740279160a2e702146f18e4122920574038804f01461a943e5874b1c7218ec195917306fa3934725919189ba132a8b9c04f06d145161198de69bc745146f1514b83a64436141910ca28b48ec706c3ed0b55378e0ae8071009e028c35287cb0e9648ec31d84cb009e16ac195836906fa08fc379cde109ba378a2d5c23f1bbd0b9614180fa810b1bcc04282e51c6a45cc8c88e2b1c3e16ac8a581531c1916ae72785ab07ea01c40278193046e14d48a290f29c574644038815d1c55464605292309c57393c31d8e3507ea013c05186a10fb61a5c7158df91c8e458c61c8d3a9c5738ac7278e3507ea013c05186a50f961d2c11a8e4f1c6a0fd40278dcf0a6a0dba8b9c6f3010a393c1728e3507ea01c46f2823b1b9e14d48c8823d1c3e05748b95191810a379405682331bf145ce11d8dcf1c5638d4119916f228b074c6fc4e2b8c7638d41bc8e2b20c6391a172c6f3010a393c71f82e5015a37e411b8e1f046637942bc82c3046a2af66e78e4f0bca177471a872d8a960b9e29a8c3685cb1bcc0428e4f1c7e0fc41728e1f047a37942bc82e70b5709046e742e78de60214727823d1bca01c408082371bf2074c55e85ab228a29ea172c6f3010a393c1f88071009e057405186a30fba1b04378875b05ca08ec90c8de485cb02146e786f31c9e013c71a83f100e2057405186a5050b1f2c3a59160832b14d41b840858de60a14042819505ca0b9c0528241241d0b9e04286f3050a06541728b2302be01c4027863b01461a843ed869705ce09046f58c39241d0b9e11a819485cb057c03882c3046a473431d83c106620c8c00f823503ca2c8c02786470c86028c8b986a50d4e196c3e587b50e961cb417382e52322458c1168ae7242a47c41288deea42b0a0429481caa3e3013c1b5825106f237b28c8d1911be945ce591804f01461a843ed869722e6)))) (q (q (ReplayFast.packedGroup 6 0x374a37fc5ab00e202141618115016218ec616804f03a643a48b382810b4603fc91646598176385c05d8dc7017616ac038804f032e03ac042863b03a61bfc32c8e390b462ab237fc0bb1bb9196605186a10fb61bfc6d890f3050206248f781f503ee096a05dc5dd032e17942a580850c7602ec3808dc2817702140cb85ab00e2013c05186a70f6a1e3435287cb0e9602ec6e98d6b098e373a05dc1970b5617742f2854b010a18ec05d808501721eac038804f01461a943e5874b0d461f743ad86a10fb61a2c075863b0cb248bc7279063242e3904728832b071a45ca3d5c5dd0bca152c31d8dcb0176392a0cbc5ab017201c40cb8ddb0f5648546e147ab80e2013c05186a30fba1bc436080eb0172021416181150226003409181eb03ee07ec0fc87ab1b49376e2d58197247516ae0ae81531c5a38ca0cbc19701d60214038804f01461a8c3ee86c10de216ac6e182c3022a044c006812303d607dc0fd81f91b4b34b48c38da48b571a943e586e5009e074c8e5419781d60214038804f0c7648dc11f8dd902ba028c90486a306e60de43ee8ddb0d821d6c83181970b5645ce1d88e2787860ffa075c0b9010a37d40758e27162b37bc1208dbb1bfa191c31d85e50bba190c29a854b199a309c8b981e50af2079c6f88b1522c608b28b9c23d1ba9389e07582d50b36389a075c0b91bde02e46f5815d00e2013c07580a30d4a1f2c3a586a30fba1d6c6fa80850c76488c11d8dd522e648041be8e2b232237da911cdfd1ad6333a075c0b91bd60574038804f01461a8c3ee86c11bde02e46f5815d010a01c411f8dd51bd245cc08a811306fa0de405880b5024637dc6f68d4b009210dc075521985860a0c5cf482d83a620b290ac1930f55333e2ee85e50a9618ec6f58dbb1bfa37e432d8535199d45ce038804f0172028c35287cb0e961a8c3ee86c103ca02146f49172a41301c46dc81d3238a3872900cdeb239a37f28f8c05f0d161f6c3a38368817308d405c4e359aa238d28e6c63b0586196c616514d8af238ba715c08500e2393c6f28e2b1c7e44be195921c9c6705740af8e1e817308dc05c4e258c7602ea6d8d14d014502e605c80850472385c67ace2323e2370a380c0bb1c4502e604280b90e0208e467a8d518c76132c04281010c8e19148a48e31077a458c831906709ba0fe40a68e25245638cc1c089fe99eb18ec265808502020fd48a48e4b077a418c26e83f90466378c8e78c028e0308e45918e4f07ea44ba05cc15d00e2013c05c823901461a943e5874b0cb235ac6e380b902ba01c4027823901461a943e5874b0cb235ac35087db0dae1a2c31d84cb099a38c48338d9b02f2480409181271b6247e469a46598c76132c0278e4b1c7213743808d508173021431d82390172373c6e9865b185a0b0c8ce40b982ba01c402782390172028a298c127243502e6042863b0bca17742a5912f017202ee29a91cc81731a8c3ee86f10d82057404280710c7618c47278cf5228a0b0c0c98c29185a04540f58c270cb202ec05c858d0a62416a2bdcc2d022a15d42bd8659017602e482d51f18c7617942ee85350a964736667859f199946b63a491898fba1d6a8b9d23d022944be31d85e50bba38d471c854b0cb646246674e1d809e028c35087db0d16017c00190f29c0b021431d8e351b8e38e432d8c2d058637746d38db1039e2ab26a8c36906de0c8c1958dcd232a39024d2c2331bb1065e0ae808500e2003c1958115058616aa042c085032e269405580ad1c5a08dc67649a5934a090470e49a5934a18ec04284cb225e38748b98e3120ce13742ee85e71b8e366c6f7845502a635447025173846e3872897c1971c46091470e4e27848a388a70ec1971c2e2696042863b0996065c038804f134a090c711824107ea3874716837d02a6028c35086a50fb61f2c345874b00ba00141b449a59c4e065c0428071009e18ec2f285dd134a388c2a583f51ad61d2c3e586a50146054c0858ced225e419c6c9853503a629e2897c5dd0bca152c6e5905d8a6a45da716c63b1c59269631d80850996065c8978e2720ba0fb4042863b0996065c08086470c8a190c122823f1c3637ac70c8dd922c6419c1de8d33045a05346cc83f9024e07ec4d2505d810a18ec265819720ba44be1be82451c3b386c26e8e1ca0bb389c038804f20ba028c35086a50fb61f2c345874b06d20c8c002832b1b9a017c6f881d31b9141760cb80850c76054c1228e2d9c36419c6cc4e298e9e1e4437491c50381389e11a8197010a01c402782391c460fd46b5874b0f961a9405181531c4e08dc6cc4e278c76419c11b8e1a9ad70fd431d84cb009e35ac191832b1b9a46541d7836e9b9b18ec1e04d6b87ea18ec265804f06d20dc41be85351b9919f68bb85a31879065e042863b032e02ac33e921499e30a0c2bc8ba48cfb02140cb80ab014a33c40568ced15ba0b0c02b863b0bca17742658235047219f4904854b22c60ef46cf8dcb07b2137c29a8de3073e301a678c63b1a72419c694467d8c7617942ee82390a9619f48338d9d1b46364c2bc82e68cfb38ec72585790cf933b631d8d9720ce37d256ec63b0e5a419c1198d948e5b08cc6f0467d8bca17743968dca832f021432386430cfa0794161819719e22b746b582351bde46a41218ced00ee07ec71c85a9045a2b9a6b5c63b010a079408086470c8a) (ReplayFast.packedGroup 6 0x1d40428d79015a0652075c243112e021431d85a721e203ac0b081570172483c6ad40eb8226225c2d390f11a9218ec09080bf047e02c4027832d0a6e36e46af8dc900e603e435986b90fb61ed434586a701d6028a29bc5370b591b9e51d8a3905b6292229bc63b065a044c44b85a721e2352409080bf047e02c402785290dce074c69f916700e6064c37485370f221a4c35d8a8301d717a42ee82b10226021410086470c7619041d680eb105a419c18e46e7822637ba196c8971b8e044c44b85a721e2352431d8121047e02c419681d31a7e16b4373910d1ad1355e8868d668dcf064c039804f0a5214dc8b383ef0dd235b43c8828322ad0cb60898df10dce358c196807501f534fe8868d60912f090c44b90f11aa2044c6a4823f1a7e37c46a9cdc9229635a26a8c0850c76137e2ee85e702c2055c05c8d5b0996137c22a4d49815602b48af92509a7f0cac1f680750c76048405890f1009e028c35086a30d4a1f6c3ee87cb0d1619c435b86e519da34fc07c8d5e9a7f18ec09080bf016243c402781930026009c6a58d3f03a60a0c8744ced8c76048405f8dd51a92465c6dc4897810a360c121832b07da044c0428d790c7635d40e9823f1aee064c44b84cb19da362426e8d8499db013c1be8e2906d1225e0428d7503a608fc6bb819307da01d4056804f01724912075c0eb1b96354c8cb8df482270214100863b0472044c6be8e230242007444b8579134b0f0470c4897934a044e11a80850c76044c44b8ccf8782360400e8120912f044c11c80850402169c1198e39229a43c46ef8d6102c21d1e31d8121016243c40428201009e01d41f885791b72358414180f70d721ed435380a3015602946ca91111a5d169e0428d80822708e4042804f0c76044c1de83c107860074191833121aa35fc6c7918f00560de41fa837124921d1a089c63b0226132c11c8085040217a42ee85e7112e43c415884550466137423784df01d6169c61c83af0af2378261cc90b129e0b7c48f45a7a1e20214100804f1ade379c6e98da30506169a44bd149010a013c6c78d751b062c5429a832b1b4e0dc46b9874f0316073c3c886e90381044e2ee82390bca152c042804f0c7602e408983c1003a0c8c19890d51afe363c6c5918f06f20fd432d836b112e1d2c3e586a50146029407591631a4d044e2ee82390bce044c1198b15810a487a56ec07301f52a0e3968d6893ff013c6b7872d1ba5275e0b08d6f1ad21f062bc8d608e5b0a0c07b41979bce14d46dc4113a1e21162075c085015602946cf8d392222361205dd12d0d1502e60b081651ada43c46c54085810a02e405680bb01d637d41228b1481d708dc05dc0b9015a02ac04280eb032e02ec67692011bf102ee11a8197010a02e405680a501d6044c05d8d331c46458c70c85790e03370c711863b0bca17742a58e170a6a3332379c7c10e7a1cec17a40bb8176065e04280b9015a03ac055819719da375411d8ccf1bdd065e04280b901d602ac31d914515ba26940cb823b245237920cbc0b9233a02ac56e80eb228a021407585e50bba152c7128e04822718ec2f285dd1bea386c725872d058630a461685a5184e08d42a540eb847202e405680eb1bd602ee16180850c76249205cc085017202ec08986f30726090432c91b903a6065a379c24502250cb66f883ef1bf1044e05d80b9010a191c31d864102260cb459186590e021bcc1618c29185a16a47279067063a368c3d5c2ef17e51bce05d832d1646388c3798e1e865b090c1968e17065a2a0c3d5811301720214323863b0c820b0c4eb9067063a2fcc1778d9a93af275c31d808502260b0c3d58dcf03a629d24ebc0bb0f56450c0e981130586021431d8a74865b2a0c3d581130176021408086470c8a18ec1f683f3065a387c70c84cb1c5a419c8b19063077a13741fc814d1a66378c09389fe865b02ec1f983ed017202141618c3913ae0cb261cc1e50c8e18ec3218e3f22c608b469d8bad83f62b82541c1131c3638c405d824307da0fcc71d89d71c8d1eae12180b91bd6044c3d58dee905b47bc5d647ab817602e41f683f31be2275c6fc4113817602e4042811316461964380875b07ea38d23adc6470c7619047118de71c9e08ec8338dd3063a368c0e982ef15051c0605d8b231c96391c379c3f51aa119668ae8dfc822702ec11f8dd91bba0fcc70686f31bc903ae11f8dd4817702e404280eb0176044c1c98241105a065e31d8aad0b3e2aa2089c245017703ac0428071009e16ac05186a30fba1b04378819701761c0470b85ab00e218ec1618c29022a044c00680b5024607ac0fb81fb03f246a48a686588e0302ec0cb85ab00e2013c07580a30d461f743ad86a10fb61a5c042863b0e02386c711912f1c32458c61c8d328e0302ec0cb85ab00e2013c07580a30d4a1f2c3a586a30fba1bc436080850c760b0c6148c2d022a044c007800d016a048c0f581f703f607e432c86ff8b4a0dc232ccd571a7a36dc023808e817702ec11d8dd71bba02ec11d8de11bb2065c6f385ab00e2013c05c80a30d4e1ed43c686a30fba1d6c04286470c76190437f91ef175a0c7483386588dff08ec03882810536468a32cc4c71c55065e12180bb8b5603ac038804f032e028c35186a50fba1f2c36086f10dca02ec32c8e17010a16ac038863b058630a408a800d03d607ec8d486ff2376)) (q (ReplayFast.packedGroup 6 0x27740ff83ab075a45f40168d44934b0574038863b1baa34bc6ca812701520bbc3e0c17b13ea27bc36e83ad17251eae35380a28eb7190432380f9063a1d6c87d86470c8a190c116814d0f560b0c3e088970906368491f8d3a912f18ec5f98ae105de07ec69447c18c76365c6988df9024e120c4ee47ab8c7637546978d951bca049c177848313dd1d6e042863b1a0a341c67f906905861eaa396c0f9032e43ec39647478a9216b2396c63b0c8e1914321822d07ce37841618df51a7207ec5718ae107562b7a395d0fb0c8e18ec321822d1bc20b0c3808df51c8e07ec2418ae08e03191c321822d0c7634c469d848315c241c4370c03d00c91ace27e865788de019a298c53119ed03e611980f88af7005c0324577a1de020a07cc5e50bba03e411c86b702ba38646e18dd91c4615e42a58e170e0214d40858c3681f303e411c86b70bba02142f2854b0aee1acc68545778bba08e42f2854b01f21adc2f4857b05620b0c2bb8dc91ad239048ca8283174515de07c82390d6e0b0c2f485dd0af60ac48f985770c7617742f384cb08aa11bc0364577810a340c67d8cf11a390b0616084850cae15dc2b7905a8d8317a42ee82b1010a18ec6818cfb1a1641a490c457b81f208e42bd86b68b4f049c699457b85ce169c2bd86b9957206022bdc5e90bba15ea2d3c5dd0bca152c17385a70d6738646e18e171c4633d429a8579186e042455c8a2a8b4f17742f2854b0586169c6e48e2f20ba39022d3c2c30bba17942a586450c76190435984cb088e13f42d386b90af230dc71b8dc70a56374235cc5dd0bca152c31d8dd31c723934728837b0a5e309c61b8c0707560fe460846b385861acc2bc8c3d0cb62af2359c5dd0bca152c71c8e4f09061acc2d38e4a8d6f384413e46b38c760b0c8e68c271ba614bc72845a787362c1c03442e7810a17942ee8d031a16344468e82c30af2152c1738d0e8af70c3c15490d101fd080637886c10906021431d86311a06342c6738193058615ec0f84197810a345207cc63b047203e40cb8d770227044c6f240eb81d6377a0cbd0671bc1044e6f385e50bba37742a58197240d03e66ef82391bce0fc46dc8053010a34148a38d9501d6028c05390fb1a5d03ae6f383f11b72014c35287cb0e963774195819706e1021607582410c7603e426f80eb010a044c11e8d768227044c0428d791aea074c07c80eb040217942ee86b70726152c8c7911d148644c48b18d8481f303ac11e863b0b4e048400a801b21e2044c075808504021adc1c9819501f24444898809d037241c207cc0f9010a08046d785791a5503e607586b3048203e2359c6b901d503e6359863b09be1acc08980eb010a013c6ba8d811af2074c07c839307ea14d411e920c8d6703ac12080eb0d661ae635c82371a911ae605680eb010a47da359c6b301d6021410086b70b420e4a35bc24501d51ace075823d0d6601cc03a8dde8d670214100811301d6169c11e8245032a0e4c02780a30d421f6c3458ced0af21cac6e445a781d608f41228b14822708dc075c0850c7603ac6be8121003a269404280eb0402044c6e1823b1bb215e41218e22865b0fb470b4113810a03ac6b2811302c605547168e1e8227044c0758deb010a35946be863b024202fc6a78d49232e1a2c3ed86b301624882075c113010a18ec075832d0476090c2d381570172132c6a890f11ae2138c6c245a78c760214667863b09be02140278d79228e363c05683f501461a943e5874b23d23732196c0eb02260214027832d0132028405c8dcd1aa20c8c19890f1088e35fc6bc8d811aea378c01581d323e10cb60898085065a37bc6c08dc7015a43c40e98d56865b044c075863b065a137e09083af803a0f02196c0f9010a013c6c78d791aea463c1fa80ad03a637341988d7f06f2387433d8009038103e6042804f047e373400e833121aa35fc6bc8d811aea35dc0158379015a074c02f868b0fb61b848e540eb810a0804075832d04762c5487889d701d60cb411d8b150c76048405881131a9243c40428201032a03e402786470c820ebc71c8d691bbe01cc26f80a3164616a471d8e3f20ce0c7490282ef12810ebe075832d04762c5431d81210162044c6a490f1010a08040ca804f0c8e190403a83af01460fbc1f883ad1c9e392c833831d1b460bbc49b43af810a080411d83ae89bf4894352432d81f2021431d85a721e2137c08980f90b4e3524878832d1aa637ba196c0eb022603e42d390f10bd21774158808504020cb40f286b70cb20fbc1f883ad0eb6392a35bd1b103ee01d431d81210162448c0918d4921e2013c05186a10d4a1f6c3e586970d161adc4ff86b90e5a466c03f8d2d00b6084c89b472d80ea013c05186a50f961b9435087db0d2e07dc042820103a643642ce91ef21e6070c1d5800303160a0c0418d5d0426349235cc04f1ac61cb46dd432d8e8e38e207cc0eb0226021410080f904762c548788d4913ae0cb229bc2ef02ed0cb658a863b024202c48789149010a0804027832d00ea028c1d7c6a50f961adc91087c11add0cb60278ddf1ad201cc88d41959be237542bc8dfc81f303ac08980f921e2354408980eb01f218ec2f485dd21e20ac46a491490bce0cb4265845508de137461c83af1c96372c03a8194865b03ac08991f501f34524042863b1b1e360c6ba80f902ae02e48e98d7081f3) (q (ReplayFast.packedGroup 6 0x419c0758e3a83d7419c0cb40eb81f207ac129806701d618ec83386b9032d03ae31d906701d6065c87d86e10c8e190c2634195890a416a075c0eb0c76419c0ca8dcb0c76419c0cb86e107e20bb40ae807121f6014c69c8db5039a0eb20cac5e50bba06546f4854b0cf903ae31d90671c95019e0f580f9010a019c6888e411c7e196c12680851a221b841734067850a094c0f580f9010a15ec03380eb09863464126c6e1049a0192261c3f102ba120c32d86b900e202143188181030a048c09e84cd19f2130c05a879302221cc436446318c76223c8e380a3030a1a9c26687b50f1a130a089c0851a0a41a48e68d1880cf044c033457b82ba021468e8dfd1ba6393c0298b23090620b437082811b6e062c0e68185037e133437487910f1e1302142c1eb01f20574038808505da0a146888dc91be238fc3708053164636cc0e683ad21f634da173cdb31be2191c3218ddf04520b0c909428581f207ac042863b01d60a142bd8d031b9e120c32d888f21f60b9a2bdc2850226014c17390fb010a41a468c865b0c762ab485e91c085cf0fc4089815d00e2191c32182e70dc2131e118857b03e90eb610180a921b10b9e04290691a32471c05186a70f6a1e34263428582260bb40ae8071010a347472786e116460a1487d8d3c850b36dc05482030509044e0428d070dc2044c126c01700722e2c0fa4113810a019468340eb81f2094c042806701d6340c6dc872b049a0eb2075c0f903d6094c033863104a60fc407581eb01f2044c173824d0e5503ae02980f904a6019c0f5815d00e20eb469780a901d6028a318c0850c8e18ec3218d1d1bce473c72786e1090608a46db81f915c1019e0428d071baa019c39542859ba636dc02981cd21b1094e320864701f20c740f5815d00e20214322863b04a634446e48df11c82367402982ef015e0a1471f863100ee00e4265865709fa14c436e87b50d4e19dc05146319be2367405780710c8e191431d8d37029a049c4fc89f5099616a42669120850b02146888d9d1c820574038863b1646196c0518c6317fa1a8408487db13f21b5c8ba817b099e38ec83b8e3c84a7190432380f9063a07ac32c8253050a18c404290fb19fd18c60ae8071010a191431d864105de02bc3188dd31a0646e401c84cb0cae13f429886dd0f6a1a9c8b480a28c6302bc177815d00e2191431d864100a618c41f880a30d421f6c36b86730072132c29886b28ce7057403880af00a60fc405186a50f961d2c04291611a1d18c602980af05de057403880850c8a18ec3208d1d0072132c32b84fd0a621b743da86a701460fb471c4531899a00e40bd812314760242142c15d00e2191c322863b029a132c26682851b26368c9028d2900a602a405186a50f961d2c8b08d9a850b057403882ef015e0a146968127103e14c2142c15d00e2014c29881271a7a0fc405186a5050a34d2298c63b0f81094e320864701f20c740f5825321f6021431d8d1d19fe41a468c82ef0583196c63142538c82191c18e8645029a094c3238645029a14c46d18da12436454c59242538c7618c4177867304a633cc69d812713de27544fc82c113e919ce31d8e4f1a7a120c09389ee8a63021468e8cff0a62346232ccdbb1b2e19646fe89a500a605740388d31014e028c35287cb0e964592129c63b090648a2100c0851a3a341467f8579058633a20f5c23f01f205740388085040234446e48ddf00a6064c161825321f6377c6f886470c76190c1168d3703f602a457081eb15ce1bc43ee86a3014612f48e442539bbe0b0c0428d111be2191c322863b0c820c746ce82ef04a600e433984cb0cae13f435480688d83154484d46a98bca17741cd87468ce718ec5f98bfd010a344432286411c7e12dc5fa865709ed094e6ef8df10c8e190c920420181f218ec396867320ce1d6c03383ad21f60802126c03920ee18ec83385dd0bce113a100c2c30c76419c0ae8071010a340c36090691a32014c0c983ef04021f7435186e30e52028c126882d17e60a0412990e8849b0b0c0ae80710c760bb48ff828101fe02c408a86c50f6a1bd40f5824d14e90eb616180f902ba01c4323863b0c8608b4432870103f602a4570884715c6120c1d68dcf0146064c3544865810a18ec8348bad19ed019e161863b20ce021432386430bce341c6fc84830dc208a46d48ae103fe34c401c80932282019c8329077219a352c6f68df7084e30623adc63b20ce05740428d051baa36e46f2805307de120c87d80851a0a18ec8338de500e234bc05480a30d4e1ed43c68ab90306133426046738e5a03e40ae8071010a191c31d8641063a19cc6818db91b76364c16182ef015e21945fc8bf307560eb42418bef0146373c35084cb0fb613341fc86d702f604940938d471a5a010403346738c82191c07c831d0e5a18ec3ad84cb099a19cc44b82c313ae43ec4ff4a3b87f201a24ffc4dd010a18ec67f8d1705de2fe45f983ab17de0f741fc8d0d17da0dd468749d781f21cb43ad86410c8e0c7431d84cb099a19cc4d2c08521f6341a44bc08521f63412339c05302ba01c432386450c8608b40a689a50586064c4eb889713fe34a40fd80a915c607ac1d6867293ff27fc16188970c8a190c1778adb17f241c41d5803d17de41941f449ff810a33fc91f8cf693af0b0c0298071010a18ec6838d971a62029c09389a313c6) (ReplayFast.packedGroup 6 0x18a2c2c6350b09160631a85808b0718d42c1457f8c6a15fa2bec6350af9122e31b848a890f18dc243410f80e2043a0dfc053037d020e037808283db01cc0f6411180e2044208ac07102290db602a836c86d701541b5407f80de01fa1d9c07507650da602a836886e301541b8436f80aa0dba0e2c0530389070602981c08387014c0e140f780a203da1d8c07507610206037808084f717dc13d42798bee09e213fc5f704fd10be2fa842e885b17d4216442b8bea10aa13bc5f704ed07c603981f0876b01d41da46178be6185a32ec6330cb90b1e31c82c6891b18dc24644898c6e1222166c63905990b2e31c82ca859318e4164461b8be6186a214c5f50851197e319865e8cc718cc33141ef80e607ba3b2c7d30f8d1d863e987a48e2f1f4c38b46e58fc61b923adc7e30ec91b363f186cc8ceb1f2c33a47598f961de2358c7cb0d611d5e3ed92108cdb1f6c336473d8fb61d6239dc73d0e751c9639e87248e231cf438846d58e7a1b523aac79d0f351d2e3ce87848e8b1e743b947418f3a1da2398c79d0ead1b4e3ce86d28e5f1efc3d7472d8f7e1e9a395c7bf0ecd1ca63df87548cf31fbc33c47018fde1ea237fc7ef0f411bf639887928deb1cc43a246f18f6a1e32377c7b50ef51b763da86dc8ce31f7433846e98fba1d0231fc7eb0c7d1b9e3f4863e8dcb1f8431f46c98fce18fa362c7e50c7d176e3e485da8cf31f0c2ed40138cf2004a33ac675002519c633880128cdb19b4009431f8156013c18f46bf8586057417146b980a643a235bc0b700a2440a18bc153062d1ace2fb91c2834b18240d246a9808e422a24dc63b0935127631d849c893318ec24c46a7874e02e2352c03f20e51a8e0428d1c8d43021468c4699810a345a33ec0851a2119de0428d0e8ce702146864659810a341a32bc0851a0918c60428d028b4f0214680457b810a33fa2a3c08519f514c60428cf8898f021467b44c3810a33f2242c0851a150eb60428d1a865b1bbc0f6431f9b22016a18bc071016a049408742e78e1a0b063df86fc850b165432a4149a3d62d3a0a3c1490ca6051a13ec599045109362399078840302bc177825a83d7132c20c849c831335ec362417b8f221cba07cc31f0c9a0c5a05cc2370079028e398876080cf1f6c35f403d81f200f4042863b00ce048400a80651a22342c03a9123026a048c88890f1010a18ec6838cfb238e33dc67c805102c200b405c807f0d321f7435180a31a2a0fbc8338d18817302140fb81fb23623412033c03d010a02e407c803d00ce43c40428d07234e33ec67f816105de444c67c80b3010a43c467d80512232448a07cc235046600f487885e90bba0ac431d8121002a040407c85468227021468440f980ca02146888d050af208e468e40b99a16019e032803b0c8e191431d9124807b019c11d803d04861ada01ec03d00ce08d46f580851a1608ec6ec8e190c8e191432186e100ca36b4114803b007245d401f81f91a9e34cc05c8e14807b2bd401e80670476090c042863b1a3a07ac08940b987d204a41e289a6807b019c11d80850c8e190c05c80f91a1638646f58dd90486388c2bc817b031201a401d803d007245d41149071164a26a20c4ce231bd60214685839b050905ee70d80f98c82191c05c831d00ce08ec07c8df11b3a377c17782c317fa2fe4121859f1c8103e603380b90c82191c18e80f90312080412682c302f6190c2f2906500d20e6c28f424d8c82191c18e823b1bce08ec6ea8d9505de09346f280af07e205748a3863b1bba015405186a10fb61b5c13e8531099509f61f8914702ba37546ca80af00aa028c35287cb0e960cac17786470c8a0534697812713ea1bfc4fc424d8c76120c160420180ce02e43208647063a03e411d8de1058605ec03241898486019a0bdc6450c76190c01d803922ea00fc59283e913ba278c1d589d881f308ec0428d0704860802075c0a30d4e1ed43c684c0817308d4033c06701d602e431d91d28173019c6c1807501f235f46ba80b91af2021467e86470c861b841268d731aee08a40e681f90dcd02e66be80b91af2014c6c5920b010a33f417686e11ae607341d690fb1a4d03ae0338d7500a6360c03a80f91afa35e413e8d7102ae0bbc057817b0d6e363c1f88d8501d643640fb859d03ea0624879417b9afa35d40bd83ed1b0105ee05781571b0a03ac02985ad047e14a490640eb810a33f40e681d51ae645546c6406781f2019c70c80eb02ce38b46e18e1f090637ac0428d0b0dc236b40e6824d1bd636b4323863b0c86376411481f9148103ae03380f91c3201c46cc815301d646fc1738deb1b3202bc6e1805301461a8c3ee86f11c4602146858e1b065a05ec6ec432d810a342c0c9857903da07e40fd8dad222a34ca173ce231bd60a162d98e2082f7191c321839b22aa01a400b8039046207d2075ce031bd636646e180eb050a0cb411f8dd9015e054c029807102f6028a129c03d00d105ee35287cb0dca1a843ed86d7015e054c0428d0b0c76094c26584cd0a62169c0bd42858c82191c18e86450c7617a42ee8641099613f4238844705620af2075cd9902a61904323831d00e2387c1f784831c3608fc6f580af00a6028c35287cb0dca3764075825380a609548e540eb9bb202146858deb00a6191c31d864317e6317c0f38ae921b208a40ea91551c41019e31d825300ce))))) (q (q (q (ReplayFast.packedGroup 6 0x41c67e78fdd0af23f9a834c667049941962838548a0b7181c827c6670c513dee25984d49e0317cc2318cf09de33fec77981fb20053b762b2851e83530b7c0d44ed788e637a2766c32b22553b266d084d29ca311c46f44e4fa096197a2edc5db0e8a10a2725c75509ad391e25883e69c83430c8eb4e3f84f238f638887d9215911d623a84389c77098c13c4e398c1a1152717c1b104c638bc13b4d57894e355a71bcf0b024e3aa271ac5f305be1e4a6b6cd6d0c7d38ce83d86b29c631f3c86186b29c5f1c443ec8e249c5b17fc714c5f31c5138ae8ed8e249c53477c712c55d0c2d34462f9845f0dce1b143a28d109c470eac2434e21880e10aa70fc46d0822387630484549c3710ac70cc2791c2f1c443ba4e158d921a0c2db4e118b1a079c166857f1c1b1cbc39047bd8f7a1b22702c5070be137f667f857e9bf31b2434185ba9bb718e437241a98c7206a26eccdd91bb537d62ff8df49bb3376478981291dad37de85187f29bb7376c7bd4ddd8e2237726fac28b215a1a1e34387d89be309948474def883212723e4c5ff04d609e43e4828a9bdb17fc13582d7217137ae342842a9bd318243154de7825604947664de58d061b2268bcd170d89378e6ae84289bc318dc3724ddf9de2049c7d24ddd8fb2185a6edcf0102563b226ecc125024e3aca6eac1291db9374e88580f69ba301140494dcf8c6616342d290de835316340f387df23660b1a0d3c1a7035217c26e5c07323b1372604982d301210ed61f6832b06e246b41da4dc787e20cac29a83709b8714d41b74dbb894634226dcc20f012536de300865e9b6b0c3c12f42c58c720b143e247ed8fda1f326d9c407091136c612890609b5f16e46d6c6830fa936a6332860908e20ad43154da789060ec234fc1fb0d3d1f4605a87d09b4b011c077469f80fe1a7c1704da38af20eca6d0c7550dcd1f9e01a87e69b3f0e0421384648d5f0e0421386af00b9367605980b71d491abe35780e29b37032c0904d998ce21a326cbc73505e53656028911a8fa3056c3e886c3021d364e29285950b2e025a6c8c18d03f207b26c6c3f50a560daa3fac74b0fea1e0c397859f0afa172c32e4d8ba13e1cda6c4c4b1011a05426c2c7550fe9360e33386549aff129c21c40f3817e0462076c0f3002a03b26bec59f0cbd35ee2b4824c9af310e42f5851e9ae71cbc6964d71882610e26b7c5f50d9111de23b8d5a9adb1b540984d6b8b2e19526b4c5f70d91359e69383ce9acb1b2434185be9ac701141ec8d6186620d926afc2630e2209da6aec7450dcd356e25084130875355e20891d09a5b16246964d53882610fa6a8c2db0595353e2c786c499eb163c67a4d4b86ba10fa6a4c61108b1351e30882aa9a8b0d5c69fc411087934f61ab844089e719a42794d3b84c60b741454d398d921cbc2c143338bd6148428f804b06660d9269bc411087534d61ae85249a671c7c84f91d69a630cf42934d2f8966126a696c59f0b0134ae0bf831a9a531b4c3734d278e021d8a692c79709a134761ab90949a37142c0104d19896e122a68bc76f085534562fd90ac9a23476c21585cd2159343e2c783cc9a1b039c21f4b258a162c92685c4130931342620c849a9a0f43ac1794d0588d213da681c2510411340606e813099ff1cbc3644cfd8c7e17248564cfb8fbe09948d982cc99f3477c30a4cf784ca0b3267ac07500de0f32679d1db0f5933c68ef90ac99df01c4037812f82e604ba676d1db215933ae203848c8e9f014c3a7916d21fa45c400481c099d301d41f8875699cf00540dc4ccf8ca2194c1f24c5f8946127261cc045012130de1de83c1066241b25f9c36b0176017a5d6c3c5006215da5c9c4ab02a12e2e01c8090969f031408c44fb8b320fa224ac495023513d627d864b09e928ee03f8a3b02f10e5601f8394964b14240104b238832127c2648498962b02fc09a8118960f0e640364221895e19520a2d141027a01041108145043e13c41868186960713b41fd4af5866a0d9209fc141027e0c3618a830d0ca904fe09f84f104be02342004ae9882210e23eec2210fb92b9e27181848ee71dcc56dc01b01d12af6184865495730174556cceb01012a0e2568654802705e436e8012949311ac20890cc94870c941b44a4182f2020451dd1930db10a96152829f0be127fe358869a93af099416349d58d1644fc11549a5a37a443c0e24897a0fa004a447c225044619520a2c14507be0242432c5150be10c0618082be908f0c0432a482da3661f7a40fc1bb01c11fbe0e086eb0ea20db23f5c75722511fa626e84028fcf109c07147e5a37a475408847e3a2121ae23f0c4f103091f761f080928457056c05b91bc844f08ac32882268d6f443c35b47db87ba024a3e9c6f703d90cb603981f9031a0cb23e8d15123791f2e31f873b05e50cd619a83330be11f2638987068f8f436c32e47c38dce1d5426847c18e821b9a3dfc0bd24050abe30882a8854f0a9c2f182ae8f6b45ac1b5457780de15da3d7c05321e51ea6319918c8cf7015433d47a780e61f423d2c07524391e8603a912e8f3b18cc8c5479b80de33ba3c9c633209d1e462a690868f1f0554910478d82aa47f23c2c06f244d06ee31c81ba8ef718e48ac4779810a41a23b9c04703711da63198b028ecf18cc85d405f809e017a02dc04f00b50186027806080bb013c02e4063809e) (ReplayFast.packedGroup 6 0x37c2922d1d7218a1c6a69ccd390b8617142c19121091934e63ef8d390efa4912959c3390662147a958c54f22ca49d693a87f29907117c2308c82a55f17ac2ef844ea55b156c30a52ab86aa3b72954c33d0a3d4a9e0d68524a54b42b4928c7cf21861db492852a38bb210aa950ce570c354a7e3858e3aa53b18cc935529b8f9e185a8ddc6e50d8a1f3c84f91bb0c2d4a562b185072529496e92d842a8dfb158c37e52999aba10b294bd0f70f7216da8b2c60122c94a56303854498cf168c63352938b463302948c0dd1175474e20e85f0870b0e148e950a7880e33ac8538428a51f037450e528d81ba22a2945c5eb01fa033a944ce3b250f362c17a528585ea43ac30b50af99ee42bc35952838b3a330a940c7ed2159161628085a50b0949fe1aa85248ed3167c3b4527d8e8a1624373527b9a0e411a93cc36124ef06dc2924f519e8e3d5432d8f50a4eb476c38d527388de0e7a2ebc0dd0c7e34e438885d704f149c638f926fa13e09e25bec5f30bea2df26dbc5a31b6d49b62eb82cca4d71b943e7871aa4d303744594d398c6a34e20ddc2db0375499e31986e50f9e4422932c63324c717ec71452619a5a162467f525f84aa359292ec50111fd33ce6798d2ca4b7385c13f525982e604b292bc0dd02e63c6292ac0bf01e1494e61785a518694946215924f8bb209e267dc63919f535b62fa80dd1ad9493631985fb19e1477e8ef861aa4972d3c22c4b958c6618d45ca524988be240a900c1731b4128ee0538a3a9483029c52051ff815605e28d8c0b523fd463e1bf91b0a1d3167c87447f58b121fd26e1c3f51b851e961f887a48f430fb43d0479b804a1e6a3c9c5f30f2511d62538474a19b00b49004d8f8962463a6c0c589219935de16e87669aeb031407f4785814a1e12408c0711b0201cc6bb823b1aea08fc6c785e50bba2042728c6651ca1491e29a8002a48b1754246524388d62ba2920c07100e633da408c5350a96203a104c8110411216e31986371121204642d8810a47f034413f511582fe445242dc58710b618d42fb807500de1b2439583cc90b717dc2c3807500e6165443f863519fe34b4441484582ce092419042098412165c422824f106d082642d8597108a161c03a806f00e6082437d87011a5a217a91ec19b039548ee2df8dad0c3519ee2f782ac8007000c33d523983260712789c2d702e63c4a6eac5911619322690b8dd51f01321e253843a8f231e44644859d19151e462d1859f190d0e161c28790a3a73a741c2d1d3070948de01c906aa4630e6434e522f8826126a916c50f004148ae06290f4a45318342a25227830642040c052258a6a0702911c1d322794886256843ea43f04dc048521d880e10a2725ce4b0fad486e32e904d215929060168a40a39b062c8e6428589620a1290cc0d11aad36866d084d689d7139c275521582aa4852275c4eb0ca9372e17086f71b95485e09581251d9d48560578d94a4270bd426b87550e713f0e28e8fc2a4230554907c0b323794836875861aa4170f4c8318d5b06c948260b180f6a40f164c372520584a20bd2901d02f070640e21f3c4a307cd480609580a7010147fe016812901c547f635886c2948304ac52051f7878a02024ffc02d014e27fa8fac51f23e717ac21f51f188fa47be2568411087d2af66d685b68f1b0a0c3c647318c1a116237ec5070a3d1af626086fd0d790c461888abc8d0b1a1430d43878e620e1a8f4c71104fd475630b90c504f1474e1be837f207947460c987aea39f1fb438d51cd839a1eba6bfc4111afd472e6ee8e3a9ce307ec1018e70a39348e432b51c78d4e19f271ece3d23ad470e0e78fc2a37f12b457451bb8b9e09e21c2d037070a40e28dcc74d22da41f48b88007237946c61bb8e96a353141c2904e8d8bd6177c22a4e879d1a3a1a398c7310fad468e2b585070a49467624b84caa33712b469b519786f2405a4ffc12b13fd465620884ad1a9546462fd865ca31f166404683ea9cd30bfc0c24e5985b6431a1d8c32b0761395e3e790c304ed395672a8e5b1ca6049c72c4e559caa395c0948e689cab04ac0928e5493ff02044ff80e2800700440018bf2a31b1a2c8968368a09f182c159904ea3171824314518784aa0bd28bec41108a945d620c8454a2e7199c6f447958c021e528b3c609209d1e562688795209645962d1865ca2c30b743b3915f85e2457639d87f69d1b07347464d8985a636228acd0c304f1455e2528654a29b3d0c73081d71e55452e70b91d6a293074c0e78fb6a28f00441b851458b2e149a8a1c39d00d919ee33d81c0a173056c0ae90b8a28312940a85137864a0dd41b4512f81de03a434fc4af08711a7601c8068821f0b0c0fd869d021e0004006869e8d3b1b1c89d86f70d3a1e9c001807ea253106c19c85f08fcb056c05b81250fc944961b180470a4944863978782a23b1c04383511b8822446630885f0a10319a48404e1b8b9a173c70d5115895613e2886c41908b143a62c484b721d217542e6857d21f21972885c245072543a625b85890fea43a2884c5fb0c293b762838edc9ac3148428f804b1ac1440e2c9807d21e71b2439583d0a1df184422750e9896e121a86fc7c1208143362ce85010af942ee1698599011a08b2851c34b06b60082845c2dd05e5025e0228096a10f0c6412485b89c6717dc71950799cfa41ce7ec83791fb5)) (q (ReplayFast.packedGroup 6 0x118422f8c42991b3234663845d19bd5096230845f1909506e95f941b0cbd508e16b892e9d173f448a48e8aa8430124077541f97e20b7c5d5541d85ba506e16d8ba6a833318425b8c64a82f12ac96154158182030c2f85403a8063f440eb8e8aa82712c427d5411894a1262a07c26504c62e82a06ce310e35502e2f880c708a9502616d8db6a16f12dc85b54078842126aa02c58f1ac94de630b871b26f1500e0ea81df1cf950062c78e28a7ff09543de5275a4ea464207cc2bb01f14ff62cf909aa7f7238423088dca7f32594230894aa7ef167c47653f581fe11529f9c4b31aed4fc6319863519894fbe16e82f0a7db167c6d79108a7d70ad431453e9a2ba197a86dc2dd21b636da9f3c4af08754c563729314a7cb098c97393e388b64f6421d53e194922bfa9b2c63526c948b630685f10a1b1434916434d869a10fa9efc5d909114a062fd9280a7bb11ac69b53db8b3e15fa20dc41b0a1a4b8a87cc59f273e43e42bf52298bda48a29d6c77d1b65393e9d687068f6f393c3db53a18b3e4e829ecc0d1211d4f5e080814aa7ab11b469b45678ace09329e9c5f51d914f462e68488a5471b14847876f254518b6239862ca40b1b9439a9204a79f17dc3d485cf211d4f3630087a8962f18dc31a8b16a7974f1c17946f38de616fa9e4c1bd1fe54f1e6c58278a78b1404302859d278706f429c5121a24215f276bc2b51dad4f060a5814d277f0104077504da15a413432f4e2b8bfa38ac6c053bd8aba095491d433b88360cea926c5f3249941a62b49068a777093c2dc53b9867a468a9dbc41b0be14ed62cf934aa7671df4080938ea76344143a453af84a21ef26fcc2511bf14eb63be8488a16f0d0422e90b724394eae31b863519354ea6022814ea74f428c28f53a584a216e29d1c35b0a454e862ce8cd8a73f167c301865ca73b18cc31a8ce4a7371b943f88662a73318d437253978b3e09449a553958a0e48a29c9c243245145ee131908e8cdb19b48bd4b738a0e148a3b8cb730a490f2e21483cb0e561dc297dc63525cd2bf657e85930b162c3257ecc930b1a2bf25b9c64f27212b2e97d8b7315954e46049814ea71f101c829538d8b3e16da9c5c017003e0d929c4c6370c6a332a225c44b0be1425e25b85fb212e42b29a0c63526814e1e67e871104ee174c2e78cf0a70b4e142c5858d16014e16650859316354e0e31b863519654e06301865e955f15742a78aae811312c42ca801901120d849b34c7d997e118c63e4dd58b1237529bfc24f040d2f8e5f1845d17794df613185ff05114dee88b84509883310462953798bfa2e429bbc24b05e131062318c40a6eb2f342308bbaa6e725e44a6845d12cd251e4a3845f08c625124a3c94708c225825f3c5fb0bfe17f45f353718be61b929b7c5010b3a15fa5c1c6370c6a2e0a55ec59f15794db62f991de96e7164c5b9508f8bee423a9b5c6370c6a33429b4c6370c6a2f6267ec7d919f94d9e1e083e8a20f0cec01040e381c6441c0bc53658fbe1df4829536386620eea9b0c5fb1c7d4d7e2cf9190a6bb0eac874535ba6b6162c2c68b08a6b72ca42c98caca677162499d53598ab6186a9abc5cd09192af655e9108a6ab16242c88b16964f162459353538ac618b2582c58916094d462c88ad6a69f457c32f534d836209da9a5cdaf0e354d26257933188224cc2955c59525554d1e95f82dd22bd33fe67f8d80a68b06840dc534381ba49629a0c6330c6e334a99fc1b125fd4b9e2ff92e6a61f18dc987533d8dca1cd417a4b278b222c9a99dc59116514ce62c888e8a66f0cc41df4b058b1e164458252b788224ada99ac5fb0bfe2fa2937d26f0b92174c71f533382e6134a367c5f70d9e1b5484f863f0ba609e295bc46d256d4cc62368438a65f183c28785f0a64f17ac2f09326a65b18d4362526f8be649ba995c5f319e14ca67ef81d31d254c9e0e3854a99f317cc67c528582e64a12574c45b15d11e663cc90aca64b034471d526fa5ce1b142e7926ea64717ec2fe8ca8a64305cc845531f8942104c0258047087d357e2fb8d5ea63b0b74830531b8b1a1b9298cc5f70dc94c5e3408616a5fb4bf487c93109a230374688530b8e224c2a98ac7f126214c4e2fe92e6a6231694300865ca61f101c6f1530da13e4c2e2e78276a61305cc94f4e199c3210ba37fc6ff0f99346e293852106c2346a983c6330bf64b9a982c41921dd38163088e049bc717d46f14e579cae411a981c17311f94c0622f92e6a5ff098c13b51e9a3d218fa97ec5010b4a15f297dc58d0b162b1a97cc07d079d357e6af863ea5ef01f43738741079d4bd622f92f381ba4a92978c1730f954bbe1248228a5db117c952ce1b25494a7e16e929ea18b17642164f1da18a1852784cf091e3a049c76152eb82023422974c70f0e221d1431f85d108594b9e2fb8cf09abb35742174e5784c6395a972c50725c718342f852e1882e10e421d833125bf039401052dda18a186a96dc6331b414b662e690b2a5af05cc45b4d0d895a0d7c6864ced8e3e17ec67652d5859e360a969c0bf01d14b4658a84f6a59f0b7493d52cda346149a715ce2b0f594b2e2af85b6a593098c13d52c786aa363a962c16705e54b0e33286549b5736ac85652c18e021eda95fc60305ba197a95ec33907814aee306844ea57318d428085fd0f8a4a6a95bc609089d4ad631c8df18bee) (q (ReplayFast.packedGroup 6 0x1a1e16f85ff0aae39dc343871a9d0f10649ba4e77837a5242311c6231d0e39da311c62303a6073c7df46239f5e07647ea426784ce09e2180c623060153fe02780ad0f5553f6327865102991c0e7dc81d90e0553ee31d84a10ca953e625b919081c702cc0aa80e2a97712bca5d54f78072024aa7ac043012553ce2088d3729e310e40249088a9df355c253846929db012421c54eb8bfe3892a74c5f50bee23e2a73c5950a4d539605f80c309354f46257843e9d8f04ac0928ec6a48f0fd49234dc580560c9c1e28dc52007029402f4fb79f6e3f1c80181cd1fc93ede7db81db03a23f427dbcfb703aa3eaa8aec4b720961df49e8865c9a7318d469c4f7d895a110278ad15d21153b662fa86e49d973b2c09481251db13b2e765812b1ef93bee77d8eaa9e1b3af478381271e313c0e78181271e293bee77d81271e19538e75a8eab1d6e0fd40c5832506ea1ed2a70c375064a064c1fa87b4a917522c2df54d58b2235927dcc02929a93ece014805c9dc7165c8404e7180ee3b8c7388e7306fa3ee2738c1fb1ce20df47d954df803607d2a6ec02500fd536e168814c8e071c0c12d54d98a7617c2a6bd41501d153560ec805aa9a7448c26154d18d221bbc23254cf804a0172a66c07d11d5532e22d932aa99309ac16453cf8c664f3a196ceaf1d520cb475654c78b2e147aa62c39b0805479e28391e68f5f00ec077400b801600443d7515f9b6e09548af54c3928225ec0b988baa9830ce424e93630a4552fe1fb84d0851b0144029828c912f0a34a5f8051112d520633294808c5b182431643398bd6127419c83baa97f0a241468161237952f6472845f11c11e2e260811122661e2a71ac5a30a9e38d2843c2d50f72421aa44cd7d05aa5222a5dc41708710e1e1c38614a973107422a529d8be64a72a25c59f28960c74124934aa96f09ac09782d70d9646cc1645297a52e15f2a5ac04b289152ce332847b0c4d42a68548488a96314d4296901c952f16242c78a969bef180c6fb8766a46b013c91a54af8346072aa35c027016a0494055811128d60172a56c163241d52ae1f99136a9530fb41958368a94f02d40a9811095730e041e28ab8a3ff133c0ac91fea94b0244357c01907750c1e01386ae85f70c1c17d8654a9470c941ba8427068552861cc84dd07f9527e1eb809100320ee2a4bd4970e6948be250922ea93b02b402f50df8b1e437a9b0c26526c1526e85891d6a9330b5ca4954978e12524aa4ac0dd1c754c96992843ca9270994164549184d60a22a47c1010ef540ce1bc9032a91b117c3cc548b9b5a185a6cccd9900bd37ae6f58614a913092418c54878b2e47cc29254858aba093c2c8934aa9031824a405413811a504a88ac669222949e62cc92789a6b165469a545d893e5172a03c4a5280d51962cb9464a90718cca2b4d71894235c28f2c5f323c942e60a990b8a37301448dc516b8a6a371c8b581c28f6b14d43da9224a50f4a1c8eb4d5d8bea3572a40c4710c4d51fe06e91d686cb01241b253c7a192428685091d69a0f341c30b4c83a78e2eea63dcc8318f6118c65d51098b12163c65547ed8fda4422a3ec25d046151ee25b8766a8f303f4746547781fa1152a3ac0fd055950eea1c943aa8e717bc6a354718bc2178c067546f8a120d4428f410f8152043aa36c5270a4214241b2546ba2661a322a1c5430be12e4e168817f172551a625984f697c70b6c48345498c1e15225dccbb917c5519e0358112a8cb142c0da8520a8c705440a680bf1b4951861388120a8bf10840104bbd977a31c29dbc611276d081e0f38206a8bb1324684545b949e118c52b51df8ac2477a88ec1e7287e44742bf409d8cb20274263545984ca4722a2bc6390c6a30f2a2acb770d66305aa27c6370c7230b28e9c351082a10fa7fbc5cf21653ef60f289d69f6b18348e94ee98c9a0542773c63b289d3b8e7718ff71dd207fc7de4ee39dc607e41018ee69dc73b8c0fd8fb4a3930b6c16445a78cb200f48e485a6a8a70afc154545185ae2d02a27d4392231501e08b9406a233106488c544d96c21952a25c2d50f25027611e809d03f6195a673c01b19cd2d865b0814ca8930cc40104c01980230142308c1a9803117c60052678be6499aa23c3bf0a120cc429251c9847a4722a22c57903d950d66e6803ca6eb0cdc1dc4bb9a6ea118c5dc470b8e1609da240c7090f8a12041644b7d8bee2df2595d435165548563018d3a977b30fc16b8bea97770b6c1794421894a108408b83bb093902de05b921497732ee45dd845f177950de30794390be15076a0e9436a8870b6c5cd5441804e01726e7c5f51b9d45260d890ae9d173a2c73a91491f5507860d881e09803118c600543f83621aca6e7c2db1b9d50f61498454a86b33940f38c3ea04b50d4812543b8c22474a578caf308be2bc2678c5f317ce33c2a1cc26f28711f6e02287da963b0a4c2f84af995f22c7422e8b0ea867112422185f0a57317cc95c541188325042745d4331d1550e61388020a09b17ec826521b8bf6486aa1bcbfb05be2eca929d253186150d6814865b201d50ce0ec81cd1cf950c674a900303a63f92a17d0a3284b184420e82710be1323625784170042039421d4c7d991a509463e542d811a391aa15d0ef285318442f782a899f717dc67d4be397c62f4aa13c45f173931066208c4518b211746324c419882) (ReplayFast.packedGroup 6 0x147475c8eb506560eac1bc802b0689150e0e980651ca515060088ec304863aac02980c51d4a0914759823f1d5a0b0c11c8eaf2aa24c9c03880b1003a1b8c8d091331b3a45c2008d327018a3a9403880111d5e08cc11a8ead1d56150437185430a5245fcaa98e531d623adc755805307ea42140558ebb1d4e0c3c3f091af1d79150e0088eaf046a3aac0628ea5046e3acc1198ead0586417475b4541818a3a940088eaf046e3acc1198ead058608d47558193264e02c400e9183226607c408a85790a85004675b80111d5655448688e530036031c06487ef1d62031475280c70192006c14d854103951fbe69181df1d823ac414d81cb0a7e5362008d5572aa2004475f83f70fdd41aeaa88535239a3aa4aad8eba8fdf4c9c02980c51d4a01c48b8916d23b243f475b8535228e4892008c7ef2aa200540088e530b6641aa008d32700a60314752807122e23adc8b78010a64f0314752809902be057475f8eb3048a002411b82411d86394c7578eab03a63adc923916f86fa558a6cec11507da150e23f83c11d71150669185411d860fd429480710c1a17c429d8ec106fe43b48b745418a82150a18fc26f264e4cba000c155016200046ce956b063d560e75981651d7e3acc0b08ea302ba3a9406281571d4e0c3c0c294e189920482a4ec1d3293907560e681d51d5245547605185864a0fd41ba852906d61d4434a802b1b6a3a9c8c28eab0fc2555c757518580560c941fa83750a520dac3a88695046a3abc056805c9b6b02ac02e47e18012394c6918eab230a073c7588ea91b6a0c3c10ec21d04321f828c2ceab0a523ac46da823303ee3ab48c294e10af23ad4ac0d3631d7155fe11d8eaaa0d73b048358ebaaafb43f491c437b86f63aa2abdc02b1d6955e62978eb6aaef0f4c1ff55758d16018aaa8c0ad0012394a7dcc0ad1f7154461be8eb694733ab47548eaf044e07e451c54e387e63ada378d4ab098a1bc43a65233894e10fa4d2c39724651fbe1fa8eb68a5708ec756437b8a3a3ad20e2c52b06fe54441b74009801255447608243046a3b0c2d98eae80133aacaa88ec1038a3b0c37080651d5200fc0e8800929c63af20e2ceab04723abc75b95511d8207540048ebd1d76438c75a832506f614bc3708ea903161fba004cb071d75001e0b080510506001c8b880fb234200340e24007800e00244d25573846a08dc7558eb303260a0c35bc6b7038928f611381f903b228f2ab8c2ef0eae1b5c8ec817b05020a6c35f8ea31d4a03ec0bb80b12ad50a8e0aa81571d460a8c759556f81fe3a8aab6c37d1d76137475e556b82460462ab4c07322e1559e6918fb900b63aa4011819b0056008419a8eb4aacb0584758829b1d45558e2238ebcaac30e6c036555f861e3ac2aaec2951d61474603991d0aab74554aacc5b31d81555e0ea81cd03a63b047548e5322aa3aea008c53507ea45b48d0836b002248929b1c3d326c555561e98eb4a1db3ac4aaa8ea701fe0314752815d21da3acaaaac1531aea3a92aa9d5511d8207443708ea8aaa301b41cd8ebaaa9f14d419283f506e155366999492aa97086c3ed53778aca165c8d15031a6ee362c9a64e9ba0620de474d5373928e4dcaa13c46312c1508e45788b308be22e27d4cbe3284625025f1cbe312352ef6a0e8bbc975f50745d782db1f520b74a134bafa83e117c5d782df17e905de0558176aa93117c5ae845f01ba27c2aa3cc5913ee03745b154bda97a23aaaa2d14d12d1550ea1c8d46aa83238445080dd11b150c6076804c9ec33d841e28eba9b1b0c946c651b9917e232c06e889e9f8f36548dc800f06d139d673a8fc71fca073c74a4e75a862075c0e88e74a8633eac0ee8e7ca807500ca184be397c624228a6d29112090f7e1ef83fca0bf07440eb8e789f530b6c16e8ba09cf7233c4628173113d39be8a68e6f1cce074c7994e7381960462737d05f03aa397a311c6231cf63ea473786231cf63ea4739553f884e0dd44a2544385ba510aa9ecbd518460b5c62d553b8c1211b43134e7b8c46076c0ee81d11cf539be0ea8e6ea18b0374862908ea9230b6ca48553982e64322971c41125c554de0d691e8aa6b12946f74f0d81ba423a644cc891e193c5678a8d76a4070d5c92151218756162c8908486a0bf075c0ef8f2a83ff07fc0fd8f229eeb166482f4db18b2236c2785c07d07a1320e1328c829df315341bf92029c6f38dc77c4ed19da23dd40948f0a9f53075c0ef81dd1f513b361f68eccaa6718e40b9933c820b45b4a544103820604148954ed382523b4aa98c49f093954be208846908a954b609381789a37165468d54858b3e5212a95c5950a3d47ce256835d23e634d2a94c6350b161b9220fc01d083e046462f52778b2e0d8c93b5527812208baa92c50b036a34d2a91c6350b124caa9f4c2db27d22eeaa90c2db292e2eeaa8fc8ef2a3b243c06e88a4aa3717fc6ee92fea9a3534402e5519a25a1dda05dc0bb2951545e1eb83feaa2b05fc27b5513a3264332a88c0bb00c1543e2668400aa1b0f7461c550b82c2483a683c5ff1a0d542622f8974a94700d4a51550784ca079c16655058c0618cc16f90dca78718149e155039fca3dcc1419012aa0346d40f054ed83ca4bbaa48c63920c108861698220a5bb03448eb845b25b950eea768d369fab18dc3624fbf8b2e14827d7c4ad06ba10e273bd43b0041)))) (q (q (ReplayFast.packedGroup 6 0x7647548eb10a3a3ad41bc918506d63af48b6806322e2058475140239d5e03240258ec11d6e3aec0058ec3004603dc1ff8115043a0f0c1fa80091ca608cc756820107aa0f6c75c8eb50af20de41d991ad06d5087619583251d720b9475a40f7871a3ad419280091ca60e3475a802b06e60fd41b587510d2a03da0fec3ff022a100c2cc90808047008c0258ec11d763adc0048e5305363ae41728eb506f23adc0258ec11d760a6c75c82e51d6a0c940058ec307ea03240048e53009e0dac151916d046e08747598ea7046602ac0fe42e5871a55da10ecebb0012394c69181cf04be0874754429b9d6e012c75d800b1d860fd406480091ca60cac14d80ab1d4e0a741b587492306097c11981f71d5a064ca2242a387ea1ed40c982331d590a760048e5306e60df420184ed1d790a6e03a804b1d76002c7618eb707ea0024729804f046e097c758823303ee560c75691d9052315e40c987d285070a048768ea28403348c1888eb081ef36d407b40c9846a3aac0258ebb00163b0c29a8eb68097008cabc80091ca6012c01182391d86002472980c91d6e0fd40bbc37f0005012e0eb8023846a3aaa008c03f00c9000629e8073054602ac140804f000e092400081d91d623aa4ab8819b02ee008c02e82011d6a012c0084023800e008c0158eb500235124008417785de05da100c3791d6d05de003868b0d221c9c36e86bf02ee55ac752400185460a047579551000e557475982ef1d620a6c14e82911d46559c0008dd283830fd475e955106fa0704756807304023aacaab924684033af41be8241247a3acc14d8ea302c23f1a0e0d551038208ecaab8eaa83ab00a4aa8805f0d1619bc0ea41fd9d5a055cab441d59b22491cabf8eac83830df4923957e80c703fc22184491639002e17282391d5e3b040ea8eb103823a9caa880631d7a0e5c31284030ad613742948ebf1d6e538c0ac800a80c73b0411c8eaf03aa558472981c11d4e5544a8880630d261c142cd8d1f1a42091411f8eb31d5a08040fe8e1483ab090c75581d303aa394a0e0c0091ca607040e982e48383269475e9551047e0a0c756868b03820b961218eaa85070024729951100be00ac014837a83e3147475441c1800e44e435c828101fe3a8c14182451d6504561ff84a9080503deaaf8ea68193394caa88eaf047208d41198ec31d563ab429681d722fe1bac3a88eb706fe370a008ceb907da3ada003c01d00223a8c75b80c91d4a001c1fa83f307da3b0c75f8eb91d76125c1dc9067233a3a9c1fc8243047209147558eaf1d6601b43c68e52800f07047558eb700223a8c08a80f703e23b0c29a80071d6608dc11e8eaf1d5a555c8bf8ebb0dd61d446e3954f1d72418c75a40f783823aac75b80111d4602c404c95511d5e0d1411c823301ee3b0c75686bb0a6a55f20f8c1c11d56004475180b1048a08fc7598ead02c20a0c56e411583823aac08a8ebf01923a940088ea30162125c75c807503e20d9c76182451d660584172436783e2032475281151d7e125c75c847f03823aac75b80111d4614d400383b51d6615e411e8eac83e3045475f80111d4602c404c95511d5e0d1411c823301ee3b0c75686b523120d9a0e0c0091ca6070429480111d46014411a8eaf2aa208ec756807304823acc0b0917122da032475280cd01963adc691836f0c1a0dfc0f8436781923a9475b847f092e1e8475c41c1846a3abcaa880111d460904759816104763ab403981c083e317c429d8ec0822b02c40088ea303e248248a881151d56058c02885412ad214aa0f8c1151d560a0400884b301923a94066801b0e62072a08ac1151d5e3adc1b38ec30a6a004475180b1046608dc7568eb3050607c49044367822a08e4757411580223a8c0b180b12aa20d9c76181151b290d9eaa880111d46058c75b81bf8a6a555c005411580e608fc756400b8e9e002c1b840c9822a0324757411586ce08e476140c9aaa20d9c76181bf1d56004408094711d46056c75b80b1048a08fc7598ead05060b0c0648543022a0fcc23f8ebf1d76132c20e898886cf06fc75580111d46056c0388eb70a6a0fd42a28eaf2aa241ac2268e5305060d9c75945459d6e06fc755853500223a8c11995731d5911362a28eb6837f150422686ab003606fc2a146ab9d6e0fd41218ec2889b09042264541aaa214f611a8eae889b14a4759844d1d8214f42a0454587ea150e0088ea300e2056c05880fa8a833adc76183f500223a8c0ad807100a202c400e82351d5e554411d90850d563ab489987510586045423f83c11d720cac1b8444d820200442a6824328e248a42a285eb019d0d9e11b823d1d5e3ab4aa881d323a10d160088ea3046e3acc11a82831d5507c68879238838302c400d80fb037f0a040e540c98d8e05ec37b86c32342064c14187a7037e092c35f40119d6e004476182431d56150411f8ead0326005411c8eaf0a8607042978ec100a6031475282451d660b0caa880c7264e01c406480b11a4628e40f8811522761eac1f98ebf089a21920f8c01500223b0c1218eab04723abc2a1823f1d5a15040c981c100ca394c0299551264e0314752807108fe07c4346908507da0d9c75c8ebb293a418cabd41f188fe00447618239048a031411f8ea51d663ab416180151d5e090c7558543147215040c981c10a5e3b040328e53003a460c37481f10782) (q (ReplayFast.packedGroup 6 0x1d1e2ee85e50e8d3ba686a801d046e50d2240c6390901357e3198d5e8bb717d42ed4ecd859e51f2761c5f7270d3b062c490f899fb17cc67e4df98b2237e275fc5f525d12d863238b609d7b12bc9704ebb8c76446235ec6bd241d3ae62f985f717093ade02390be9d6b029ca964e9b81d203b40248d70860b07eca6e42f985f20c1432a4d8d86ee363233dc5e10cf53a5e75a8e9b06fa0dd474b4eb5a06e40bc1c08e9887cb12a42ca83f906aa0f92759d2d712791ed60b992128f3f1ed43cf4eb184aa484a6c2cd8526653abe25092028a0b14143364ead8b463852755c4af24851ede2d187b69d53181c94a824320c93a9e2c785b68357071c0d54ea58ad252ca12dc2b304b53a8e33482d1223e096a6d7cdaf0c2d3a2625590a49cd3101c71084891ca703449eb4e318a0e34d2340c6811c49383619e8edc9ba712aca8a4dd18c0e371e2b186269b8716c41784da78b221b126d1c10128b936768758bba9a77158c8274d2b8b224dfa694c58927d9348e06e842e940726442a98a029a4303740964cd599aa04245194ce18b3e168c6704d1f99c616746724ca98b3e168c4be4c47894616541db834f07d12fce62d80dd13f11ede3db85b6956b01cc55a4be3969e114258ec455017a4fd256ec55327892ace0248437211a03ba548c26504f50aae88082aa948b3f3c1618fd6947b11b48604a398b1e3682502c5f51a2d267e2ff89898be64782379c1730de51fbe31c826b0f891f9631990da8fc31eec3b093c28fa717dc31986e50f3a4c1c39a84cf05e505864eb91c902c23642344c5fb04ca1acc3c6870b0e0e133c34447c184ca18cc32993e28f6b1cec5dd47a19bee1fc43fb90c30e121cec3d091d68f4f180c16e82630bee18cc372863f0f52423c38a87350e4a12dc69d87a197761f948e4478d9c6234523acc4631a291d3e1cb83fa8e63039c21b91068e4f05540bc4705a4f23b9a37bc35529cd1bae86387f10dc71c243bf93df059100161f880048d8f22d435fc96301ba23fa04dc4650eee1d6489686db06d2028404d81788d770fcc26783692a321192355c7490d1a0da404d805c80bf017c34591390d721aac60482dd17d91aae16b82df188d1a4e1f784cf098116861c091ff235636d2183c0b5060d15161f78da68a870534020814a8a8301d4766453d809e488a29dc1e703a914ae2bf8e0d058d113628f850926cd11260798dee87ab34a486443cd808202421dac3b508da261a1dac985095a0ed44ae84a1075625ca1dac3b5079a11ac4a743cd89424d041e68589086a116c1ea444388b64db21eac4ad0942327c2f9864f07aa1b9c67c874b0b9a12340848c1687ab15342aa851f0a0e32a21e6c4a12682116c1ea83cd12e50f562c584a70be6477c55943cd89424d0422d855b0b1617cc1ea83cd0886173467c44438b163684093936487ab162c2f987c0876b12849a08a31076a11ac50243b588da28cc2f984ad141e162c22d91df133d0e36a0e8bea86f718e4995436f8b1e4a721b6c5f720c10dae1b58ff51f9a073c750436ba0be3a240ee8fb086cf51e4592435f86be48821a2c5070aca4e8a196c2d302950bbe8098ffb05863e3a170c5fb12e50b6600e801901d10a8ea848962853b1924328831885370fe4836428392a2255422f895a84b719a41688d2a843b16641ff420588223eba100c0dd229610ba0fcc59325ed07c610282e704ed07562c4936e838316742a885b6837f165c2924189a1621d9a0bbd07b267d05860c4811081ef192c324808f07d103262cc942c80c717b42ef82a880970f6499b4023815e45c2005cbe31f520b7416f891c80130b4418e40078c963ba2002c3271b45000e1ec8dd080033adc002800700160a04ab780630016012c75980091ca6008c0008eab03a63aec06495510006058c0aa8ebf1d4e3ac4ab68e6880173aec0048e53004655440008eab03a603240bb800b1d86000c1bc8eb51d8245ac1728eb8819314d4064400587da0fcc75c80051d7d0326297800b1d85001675d80091ca600141b983792ada55541fe40059d76008c0008eab0012394c0e99551248e3b0c005823f0a5e3ab48bf86eb22721d44345836d000a5272031c02300023aacaa880631d860fd40df40639d76008c0008eab0012394c0e99551001614bc1bf823f1d5a45fc89c95748097058414140019d760904759823b1d5a090c76180232aa20024729800106e6012c754806303be3b047588397071a3adc75e8eb5230a0702031c37304863b0caa880091ca616cc760838d1d6e3ad41fa83250056463402f404b80e6013c01481d903f2063402f868b0d2619bc3828d9105c2096c16c85a10ead00061218ec30046556475b80012b0208ec75682431d8615e400082411d66008caa882490012394c025851d1d520cb40ea82ef053a3a9a025c0091ca607640f840018012394c75a8379009608ec75680230492000491e8a3d1d5100060048e531d6a0de4015804b04863b0c1fa823b1d5a01cc1208eb300460004753806303b23aa475881c10c4a13b48f883fc80c755440048e532aca48d2025c2431d860fd411d8ead00e6090475980232aa2002472985290a76018c75c82e51d6a00ac192837900962fca031cec31d5a01cc12480091ca615e4195804b15220de475a851d1d52089c0fc8a44809714a41fa95510012394c02780071a46) (ReplayFast.packedGroup 6 0xb4c26984c900be163c20c82cf0ca2033c00f801d0032142420f907b1ac25124312874f0a4a0864464893304aa3ffa067c2d300be03b4269865321b6116c0c486110b1e106416786470c9a19444e094391dce2c9415580cf0c4a040424b8a41035a223c28b83e90b1224046268c13037632b2520c6510a4e0cf41698589120222dc4b282011255270632982d321b606243088419002a06dc83d89c10bda0aac1dd862506c2539a4e0c2cf09a61324169845b0312163c38288c912aa22b4499871f84aa1ed2269c1890832194c1698d09169e3522143cced28b106260c4845b00be0b4c167828713822eac26982d705b6274ca9e80dd254a0e3423880ed030e530c15a8f1089a70b3c169858f00be06241438bab13820bac32990db08b6193426981671b3a1334a2e8b23099211c427c8101057203b4a498f711e8e1c7caa281551482476c7758d151c7a0f5c5e34d9d89a60b3c16994c309a62eac4e082cf05a6017c0c48287083211fc3298d9d02e63bdca498101093612cc3d088a49def0b4c4e088a51c7b1c2439a87250fee370c95f4d9d84ca11fc48987a109660564684810129321c7c392909f0e2e1fdc13c9215257e1af61fb86bc89a70b3c169805f03120a1c5d582651382116c20c847f0ca60bcc39a873921861c243aa827929260404a2e849b0966134c6ce80dd14521e844e54d9d997e1e845e64bab975623ba697cd9d1a292eae16782d300be0624143845b1a5e2eac4824d2f831234bc23889029a5f0b4c167818711fa0b4c4518189138205cc16782d300be0a1c16b82eb056a3e724e0c2cf138223ca5d5c60305be194c94090ad09661f3c6848709291d270616782d300be0624143845b0832194c4e082cf175624225d9c56327d52eae16782d300be06241438bb31a5e11c4638941d175534be3298bb31a120404169805f059e062414382eb1a5e316c4fc9291298637de8508d209a5f0b4c16782df0c061dec39287f70cbe166c07682b518ce3d425d9c2d300be03b41678189050e0bac26482b517660b7c7a38c67a51a24d25d9c18718b64a4487c4bab859e017c1699547176609943298d09020249c4a6449c198ce27049798baa98cf17fc8568e3d0f9e1f345f9870920960b7c3bd8d2f0ecd0a1e32990db050e2472483c6251e350a1e143890711e130f64f38c2325ea30fa483c92f0422241c4939309114d0a1e175845b08e20ae41438b2d173a2e9c537c21125490a1e47880ed04c6084477b8f47050e0b748528c3e8423229c06e89228313017c16982cf14de062410886531f3230f40a4c589029130f65f18589187a240498489e297c7162461842118b122fe20c4ca6f059e194c169805f0b1e3e6c7cf821105be31245ab89eb17c60374259818923ad084653782cf1f363e7c16f826b083208442ef8e8d1bee113a108c05f059e194c16982eb1f3629bc7cf82df0c9a3e6480886511f4235ec1aa82b70a4a16b410890151ff215c46334fa180be0b3c32982d305d63e6c5378f9f05be3e6413584191f42182422784551bef12cc07a8df6a0230b3c326860d2556371c7d0c2b7188240427cfc58918dd3e6e169805f0ca629bc5d8847f17c612cc3d084c90b1230f23d0c2d704d61e846bb4eb18b1228c2537ca6f176316244804a6f859e0b4c02f8f9b0c9a29bc5cc8b9d137e05cc97a8ba71af62e6c22e8eb114bd29be16782d300be3e6c5d88bd5176a274c06e8173250e09545374bb1859e3e7c2c48bb09f3f0b4c02f8f9b05b6099420c86531f4243b40b980dd2a420bcc08087350e66126c384904b09662f447cf82c6a1db16244e74fa185b6099413c8c830e0e05cc82591b305920b1c080849b0966273c7cfc5710cc53e6e3298f990b122f827ccc4c917c530f64808cdd146230f45f48cc504c605cc06e82d727953c4e5a784529cdb12cc9754caf859e0afa651c60929e6115260acb75141a30546278ca321da32ba02fc65305a6017c1ae83511cda356c1dd84489cdb163c02f835d0ca60b4c88f83510832191c22d8e6d088a3c4c2f88e73077637ba789c4b306ba141c4ac895d12b6255c2d2921a9cdb194c16990db083211643298d0902020b3c1698469030e017c21b845b06ba447c2c7861105d624cc486895d115a256c4908955259e3c4c09594b680bf106416986531ae210fc02f85df088a44c202fc65324060b4c88f8419087e35c423490db00be39b476ac2d30c8e49dca6b4e6d8a0e15aa02fc2d3059e061c32986470c9a1944293851f111e086410886a90bbe141c15f919905560bac91e94031cf63e7c76a8f9b1f323e847368f9d1f2e00c41bc80a900bd44c693b94e501d12f8e20c8be31a11447e20c91198c124cc49ea846d06c6422422a510fa9363962883c125177543f616d9280a1f3530c78850ed82e6320a86dc447169e342274dc65305a6539474d50d1a8ba13249684d2f820234ba85fd4c9058e08ac887917ea14b38fc5a9507b82321272836c0cb023d0e1e2ad83869d6b054c75a506b8b224e921dac4af076941860a9946a8b4300ac2d0441f876e107a82fc58927b5081e2c68206a0bb01cca7f410f82ba043a1d8c3ed0761374e3348dd287bf13641ef434d895a0d3204ed131013940de05294cea0070094801502f824a529a6a2c46b1a89342e2508d0aa02704f41e64fc7873246627d8c41129dd))) (q (ReplayFast.packedGroup 6 0x30cc5fd89e516a205cc20f49b98c662df437286c50fbe1b9c3f8909f23661b4c4dc8c3317f627945a89343184126e64d982db1fee47224d9d54723ae2d8a0ddca33172e30fc66386390375223e2fb86330fbe46cc49f94591259020e05380828e0b26ec92689bc8d9f196c3e144d588320b4c925438d89aa2e9c1c6949289ab13543bd949918e1135661f8bfb264227921b3d24d25ce2ea2123c2d7299105864169492825b0b4c09686090832517426484711e2504b632982d3048e447c02682cf02c204b45a189af16a62d245a686331db205cc39a82f504aa2932096c2cf05a6013412381610ca6447c4538367184617dc1698653223e013431986e70eaa18fc36a873b059e2fc460d81730832422c5ce80ed030e0844788812d0e0a040422d8c151bdd0d9e3268653223e058445385f70d9e2fbc5fe8bf50c6618fc36483670e221a0c5f68567049a13542a687a18b463a9a367c64d0ca6058445385f708321b3c3738745218a1e8460783411af630123d0c5f70c7e1cec0b9918711851b3e06e86cf0c66174c61a827902e6496438781010eaa3dec24d41618c9a194c32881608e0b4ccc73692588b8f312c1a08c4282c3447c0b088a30c721c143d085c71db21cd44478b7716da0d9c5c7488fa6062eea2e3c63916fe2de416d817317761f2c39a87330b82171c384904b216639b48e447a18ace1e845bd8b7f1b3a294a3d0c6390bea3b6439a87f10f422e24a048b8e8f4305cca998bbb04aa2972382cb5716ba2d641b38d7b16a90d9e76c87970bea0d0422e8d5d09ae04ac8794161a23e0582141c9e908ba27c20b0c47f04ca17dc31c81611e1a1c120b0c8af04ca17dc31c8e330fbe18fc847888f209646cc39d80d70d8e4a4430088a905b61ea432f8661177605642d28160848f182402682d3059e193432882472a76189ca40845b29060a0c1b387a11056223e71981ad23cd20ae76c8735114623f448284d311e51e8647c85f70e0b37c431f873b115e551449a896109a705cc5dd4367924623c42fa821125450a0e169864d048e54ec02680cf0c12189c32990db08b6520488684b306ce37bc1d38282883f17dc7644283a906134c20f8905050625a220fc41f12c625d476c8d24883f459497e87f11db225921b3c2472902182432982d30c9a189c86d82cf009a033c88684b3290654ec0808c9506ce01dc10f841f11e624d46b688a8883f107c73d88c311ae548445f441f8b5a061c076841f07ce530c12a8ca91e89107ea7494832a8a1b1c98a91ec87cf3c6c72d81df1e1d0d9e24b865108060f9a123c2cf05a6013406786090832194c323836708da436c238862501da158c88685ad083e091c24b8e730be2144c2018cce848f12cc026841905a6194c6f78247074e134a20fc2d3083e1c142d4c5ed0555091e16782d3030e191c17594af0016376410a821f048d134e45a88b725fa22ea1b3c5630c9a194c7cc80cf0c12106423f8ca3089e11542598b4f1bde0e9ca41836709a616a462d828313f116a62fb94830fbe18fc825871122ca13565fb8c5528fe27ca269cb6516be4bf44804367a9060e9c1b3890109aa4bf45b689bd16fe134c5c744d596d62e245bd89b909a711740b993d286cf0e9c5a7836709a6135460f92fd183913561d384d50bee1e8416d93cd1bd231e45e7829701da061c6768dd889ab285497e8a1289a7520c26984d505b609942fb87df0c7e46cc39d87111c66475ca2c92410cc22eec3d4939b01ae054c81780af0c02058489d882b0b521eaa26ac9e325fa2782269d48301ba3b6484787970fe2173c132865d24a605cc26a4367a9060d9c61182652a8a423a1b3c5f729060a0c5188cff14590a0e2fb80dd0dce423c3a285d904ca10ac604845d186906ee06e8df0831317d42fb8a52819f19346bd405f950a2a2c9888a86809b19340268d7b09a6132425982d300be163c16780cf03120a0c5ba854d03760d9c4478c491816281c0b989c086cf312c1b38c0e911f15340dd92f513650626067804d09a6132425982d30312017c2c78419059e51944ec888e94831624649488f850626cc5209323215a1f5c3aa888f1265276632386511dba381413890a2911f0d9c9998c0e86cf2eac87e87ec819f0b4c329841f009a0624308805f059e194444783551c7a14942f689d907d6022c1b390db019d27661aa841f072e27641cd8def06ce0f5ca184e3d85a6062420f81b70a2a3b9a447c2cf05a60624329841f0ca2223c4ec8def07a6149c28f81b71c7a436c1b34e3d8bda184406749d98c222762447c04d0ca6191c326865106aa1bdc44783ea9b3b0b6c8af49d9969e39cc067c2bf0555013606781890c221064169804d169e1152026c0cf09a6132425982d30312017c2c78419059e194c3268def009a27646f48c158c22191c1dd943d2251013632982d300be03b40c484d30992033c328841f0e0a0d9ca3c81b706c2022c0268d1b298a0faa4ecc18701da0afc9b989b31f1a3e940928f4e936727644f589b3141e3054506436786ce3b9a60ac26518293586054857699db1a741eb8d631d2d325632986510d3a3564626cb0707d530562fd90fd1c7e302c06e89d897572d1c87e8b76819f134c264805f019e11f25baca0d148332545ba80dd1829270669787ed994a283c97a8c9683772d5c5a38b7716ea0b6c3f640cf8ca6) (q (ReplayFast.packedGroup 6 0x227a0ddc8af080e18dc384877f0dca0b1c243857523d9043645488b91a5e43f4085c16728d103ce266804d05a611c4237846901e6042c0dd826d071a17ec85687cf0fb222c445788a70ff61fe445585c10e121db439d812d243a037c13282db0f1a34bc330810d067e004e0578012871b287c1bd8a17025a2792136c633137626bc2fd932b215a0b6c3ec904d0e7616c433041bb821603cc2388469009a0b4c0fb81bb11f623c448182db02121bac25f84bd0bf60b6c4008d2f071a42b4826816f0f9e1c248e482cb04da15c455a41bb83760dec06e8211050e04244af41bb8376259c9b0892283774a944b8892d1c420994084876b23664722085c46908e2042c482896901ba4a944c3410b85a626f423882d308d201340858a1882c3156c9b6410b9162042c53789e4821704b4085837a825b452c710410ba5224a92009c2c9058e042c0c6801281e711a4238804d05a60b3c07988a908d22d9409692f318b504b62388c7081e70b3c16981f711e624fc454863316fa17ec49b8805126a2474084840701ba10ac68b876b0eea412c3be86d50e221234244848f2192340454884bf078e00bc0538576809b0b4c167804d025a03cc26481bb083e116c326865302c225043198b7d0d8a427c92689b2883f0b4c1b3c6530c8e1934328922709ed06ee079836708b61934329816128ba0404169804d0376107c1c69545050e084220fc1bb06ce116c026841e8b8322ec4518287114d107e937838da49a24120ddc2d3025a193432980f302c251745a784c9059e013420c81bb1a9203b417582b9283a3d1c1bdc96711720374481436781e60b4ca2e8b4f0992115a0b0c46921a2355a079c2cf05a604b402684190ca603cc2fc861105d605841b3841f0c6617041bd8687071a1d649f289be8eb31f04926438d8c6617cc1758f01071a480ca2146878be649342318687071a0b7416d8b2c8d0f480c4d8437b883e0b3c169804d025a03cc308816106ce17cc2fc837b249a2d0c597845b05be1ea46ad84b31d350dee31984190ca60dec9f28b988b83107c16782d3009a04b4079861102c20d9c2fc85c1083e0b3c169804d025a03cc30883670c1a1a1a2e0c6530c6610641bd93e51741107e16782d3009a04b4079861102c20d9c2fc841f171e0dec61a441f81e6184416782d30ca61064026812d02c20d9c7d485c086f718e4132841f06f51c16a288b528b8317cc17585c1137a0e345b245c18e0a2ff42e08bb48e0b17cc175838d13ce274c2e0c63927c90e3697882b91c010d9e1b38a3319be2e5c6388c3f17d605cc2fb875886cf25e4a0e863305d60d9c1c6893f0c664bc43d3438d93764bc45b14367857237fa0b0c0f30c2218342fc812d059e0b4c02685c102c22df438283670fa626e41c647d393ee1e9e4f287a713a10e36319838d08be33c21c6c7d313d90d9e31986530dca1f7c39a91b306ce26e43d484b31a1204041c6949319e2117c5f849b98c6650745d78cf086cf18cc372873525e2134ca0e8baf06cd1c163198b7d13721c14978941d175e4932382c9bb0e0a117c4da49b996c6493422f8b588b830b3c169804d025a03cc2fc860d0c2205842e08b8d0d0f2e245a68e35167117060798611059e04b4169804d0bf218340b08633281e17044ef8f0d183517060798611281e0b3c09682d3009a17e430681610c6617047868a271446272c34389968b8303cc30882cf025a0b4c02685f90c1a058465e8cb9179a1a1c54e416182c22e3c5148c35197e503c31c8f0c82c306ec5be81610c7230f45a9416182c227e45b28d1118b505860b089bd260228620b0c17319e21f2c22f953c81e70b3c169804d02c203cc2e0482b83b6185a2e0c5c12a8a26e22e0cb5316fe18e441540f382c2194c20c80f3093612cc09682cf05a601342e089c108b6530c4bd85f328ae3b224e0cd5b01a224144dcd2b5125d1d6631c82d70f9517062598a3319be2e5c6388c3f02e617dc13286391d92107e22d93d91ab50586079812d059e01340b08759127e107c20c892d0f82240a20fc6330ca6106424d84b3025a0b3c169804d083e0b6c4dc85c10bee42cc5c68d85137526e631989790dca1e5c99988b88eb318cc3298419093604b416782d3009a2df4362909f0eb226ce4d98bfa8eb30b4c026812d09661d6431988b916fa05cc85a475996fa18cc362909f197a2e34619947f144d135684f89b282c318cc329841901e6126c259804d0be613543728d25059e05843ac84d508be24d23acc161059e2474026875901a2356c22d924c8eb3058416788f304ca18cc026908e89ab0b3c49c816182c2194c20c80f3093612cc02688f105b61e720b0c653083203cc24d84b3009a1e7494e82db02c2157453b41618832194c079849b009a12cc2f986330dca1f3c3ce85fb0eb24c0416d81612406248a0b0c2db123d03ce26a80f3009a18cc2fd94cb02c1223e72c91e328b11356497863901e617cc16984d509660b3c026816108b6530c764897a82c30b4c5a7917481e70b4c26a80f30966040409682cf009a05845198cdf172e31c461f81730bee18e476486e708b61b4c6ad8d21198d058616984d501e612cc080812d059e01340b0479f85b618cc3ef87a92366173c8e441618c6626e46ad845b083e05844478b6282c305845c689bb266605cc3cf416185b618cc2fb8160883f) (ReplayFast.packedGroup 6 0xb4c02680510f82004c5968ba7173e194c5d493410ca212cc19791910eca1f3c861924f090d1d965d485fb1c4a297a243c4b3165a17dc3bf86e507ab121c2b78ba4865f1fc43f990c30eda476c13c827f0e3617640d6854d0a4e46a419e8ba3085a15545ce92031735040e2da82f080274d0408182db07aa12cc1978013221e27445ed81090f4e5162009c2db065e13340688d5700250cbe59b89ad07522cfa009c01301ba1f4c5e98125111d004e1328b7d05b6272440d881913a2271c2fd8e59080e035c06f87f10fe61fdc3b290c30e121dfc39d8277090e2eec330832f00250f5616d864d0ca6116c9a084f702ce0f540688d5716fa23bc3e989d10cf617ec9f485af0f951f4e06e8bcb021254821eac2db19062cdc4d68b3f021243242f985fb0d960f5482591b30cbe35442b8890082072f744e98b410206042413291d70e0e46cc00582c8820703446ab81028cc709ac861870904f2532406881091aae198a3e0c107059e36a23d4c5891db11e9e39187250e961fdc96c84888f3f0954330479d8b6a473a33dc2f321d61c6a331ccb701ba2e1a247c23b046a089a228c2db19060bcc39a87330d9a412c8638367970a43244dd421f8b6a4752083c10700a2116c02682d3059e194c326826d043e0d9c1c684b3117625cc4b4867b12090d9e1699544843f0b4c02f8107043e09b4228837b06ce12cc16d90c70fee1cec33091cf0b6a1e721b3c2d300a2116c1b34451820e017c16982cf009a014410f845b0ca6193422884b30719114616d845105b6475c38390c320961cd433186610b624f3a228c90311460ea447d426d9f62355c07480bd08a1087e028845b05a6194c136804d05a6193432982cf00a2116c1c684b3020e087c4829545117625cc33d8968843f0b4c3268653059e014422d838d09665204083821f00bd107e2b19480843f158c16d821f06de227c45f88d128fe42c48b2436f85b609548af86610d8e23fc111ce410e69087e4b1915f1195041e49788f10bee041ca40854d0c6624ac10ac59f0b1238520b7c5ed2515041e657805108b60b4c32381071f62355c07494790f51041e3268653059e0b4c028845b071a013408e805f01da229c3ac8eff06de398c7a6804f00e20b4c453875901da138c788816f024e248c496892500021184083949f042a088c10f950d1e963cdc7928f3d1e920c9c0c6803703b236621b7c2d301da013408e87591dfe123c03280390002049c788405f8c8e0b3c20f836f0f3e1e9c326865305a60134028845b04da355c0688fb100be09e4383871123661f643e988010f8227da400c2790e221f6438786d30e0e1df438d89f918c64324084816709ee12cc24485cd23a91f4e5fe871b17f51e9e130826304ca1f4a02fc79f06de107c16786470f4e017c13082630fa7446c5cc405f883e355c068836f00be09e23e0cc6118e20424a49941d0f53509407447a7883e355c068836f23ae017e383904b0a9a1e7c3238653059e0b4c028845b083e09b46bf8d571f621044328920328ca14841a8802104321aa41299425057e4b8c9bd81cb0966500c02f479f883e014422d8d571f622c9405e8e8c8d0f1624847436f859e0b4c329805108b6107c1368b6316ca0dbc2ad920316a90dbe1b7820516ad107e028845b0d0e107a3c7c10901ba37da375d465274d1a1e02682d3059e12cc49b893511522474203810909121e0484f947f11e5170608485c08cf7042420385c19c9e475a2a0c109080e42a4a6443a982121baa19fd473048219ea069d43901a5099e06e8c2082fb2cb44df80dd173904365a989e701ba308a081cb4113a603745ea40f398c62d9462d8bf30259034e30891012a850146266804d05a607dc07985c10c66034c7d88d571afe03a406880b1017a02fc0818d871eda01447ca833f20c6438ca86854109663e4c7358ecf1f0201d405580250f1e055435a915123261b6c041817d078e1e7c31f88f1124a1c441d482670ce1040e0698d5705a63ec407480bd01e6043402682cf0ca6040c2a086868f0b104471c46879aae3ec407480bd0822328ca9786110572408a2a0d067067d040e329864d1afe13f4a868d571f6203a405e8411194654bc30882b91bbd034e08680f3009a0b4c329864d03ee03b4343811d01a63c1c7ae807100aa150427e8c891e32527c10a8223043e54340a98f631e723c9c7a08f5907da0cac0c68037015e040c6e5454189c63d92069c2d3023a0b3c3ac876b02123e440c082d30eb21dac084811d01da0b3c329864d09fa3224a4f82150446087c7c08f931f163e247c280af0066063402a80d311e623e40b480d50a81034e02a80dd01a624d40b485408ed7257c06e88fa8eb308444784687859e03cc326865305a60e322e0c905021a03cc02682d30ca619340fb811d091e13f449782650b8225cc08486871afe03b4aa28f068d0f4d0483190e32a1a3e4c735921719123b3c02480e9016202f47b6878f0d6a464c3c283c7211d170649780f3091e0134169811d021a3e040848972891f0b4c167818088a31844a97410d85a60434451438d830213da086c0f3009a0b4c16786530c9a043219fc41108a106ee8a6812c821b22c445388bb115204340dd826d8822328a0ddd48105b609942fb88af025a06ec0b38bbb0e66412c2b18db7116906ee16d84f7096606ec39a866104aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b74283942e821b0b4c017804d0026042c07987d70eaa135c1698013059e530a085c825104e286c5108d2f21fa12ec143816d02ea02d40888107a2761eaa081c507037d03ce25b90fc81b715844cb40d5a92e0bca05bc6392a6638cc31f8cfb049206b436a81e5044e01dc097405f81a2184c009865300be116c69b937280bf0b4c06a80b7005e099431c800b01a20134329864711622294455805f115e036c3638507113e41242b087cf25421db40d6921d067a06fa06dc4070aaa4ae445b405f882210fc8e9919506c622b4a1c8e05116a017c45b40d581a2002c0178639016e037402680d502e60b3c00982d3030e184c2f986530c8e036c0798507057e3e9423e841123a64b8c93b906d1ef20424a1b891081e7034435f919512ae36842c5897c81b7392c86540d58ca6191c4a2890b23a64654208843f12860d8ca1c8e051292017c4a540b7805e004c02682d312d622cc084828712f501462c4936c805f0134329802f01a2014469b846b01aa104405b843e81ab18dc49240b7923e156c9b6858f06ba2482028c04d00a22d2c31b82d3135e004c5a6802f059e24742f9920105a60522028c2d3005e013402880dd13ba18dc4c7855d26da16244f1405f8b164c4a028c2cf123a00bc16989db0026306c0b98a730aba48348c3402f85a60344329845b1a6e004c0178211169100be22f89df01ba2d32005c2d3005e229c32982cf05a600bc48e828101a2004c3ac89271a6e05cc22d800b24f500be2ff85f30026013416982cf0c7209ac01780512a9202dc1b9932b215a548c2c787cf0f9a1db4389805f051a035406e80db16b621545ab8407243a4aac3f783290a0a2d7a05bc2cf05a6004c01780512a92013413585ff0be642b4a9187cf0f9a1f5c384876d0e261d54146805f01aa037406d8b5d16b621545aa8109080e487484c82cd0fde0ca425a84b909ae06640b8912a80bf0b4c16789f480a3004c02682cf05a600bc31c85ff01a2194c081932b0b1e02dc208805f00a102de1408c5318a227b405b80f28207194c16785f308b634dc08187cf29d62a02081c6e50b12315a05bd41f096e0ea202fc5ff215a1f3c384828100be002ca64405f821224da028c9ed1a9627aa017c26b0bfe07dc16b802f208e49ec6fa87cf0f9a484438487130d6a410c14491830326548c0f6402f85ae09ac31c85ff01a217cc00982d30ca607dc22d8d37005e430c38486e5208653240288d0705e637b439b873304561c5c35a82892306064c0f685730cf2109402f81d125fe23e202fc04d00be042454d405f85a62652028c2d7005e1c24a648613024a508a017c2d704d618e42ff85f30e2a1cd43e791e505120a2c17886170a9e16d441690be80270134169805100be1f049a08013021a02dc0688d5716fa03d4081845b05ae0adc329864d0dca00bc0b384f709661e748b0402f8bfe0b5c01793e8820703446ab80f50206453450c4103a68203446ab8b7d02060b5c135866301ba1c5439a87cf23ca2a92081c2d708b6194c3268103137a2e1c5bf81090a825324259870909ee1cd496241038bfe0b5c22d84cd056e1c2482194c9020626d44db84070dca0b142b98900820709ac2ff90b9021204949f48f150d7a37b207ac0d11aae0dea05bc01300be043416b826b0c9a194c028845b020e1f0402682d301ea040c13c87072186412c38991b30e6a53249208cd50c06320ca0d8d77242a19841fb80b682072e5c5c289bb02121dec39187250da61fdc1b3810b1aed03d6009805f021a0134326865300a2116c9a087c105a617cc0998267020605f40b384511bda12cc07a845682fb17fc16b826b08b613dc2598e590fe61fdc8ed87170e7647942a7817c856f194c32687350fe20bcc0858e5882070b5c4de8b870212532439287090c7e1cd408142678bfe0b5c683861702ce1f3c3e684f70e12412c25994c91cb226f40848b8682fb09ac3f887f30e121c5c14490bf051504ce2ff82d704d61f2413c91d50e0e1c44861871323661f6439a937d23ca153c85f410d80261934329805108b6041c3e0805f021a099c2ff813302fa2d4c13191d52406156c604417d9aae10449bd84b305ba431c8e787f12186156c9018e3b168904ce02f80130c9a194c169805108b61f041678107021a099c026865116fa05f4076813284cf30fc5a8929f1c76059c38384f720964fca0bec5ff26820b74382953d185a098c2038e3b23aa1c1c387854d0cf21d1427f92a9085904ce3e0810d059e041c17582b71e8d043602f80510f82004c026934105a603446ab810d16fa0b74301817d0266197c3c987f10fee1b9439d85b527dd04ce16e8133096645842d991ce8267116c329864d09ee04cc0b387ca82fb2d4413389e48267116c329864d09ee059c017c5af1a0d004e3e0810700be014402682d3059e004c01780d11aae05f2017c04d020e0b3c169805100be1f040098b9f0c9a194c22d8ba90ca24d045968ba7090e0cbc25f84bd09ee059c01782f50e6a1cdc86191db04fe1c6c0d6854d255e1482017cb2d174e17dc5d49341005e1f6431f85b50e3500be5d48b2d174e0b4c4df93410daa1c44099827f005e1f3c38d81db14bd00be430802f03ee02a42bb8b2d0bee19fa197c32f232213dc0b383d50e6a1f3c17a85b30e350f562fb90c30efe1b9413c85d907a9121e02f8107059e) (ReplayFast.packedGroup 6 0xb4c167865300be042c06880dd27aa24d2085c12d126a11b4a79878480bf03cc06d8133023a004c16982cf00be475c08487070e1e46cc36994592986432202fc0db023a004c32980d101ba4f544b0811d01b603cc09981090bee18dc009804d05a60b3c0b9805f021504ce08e80db01e6004c16982cf0ca61934099891d0322034406e93d51245064649385f70c6e05cc2b1953b01da061c78d805f80be48020a4d4bf21b104ce306864d025d047616788f3002623f406d864d023a1834097c45b1b8d047638f88be821704740c38f811ef218947c140f3809a0b3c49b82cf00260b4c326804d01b6061c2b3865112d623340b9856323ce54ec10c80ed04a61dac1f340db809a0b4c458801305a622cc06d812f05a6002c45c82d30ca2228c07988af0c1a194c0b793d481e7042c07987970eda487419e86fc81e703cc085c45d115503ce26884b70376279a06dc2d3001622e432682cf0c1a2eca05bc5ff23a9002e08580b701e6099431c800b002601348eb87070efa46cc06d8133029249148ea85cd05c204248478cf7091a15d466e41498ab6042a099d1d70e221f6409940db816e002c079810b00260b4c0a480db248a28a20a4c0b7001603cc8eb87110fb2042c099c46326b1042e05b80f30016013416986530292042c0998191240622aa0c8d1d721861cd438786d309a654e46408653240504ce05b800b01e6042c8eb870f0da6052402682d3026654e40cc4133801602dc0a4810b05a64bb4079813323ae1c443ec89fd138e04bc50981911329066697691d721861cd450884d3196d042e02682cf05a6052405b80f30016194c08592031261042e97691d70e0e46cc3be82650c72423c62889ed0212042a0a4c0b701e609940058013009a0b4c167865303ee05246218c5d13e221e4901810918a6101c8eb878f0e0e1c3c3be91b30da61d146758489059204c421683ef02ca029c5d64149802602dc079800b009a475c38887d9029206640848c7f02662f5c0978cc903222a9a0ccc0b7001603cc8eb87110fb2004c1698a010266272c0978a230322265a0a4c0b7001603cc8eb87072366004c1699459033205245144199816e002c07991d70e0e46cc13282470026013463f82e117ae47540978aae829302dc00580f323ae1c1c8d9826528b21c3c369877d0c72004c329908f026201dc642920302920f1c6758cbe829302dc00580f323ae1c1c8d9826528b21df4009804d05a6194c90187ed0ca619441aa844d09f615341d3935723a903ce0a480b7002603cc0268c250c6e002c3299203180a156c5f1817d8be646ea0a4c0b7002603cc0268c250c6e0b4c4ef800b0ca2306c9528c01029215946178a770bfa2f8c714414997c617cc362909f0ede09fc86281ad1a6103ce02682d3016e002c079817d0292117c60c89db0c6e05cc0cc8b9d0bfe098c944821f211d06660be82d301e6002c05b814908be276c0cc8c1d0bfa29cc2ab825525090666079800b016e004c0be8149025e30020a4c2d3254a276c0b9814882fb03cc05b800b059e4bb45f840f3859e03cc48e416f8a0e3b52079c2d3114e02dc005817301e605260a482f51b561cd42e79158829349bc2da81731c96186a079c65308c6480c48f40b7805e004c02682cf001623c447d88fd11e6042492c86d30e72134c482405f8b6a1ed2017c2d31145002e005805f009a0b4c05b802f0ed626da05bc05f001623e2017c01300be23f40178613059e492447980f31209002e3238653059e0b4c02680130c260344005802f00be104421f91d306c605240c38b39166e0ae44d68b2f02e6042408e8f7880bf002c068804d05a60b3c329864700be02dc208843f23a60d8c4848149a872446c592811d02dd042e16681490216122a05bc2cf00be02dc49a41498aea315a085c4b718b502de167804d05a6017c06e89ef080e004caa4802f04ca18e432880b7035a042c2a6861b0f9e1db490e833d037e141c4fa92b913e5042e29391a90a420cf44f984ff0bfa176a05bc2cf05a6017c06e80132a9200bc3c689f880bf042c06e80130ca6034402f93dd005e002c2f981491bb61f3c05b8199179902de328805f005e18e4026865301a24f740a48e33035a05b408585f31bb61f3c06e9533016e042465885fd10562a6a0a4c10b01ba004c169865301a2017c9ee802f001605240d686b30e22430c3ec873502fa066426995448333004c54e812f197206462fe85570c2d05f606e8bcd14ca05d60b991868293194402f814902db15948d4414982160374068805f0ca64f740a485891542155c66041498ca64f740098589154216240a4873723b6185c2fe8cc08293461c2c48173197504be2b2812e821b3f1480081cd1fc1042e068801305a6194c085845b1a6e0434514845f14310436068865308b634dc017804d05a60b6c086845f0d1226540a484b71421052616d8e59239e1fdc39d81db0cc104362fd802f05b6004c169805f04ca002c2f989cb132e043438d854d0aae04bc511410d8c721f3c3e687090dca412c163865f0ae22892085c02f04ca18e42f98013009a0b4c0fb810b021a20a451482db0bf634bc87e8d15209a12f43c6828702a61f3c3ec87090dca120439d82c7032215b433080af15690436169804d002600bc085805f001603cc4e9810d0c3642b42a685fd145a04be323865128ca)) (q (ReplayFast.packedGroup 6 0x250e749837f203524a60228b92924b1064916492383ce378c2ea8dfc92430d44646491d8c7218d45714909a8c20ac2483c2d31ad522ce1a7952a900308ec40048ab8b1e2902453c043008e0542447c021164a4eda402c55d100921e620e87a68e3f0d4438f46e386ba54aa163c4af0a9a165416394e701ca1b8a430cebb0a16517a423c4ab0cd24272416c5890b222c82415c5890b1e329a414c3bb1645209620e94769037030ca1047ef8aba1fbc40247c9803e1f2240cc5230a4e17ac84946eb8b2e1baa402c54f11a11f06995924d0f811f2600e801921ca165c3e44801846a08a217bc2f7108d1fbe2a6860f0392419238fc50706c61c7a371c54d28de147c2f585e50bbe1b8a3f6c7a701d11cce399803c8fa755042c691ec8f9315348518b250a3d1f0667e85cf0bfa1c4413b8b908f5703f415847a78c2251da3d1d43922351e5e2f687968f3b094c6ac85268f2f177c155478d8dc20e823c2c0dd14090d261a48c8c8f03069c1144767893e19523b2c0150125150e2a1809329b5112625084488eb31044235843c8e7317c4322843a8e6f18ec20985f08e67471c04e471f882e50da38ac00b045d1c1623088f48dc73adc21f46bf874e342a35ec4c9260915263598d8b0cc1071e0e385488d2f343496f46898b6a484a343c63321b91a06124948a8cff167c75345af8b6a16bc9a346798966197a331c4691afd197e2088d5708d24dea326c2d30c5b0234258814c8b9b0b7c82591b30ece12cca648101245d171e334817f001115de0bf8ea28aeb3bbc81083c5202d15ce090814e8ae30484a6d456d83ce16740ea92c120d5135616984d48acf09446d7456184c61a1a2a0c5411155155687b87a28a83037447a45058a9a3852178c2f103ca092485d44fb8b324b5227bc2c11a5513562cc808d045d134e22f936c898b17f44c444bb8c6a18cc64544b986c6449421f44b584aa1a02249d2ad0ab636b47534489864a0d0a243c26301a24752240c5c90ba237aa23cc66905a24602228c58f247511367958e61039e3c8a216c5ff29150fa62508d5287cf165c11043d5899244320a3c14b1b92051a1e3c59d120102de13180b687530b4c046859904610e361698597282d0dbe04c805c86cf129c9014347886e5082197c5890b3a16da194c04927510bd674e903320710b5e2fe85ff14d10b36135826516710b266f98d64858f16541ae84ad23e909e675f82790ba6176494c40cd819a4e42162c56906ae11e431386490c9635e215cc4af08810ade2ef85e108f23472145d41508663ada144c2891c6d049e1458129024e3c5a145c001024a3b6a144ced10256049476242878cd213da141c07d0001099e120803c848f04840a3422789264dd210fc417087d08669db8e768423109c01a834683ff291c1288a8883db127c33284c90719078e885803c837714042ce912083330f8c61c41918bee03748f4416f8ad218b20b4c23b047a0aa2097c46108be2bca096c1ff0001047681f85b32011035606a814681e7097c7ff40d5a282439a067cce11a3d020e1d891ad2951017e8da81e2809b02342cc9366805f3ebc2f58d348027040406a400b85a6002c02f88b90026002c02f89790016017c496805f001601344b8802f025a04240b9800b01e6017e096802f00be004c16982cf0ca6193408e8083019e04bc0b489230c9a0b3c169801300be00bc0968653023a020c067812f02d205cc084952112d105a60b9878f01ba05cc0c380ed1e2203740b988c3125235ec48f845d0ab2241c92b412f825a0b4c329805f023a227c453836f1175033e02682d31162194c169811d009a257c041812d009a004c169805f005e0b3c06e81730ca604740c380ed1e22033c097845d1e32189478d896d0ab22332097c0dd02e6300c6418c808107013400982d3025a00bc0fb896b0ca6047449388b312c2042420380dd0f1e51fc0b487070e1e1df48d986d30e8a33ac24494591a0210b41f783c50062020c26287890d2d04b6017800b0026013416982cf0ca61934328812d17ea31744f88c65021204746298d7b28fe037420387070e1e1df4369874519d6340421683a700ee0cf41f485c6825b04b402682cf126d04b632982cf0016017c096812f18b231a431b802f0bee480c622855102de38542ce8c6c82df1624636412f8ca60b3c169812d023a24d2096c013059e0b4c017864d025a04bc48e816f1af60a0a0b7c1090f1e51fc26793ad0e0d04be211800b0026013416982cf17f627dc084812f1b6613543c0412d859e0b4c017891d251a04b2085ce171c4100be16788f300be004c017810b117d04ce47a88fd08ba23e2085c255021504762089118821723c447e88ff02e60bd4399904b2812241206dc46d0409017e0058013009a017c0858b8d170a036c25b8b9681b7002c02f810b16a2036c0268b8502120b3c5b18013171a05cc08e86e31b2d04765a88b6305b62e5a085c01300160b4c026805f01b60b3c328810b17f63184084811d2a8e31640978db30f02427c3b78a911c4206b40b68c40825f5064638411d859e002c02f810b17f6036c0268c610212004c632860d18e204742c78c4f02de465208ec2cf17f618e42fb8cfb0dce1f7c3a5915d1a3215e4636410b81b60134005805f12e224b4084801312f205cc079d521130d017e306864d025e04cc08e80db01e6) (q (ReplayFast.packedGroup 6 0x2982632ca3f18c928d651a920714a131961fd8e0926d9318e0748d568cf3165c11844b9894e480c25c845b0c260aec2538a850cd219e41678d6b0bce044c6ac84388cf312e422d88050cf2274e1b28d5a8cf32c149a089d30cf1318694e88d68973129c90184a7150a31741678597173230f4a2385e70bca12e40df806b187219f4353823098bb2c1440289f698b72e549b6436585b20d9253fd29d26da18e453f4c598b12163c63a846319412b662c4858f12b119e656c85f30dca267c3f8867917912b664cf8bc493a74d0462d85f3133e1b2470a872b0b3e274c62c8ad898b717cc4cf86c915ae273c3958c588cf319e49af4c598cc60cf47854c5796e2118c5b34b11a7561b92580c5f30dca499c31a8cac94331db43ad85f30dca499c2e88429162228647858c96958f2bf42c78591134e348c5634aef8b1e16445808aee98ab35647454c4d88522bf49338c4c98a7117c4bd4c518c2217c422a8297007915fe5e988ab0afe2f4466093c31541313e61c8ecc989b316c8228b1098971bfc56c4c498ad646641d6833493f327e44a74c4591a622f4468853b1185265e4cb846115f9310e2b58522987b19a43b34c358b124d42619c461243930c624f849a95bf16442c78ade95db162499c438587f60e120ffcaed03fd30be9b684c50545194e35286530ca243ec6264c2d92e20eac4ad4c25933a2a6403e8a46984725dc4ba86ff12252bb612a8aec981716446054c21869e2a42004c2350011307661786ff186127b602189ec973b307460f86ff1739306e20387c4937b4db44de8988982b16741d58a168aab0eac2aa4aed849e2bb2553c0d1043d15566c0855515b91bfea7586ff15b91bce12a86f28ff71fec58588ac843f2a9c10f4c09846a09046044c0b849e36ba604c183063928fe2c8858f147d0136258804c980b16449d74c038b3a28825fececb1e0600025fdd0cf26cd2fde0968f2097eb131494e898097e7499c67c8bf18bfa26024dec5fd0bfe26f25f6d36d17d7118c4bd4be987f638225f1cc91212e323a580c46316012f7e4c1859f130d2f365e688b897bb024c2b94bd397a6167c9494bd78c76455a5e9d28319891f1e31987c6979f16445884bcd92f205cc49f462b8cca18aa3b3c63b0ecd270631989c08f6f18043db4bcb819e442a22cd117099611625ddc5e30bde11625dac17f0af62ebc2e386591767091404f4baf82a6055426190f10a8d0ebe1d793f4975b1e445d5c5ad06d50a261448e5497530e0472a4ba7837a22d21bccf5706f23d6a5d2cf611ead2e8e72e81cd1cbd2e8617f803c973710e4327852493b7235423188ce85130a240e789da9733129c8404b879d020dd473f4b7f9d060df47f64b7b9d0a3fac1bc8fee931f009c012800085eb263c17a49439286409a5bcd01b232e3a4a08ec11d20792dde54c83ab15552dd60f38a2096cb158c82d4b63a03e3f9c297902c8707409c7498383202d0c86190823706351f863f08ea696c311bc35e4b5f8c7612946b547a3964a1e8a5acc36301ce0fa25aac6ff0c2d087e8f9835d095a16548e993670086087ca92808e96a717f42fd89be96a317ec4824b4d822e00825a5c58f17892d26a2c910723ad2d162c88988968713fc95341f9867a07e259fcbb708c62f0a597c9a901ba2c32596c34109752c869f889889617163c75384d709a216fca5f8159224d2be68f9835d2a4a06dc10f4af78d3a39f24efc56513bd2bce28085a527852bc62c493709573184c2b54aaf8ad65192553c35d07d12a9631a931a953b18d454dc58913112a462ca91a329cd1da616f8768950b2a1448b8a85100a17fc49e86170f9a1f64825873b130a4afc9f785b125392a164028a850b122a2e94e891a950f4a745ea4a85900a2a0e31a8589133d2a0647c845f11f929ee2f98a778b124e62539c3a904661352537c66b07cd014631a805094d318d44cf4a6581ce03945924a5f9b1e51240644a5d8b3a3a9a529c3791d2928560528a14949b17dca9441ed88e207b2182c0a50609155e2c485569483105468d4a338aca4e524dbc565136d206e3348e88886710cc40d42b78ad20ada210c01d084122ce3228b60882b1424459434d882a0d32514c5f71bb51cc62188730944318d46fe4a1b809e44f229ec0ad0a7907161fa81c4942f162494b4a1580622ae23c5c15f0f15284e2b18ea8838316240e0469382b21a4a378c3f30de11c0e05687028aaf155c94e4a118c7238ca097caf915e204bc2318b0a940f24d423089309403165429044818032022c0249366889320149b6848127050d961dd8448866b17c419a843306c927f6402898893f311844b449258c7624924fbd48326d927ce2cf87b90fe252242dc49f182fe12ac5c980bf29b5033632786430be2505406649ef895e480a4f6c21b012527ae88a838b1ba527a62ae88be93cf03746a68f0c93cb106426492ba93c303441f44805900a15344efc507272626da4edcefb1d8e3b4c7bb49d984d638424e8c6390c6a29ea4e3c4071c45270631a93f108be33724dfccc308be33624decbdf08be2f3a4ddc2df134126e6319863517d126de3069064858f0d7416349b385a6165c4d949b581ba38624d9c3a90462021ca3649b184c63c324d7c2bb04a6044a35fc4b30d7d265e4cb8aef0b162bda4cbc58d0b2631d24cac5991505263e77c918f1d31) (ReplayFast.packedGroup 6 0x38ac4e643cb8b2e141c0b681bf13860b2619e8461079505ae06c828d00b2201430985f302d62f4431a8e15137a4db42cd8a3317710a362c48b4a82d705ac06c8805051a2ce45ca84d2851b037497a817d0c6a2f820b5c0d9150a201430989cf138a272c4c6858908be186c164923b0f9e1f54167859704921d6c341816b065e05b44e640d980b220142f985ff0c2e476c06c88ab27e21b1206cc8050bfe185c3e790c3029252541468149100a17fc30b87cf218652548ed85f301b24cb44cd40d9829220142ff86170f9e430ca4a8a8501b219a48ed82630be64d3421689a9059e165c3b38fd5143910b64028a6881b320142ff805901b222ac59040d9900a17fc30b87cf21860524a4a80d9051b16242c78a0a81b3052440285ff0c2e1f3c86194950faa1a0c396826301b2264c505934d15ba269c504859702da27ec965859f141d03660a488050bfe185c3e790c3292a098c3e68713051a1f5c3aa87d50d06476c54282ed0be64cb4512882f01b105264808589100a17fc5ca8988821b2efc2c78a8681b3117c58540858c361f3c3b68ac7143101f615d8c5480b301641ab839d100a021422d8d7100fa03640df84ff122224544868c15122d0366042880500b20d5c03e839d08b635c49b48b05098a245203ec5ff00fa01641ab808508b635c440286170f9e430c08680d90bfe185c3e790c3267e2c1458b8988821b17fc1ab845b1ae220144808b83153501f6042845b00b20d5c1ce880505ae185c3e787d50d06043421690c306ae201403e80d9837e17ac992408580b20d5c1ce88050c2602142cb81bf0a4e17ac2f285df295e052406c82490c361f5434184b90b1216fa25cc9590927163c2df405180a224020a4c05906ae0e74402861b0f9e1f54341810d029210b65318a4d14d50526402805906ae0e7430d87d50d06043456c92fb11a50436528890114ba2962042c805097201641ab82c90bfe18543e7807d029219443248b05150a184c6348c71085a0434042442d9ae22c5c9b64085857630240428fb6873b15945b942c9960a17cc30d87cf05920e746388ad7149a2b4a1cecac1154a2402164ca37154a29aa0a4c05902da0d5c29285eb0bca177ca578527100a184c2ff86150f9e01f406c810d849217fc30a87d50d062c142df40d9810a0aec0864085873a0aec745407da18617fc58285f3146a38ec4c480d10c6e18d4554405981b201f42cb84b9150a20140428059167e0b3c30985f30b1e0b2423184bb02910b262c7929d17c905263648d650e56052202cc08508b6016425c82c918b220142ff86170f9e430c2f98e3b01a2356c58841718c2605c2042c07d0b2e2a141678613259a0d8ca93823b067a12e41fd80d9100a186c3ea8729085a02145db84d10b122f12042c42d100a186c3ea872900fa165c54282cf0c264b341b1952704760cf425c83fb00b20364042849309a30e2491d81d903a63eb2042c0850b1231d2042c8050c361f3c86192ff0faa1ca43098597259a0cf41fd8389010a07640e78fdf1fe231b47e9442d900a186c3e7875b00fa165c54282cf085a0362249c4bb25cd016606c8a8500fa0b3c25c805916662ce4598904908c61f3c3ad8597100a10b6309858f029248ea02cc4b901b22a1403e82cf100a17fc30b87cf0eb6016462b8597100a0e1e309858f02e10526124816a80b301f42cb8a85059e184c96683632a4e08ec19e84b907f6052440285ff0c2e1f5c3aa87d50e520364164885716ce42641c384d7071205641f98059176248ec29e81d91f590b2603e85ff01b22a142c786130b2e201430b87cf0eb60b3c0b8c68102d708c411480770d3a08ec1e893b90c45052640285ff0c2e12e406c807d150a0b3c5b887d50d061f3c3ad8597100a184c632923b049224041188229065e01dc34e823b17120f44311833d26ed036603e8149059207dc25c8a8505da201421684630c3603643ea87d714c620ec4c688390d061d542c784d709a23a9c2df816b02e20fdc86c442d89762a342c78a6081b320142ff86170faa1a0c06c8249152e16fa06cc8050bfe185c3eb87550faa1a0c3e790c3029212e41fd807d0592165c54282cf046201dc34e8a97085a264c41f85bf0b6e38ec06c92e709ae02bca5f8d1302d6286a216c8050bfe185c3e7875b2186476c2f98e3b149a3f540688aa9067a0f42164c4b9100a299c54a85ff0c2e1f3c5268ab0829312e403e81f7150a0bb4402945b14ae20d441b8a4f1316292c528861b0bfe1f5c3aa84d702d605c430d87d70eaa163c91d8149092501f625c8ac50592092440285f300fa118c25d842d280a2eda216c46309762bbc4cf407d89720fec4ed8ac5059202541248805085a2b4456a8bc3139606c403e8ee095a3116c2ff86170f9e430c99f938515a110b6632842d16712b1640284b9160a0fec6408ac4990b17fc78e933e98db10d418842c993b612e44028c85160a0b245628c6d15a3322c23184bb133e2b42645cad50bfe472c4cf80d10c6e356c5894c6d89720fec12781b11f752b161fd8e4526d90b261fd88050be631b4164824f158a118c5644c8589720fec4028b051903116c309936d05763822638c1b11d8531b64028c699596316a632c58f16e12aa61f48aa894c34db44cf8a6708c629824edc8050972276a51acb951469276e51f8613057631944ed84bb133e)))) (q (q (ReplayFast.packedGroup 6 0x30f49a081a395b22fd20a4d483160a20140a484c513010216042845b03460f3c30984d300b220141198947095e2ba43088d3706c60d440729439191a2c940d58c4889a70ffc40d43cf83460974042845b00b215fc1e789d309a513f620887a709a1134e20884cb21dd13461b183510f450f3e2bf81a3094e19a4042845b00b20ffc27e823506060c3c153942929e2321a0d1c08508b601642e681a305a21a042cb8231010e0f3c1a88c8d2872142c34e84d30b2e0b4426882288d0312bc042845b00b22ba43088d3706c60d440729439164a1e8c39b8643288e35642d341a38c26068c2e6808508b6016430984110d020c7e283831f17351a06208832d0ad6193c40c852106c61e9c59245cd810a201430985cd0afe165c16782310c2630e496645cda6e6116c2e38dd305aa12cc8e789f88aff02144cb8805253a27e22b8d43910c1150e3b2828e8a7f00f417e8112821b22ac0868bb08a7b05fc25582d10a8511462cb8ecc810b021412e8c5c810b0164042850708a20b4462e8597090e08a2269c3fb032e446a268c23d0b8d121e307823b047e152a18fcd5906c60d44307850728721cdc99b85a70e3e0c7c0d54451810a141c62e8597059e08c461c81be86cb0d941f441ab84de06aa18fc1f5047e0c7a042c0590c26021422882d118ba165c1148231010e0f3c1a89439047615ac7df85df10ae08f43d544518c2631740d1c5970345112e58289f6870f14842f28654865b104469b943b0fd90b26a23803c810b0214402861308fa0fec2b5903c853315ac966804528d9068e62792cc810b01643098085034611e42e38299052e15ac96689b30b0e0f5402c84790b8e0a54402828f29ee188c53f428f82fe12ac4f88570839b03f41ea41a3834607349a08587100a2fca0e6c613010a310c2ef81a30c9e0ce45a783d48347021455c8526810b0164846808505a212ac23c817f0b8e4f041478299284243544948af4810b02142cb8c4e810b0cf4402808482e318442258d4682931c6c94e87cf15fa2b2c56f8a3f218651fca1f88a080b30164402828d1515043e2c4883480b3520c02c85ff100a2a5c4c4407da4ee248202cc059100a052408784d3034601f40b883cf06ae31642ff93411c5105c622d84af0bfe2c140b884871a7905c62ff85f31c4a1f3c8ed90c3267e05c423188dc80fb068c02c8a8505a2043c0a485ff100a18543e787cd0eb6412c0e6859726820f3c1ab807d070e38a49a085ff0b1220dc65682c9193501f602c8149021e134c40281cd065a165c54283cf06ae0b443098229047601f21e7c4af037e2994a4341a3821e05242ff88050346116c2438d5a8347043c02c8b5908422c94209863b09a62a1416881490bfe201430986150f9e1f543e6875b0e521a0c0e68597037e3efc19e835706a20fec2b58021070e0f3c41f85cd18ee134429f81a2879f520c2ff8589106e1734656432d849211446528c0f0ed232820e6cb05190a247471641719faa2c4a087c14904c617fc02c853d0b2e0cb4542944702e238943e787cd0e261a04423810f037e13fc28381cd0bfe17cc22f938918361dea087c32d0bfe07340b8845f08c20cf41968059150a14f42cb8149288e17fc71287cd0e261a0442387cf21ee1dfc3ad8123100a184c2bf816d18f631f462c8c7f18e60eac2cf879326960f3c9c7810f1a5915fe02c8a850a7a165c0a4832d288e17fc71287cd0e261a04423817108be308a0b8c53d02e206fc28384ff100a17fc30a87d50e5a1f3c87b832d0b2e016416993410dfe22ac2bf8bd303ca4bbc6d746ff900a17fc30a87cf0be60524131853d02e206fc27f87c50a0e0cb4203876719361bfc64c477b99961bfc66441cd91564e0c7144171867a0cb402c8a850a7a165c0a49447100a17fc30a87cd0e261a04423934102e246a4a3285ad03961dec4558bd31b5e3f340e68ff48ef717fc30a87d50e5a1f3c3b6921d0ece326456e8c9a8ecf17fca004171900a18543e7875b0b2e016416983950ece22ac3bd816d02e22f8c64b477b8c2615ac2d68bd3072236bc74f81d91f951d9e19e88050c2a1f3c87b876d0b2e01641698429243a17543b38c9b193e34a4a76905e8ecf4d04a0046818bca00f40df8fbf05aa0e549be811323822cf432c432d8a7a165c02c82d3029217fc40285f3094a2d7c30b87cf23b6430c3848681150a520c3b38839122a475c068832d02021dec362858910752456600816d183a117c5ce48578b2e2c940438ecc907f304c60b86ff0b3e4b2c608816d17fd20e60a4880500b214f425282d316be165c5428767290617fc30b87cf0e12472c068832d020220e43bd8e292a4620ee2c78cac9073520c41bce292a4620d62c78c128ecf0b4c18a8231045243ec11d831506263a2a340c059094a18ec2cb9081150914f60a485ff1c5e134c3098149297a2c1448e92e689a70164542817f0cd20b4430982bb064112e61ab839c87974e3c7298e2085930b7ca3d416b81ba043670d92510c2903662e8936c80b3016440280d902d604344dc828d150a20141e5842d14962ccc4808805085a0b24560948516810b261678597187a2cdc20383ab059238ac59d42c98b2e141c0b681bf05922cc2216c0dd02f90f2e4dc828d100a17cc4e789ad138a26341e589a10d8a26240d8930c87972a141678597187a272420383ab0796) (q (ReplayFast.packedGroup 6 0x1dfea0a8da48ef7093c12a88da8ef32e9c45247698b2a4152315c60b0c551d9e1ae94e6810f47cc04347659fb60fcc7f147558fde1e4a35fd5450b461b1a029c0530d7d1cde45e825111891cc65518a89157e29f455b8a471b9e2aea23ac615082e11d2382c2d500791bfe2d686a281a70d6c1a580d321451b062808a168d7f064c55a4127824e3dfc0938de71e090c6e0c1831a8d7b142410c4681a8ca00840db8a4084331844a1c82190041034e07e80d28cd7165c0db8363259918562cb850b036a149220bc5eb24ee105a2e6c63b094613ea1bcc61106f1171e234841121dd16a62348204812b025447542838aa21e8204ac95b01da0dec04a828311710cbe30a87d50d060cba2b8cce51656338c2808a208acf104c31d931f2689150e3e186bf21bd14f62c88de5277513be25b879489af168c36044c58a26068a25cc551090d080e2588595289904b6000812d04063cd21bcc27128e90d661bc8e64869b0b641a6434988d60d641a44329895e039c19493d086b3039c1ac93d0890f18cc7564349869252ea225cc5312d111261ed83dd1166211a1c8c391072e363a21ec5dd0ca910ce8eb8e53292510b68bc922b02950d4e29e854302410cb61a9832c87ab118c9b64345933e2f52196c2cf0cd2415c23a431f879a1c72162c6330d890ade38288f881730adc162409d8c76419c01e80b9013a44443bc42ab8bea248a154c58f0f850726072873083571624a25417d8aca1e320a4cddb168d04bea4186e4810b0b445eb4059810e141c042859700b2002c3078487045208e40e4854a81b30b4c5af4085810e036425c808500b2021c06c8c5d08b6097c208831e81b3021c4ef8085100a2c140be8b050292186c3e787d50eda1a0c06c8c4c819b163c5844087819a06ac1698597010a0164309812f037e20042f685df057e0d1415480fd047a2c94043822e825f03340d582d3010a0164097835b069650e4309832c835704bc06689ef035610f214cc35106c650e42108b250e6d086607e82aa825f06ac06680850c2619ac09782990c260164066812f095e201462e845b15d234dc308836306a2039410c4299895e165c169856b070d04be30981ab010a2014066866b025e0b4c5af83d50c361f3c3b6829887ab184c63e8c5925390a669a0859726da20ac2fe8299067a4b3214cc8ab243a548c2c78c9a825f2c14a41936d0c2604bc620810d16a6159a0d5c0cd095606ac901861300b203340d588050cc6355c7d880e506a2184410cd439164a31220d5c0cd010a016430981ab05320b4c2cb821906960d6ca1c832d8c22165c40082bf1c260aa214cc805160a520c5fa4219837e0afc10c41ab900a520c0d593f913f21624136c5fb131106ae02c80cd100a184c2258597259a165c0d582d309564234a1082990ae506ae169859709561af45918b5f09de4b345598d6302a105f69fc8a0713f24e5c9fd40cd84da0f540668059100a17cc0d5832d1a8a3abc068934102fa1b943e79378865b116c402832d0c8a128427e93411a7e034494e8bed085906ae02c8611019a104413683d508b6021430988050b0e2c14415800b0bfa185c3e6904b18b20d5c5cd85ed10020afc0d582a887ab09b40428805019a0f54309866b0c361f3c580861b0faa1a0c2c38b051056002ca7d8433065e32b2219c5891942425c64d43d584da0214402861b0fae1d542c7843329860f545f944338c662fca136c26d019910b60be8b6c84db09b402c43d58c6a135c66e4345857e16a20d5c2d50355033602c880515b20332151c611093e0f5486d86bc8433002c4008e1300c507ce3b588b0819b033461785c90ba618d448091eb23a90336066845b0d7a07ca066c21916c2033210cc44926da18dc31a8b83251e4e0a0f9d341131217ec2fe8a2d172210b466140cda4ce4db42e485d30c6a2e549f880cd136a28c20a4d36d0b920332086cbd308c21e42066c6150f9e33e45808b2d27e1021602c8085021a0524283839d0aca0d140b68fbf0c9e190c1a5860f0a0e0b44a1b9439086603344928bdc829302140a483571d5604320d1c5eb14ca4f420a4c05905d20434262859704320524124880503e62d4c15181a315b236ba0f9c805290607ca10cc2d1108e30f416441f395b24db20a4c085021a13142cb82d1045208c4043823b00b215c40df834b02924cdca1c803d03e608622b8c6110bda1eac42b44c580b20ba42628249021a021402c8805160a15c42258b530546068c6d745718c222d8411a853d21ce2422262c10d0b8e10f6a418805160a30ba0a4c35b069615c2086c08513be021408686810292092440287648293021408681492906201421e8b05098a1f3c6a280d102fa4de221ec597059e43820a4c149049202142e683570dfe116c40287650b2e06fc2f5843d079a3b323b2cb05098a1ee42df41498b9a02141ab839d100a05243e7875b8c2e1c7e38d8bf08dff02142e68c5d0d03165c76683cd1a89052604285cd06ae05242628597059e08c40c183cd063a192ca4344c5a90617cc26245cd810a277c08641a38b4616744c2410d829204344e08805034504360a482ed100a186c3ea87d70d061d544fb88ab1762043497992690ff21fea2bfc5a31461131658286e4879f2014a4181a2835720ac2c4858f1b6e32b20a4c08506ce05244ef8084829320140a48597059e) (ReplayFast.packedGroup 6 0x52a43a4874d232641f41158f87088a048c09a81391f2e3b9401880a723ed11161d483731fb652a43a6907d04563e1c0a29254882b0e4c7ec802b07520dcc0918a151dca04f409c8f971f0e27546da43939fbe0ea41c5838f1cfa3f6c7f0839308010fc619b8ee4801f44b489f8369001e46f21f5c14501d90f8e1e183fc87831d9452143a988063f7a1c9c3dd07a63b941a78fdc828b3f7c0a2840085e3546423341459fb605148df81451fc20f741e98ee51fba438c178439184563e1a178c34f1cf905161e184231b823f1c21b8e7d1fb200ac1788fdb20f2122437a8695206e017477280ad028a3f42178cfd91f8e39f41788f96869f0df419bc32b07da463481b42f1a0f202ac015805d1fb61a34374848885af03b407480c308710abe23480ec852302f41a39072841b35647ec420386fa3f6a100c58f1c2902ee05d8fda837f500c46341b3892e439a0c5c4471edd062630a94650ad24e2a0b8c541128900a62cb879d00a603048d494e70ece00a436391ed0c6a002c32a880107c608bc0f285ad0d7e16240ea836b0e5e0624364411d86d608e4311402981821d9c0768fbf09fe539c2cb91a90f3a014c01482cf0caa20041f1822f03ca05c40c488d3229e04720b8cbad0abe3ca473381cf1e6500a62cb80531f7e46a4a7380c10ece03b419e85df0bd61e740b88281037e189c22d820129ce3ca473382031e52399c01481f71ebe0834799818b03661b7c89c92250d723dac11f8f3a841b123c1ee8f66840707640e78f43046a3cca100c2030abe154c5018c79180e08045b54203831227441018291041a2a7c2a88a8e852326442a88998841b0804217927d1201080e538855114f106fea738361082a519415f821882e303b4a5782b5150a39d43148a7d14b62aec551899d125216244f3411d8b122882064d439055d014e2f292790b2e014c28f835501920f7434e8196819301a408e873280a7191406083c30b2e07dc029823b0192083428e8213047a08fc1f591550cee45a433994d30cb2131c35183f5006216ac6b040c98c8e17a42f285dd0bce165c4c98395019208c48e3811d87a6065a064c3dd032d014e2f292790c8e03042cb8053045e364c1ee8395032d014e32386450bca177406085970a3a014c11683eb047245543518677046a534c32b82370c62152c2428535058645da029c51d0c7603041e181f700a603248b1915520ce00f433994d30cae19f4350824504820c9c2a283930c620a443af40c98bca49e406440538182179493c81f700a6032208bcbaf0af50326032819680a747e48b19155007a534c32b86590af619f41228153015e1a8c120857907e2014c31840c185a60234060820301823624169862d017e023406481170c8203046c482d30c5a02fc046811d106e0d3c62394131b3644a208ec2330751045e32080c11b120b4c31680bf0bc2178c2ef9279022e29040df861d06aa48b42b5411781820472064c11709a9030604684b105a60304064801f003a00641a78c4714be504c2768337225e15ca064c0c1011a0b4c2cb80c909e244d4a1a40c9811a165c72380c105a6165c61b8bd709ca501c41b871c81830614026c08d09620b4c0648a73036e06d428e94131b1e0b5c0bf82f1029e013400e8337225e0e44201404d85a612c40468a73036e06d4064851d28260b5c12e90bb05e2053c068823f047a05fc0b38515035a15342cb8021009a373406080e5010a501c2e694151f6a0c4c25981710bf211141e0847d09be112c81544dfa8260e9c360897e88fb11f44c18799089749d4225447d99b649d466e43c1819e2f4c30b948d0f9e4e84861890125922f82178c4df188e2d3216bca73023b02341698d890c5a02fc08bc837188e0482064c08d0b2e3b3420a82d30d0203246c480bf0c590326064825d217503263708167011a105434089f109620b4c2cb81e5041a08f411d823f286a0a1427d8313280603241e08697022e501c0a784b306f2445c16b92c726e611f408e42d787a6100c28f92ab09fe0b5c55d8abf1d8229b216bc2d7100a1e343cc950314cd0326064941306aa100a009c01301a2475c38390c323661cd417889d6802712c404682d31b12053c0b3801284f317d413c49ad895a2be24d3c5890c060b7c67090dc934306c4695499f8c664c724cbc0ab0fd5264e29286430be1263e2278457131b107407f412d825a2fda4c5c01715b5251e5bf8ff08fa71afc1bd95450fa61fbc9a548a7914e06e2494c26504d6292a492c61318420162303c60726a5248e2c893ba924318fc9858988923b06b454849179a6a1b8c0d6854d28190a1e23882868c33181c30c4915882211b43048b1d27cd24262c6911c9157154c12781bd2a024cfa295c2df0a55081e1258206914b093c10348618aba302a42bc55d2a3520fe402929c9077280402c42e78b1220149da42078362081c173943e90731cec3888725169120de0db81b5004120d615a860b057d206631995451a991fee4c7805c8ff3261c16f892c8f5f015403a83ed22e107460e88c24829b05440a680bf0f5d1fb62b18fbe8faf201413647c584aa15223e1c55f0b7d1eae2ca927e8d2f0234623841315f2549434b47a78cd21da22dbc5890b6d1e862fb91e88f2723ac0f3892c8f23201430b478d9196117c46742878992127c143422580863724a7a822509c1))) (q (ReplayFast.packedGroup 6 0x1f9c356806700463e5c0a083bd08420ce423f811102b605747b78fd7054a03fa011c0251e5a3f840408f87016a1f9c358802281033f7c03f8ee507ae020409194a4810301fc77283d7294a01fc77280811fc60f5c7f081371f2e0eec26780251e5a0c8c1988fd91fb6109c1ba809a8103125c87f407f9fc20094796802d00fe3e5c053812b01063f7c7f180811f0e125c8318fd9084e06cc7b780e3099a4672040c07f1f2e0094796812b1fbe008c35880be80471b6c011407f9fc2009479680c51cfa02947ed837d206e01fc7c38129060e02047ef80a91fb101fe0628e7d1fc23f6c1be90370d1a1ba41d3807f1fc6009479684971fbe418c7ec8325042103167ed80c5007f3f840128f2d00d200fc7ec8d3f2a7d03167ed8fe1004a3cb41b98fdf018a0e6c7ec8fe5084e04ec7b781431fc652ac3a4874d220a1bbc8d884671f0e1fbc6ba414389c62b9c0c19075057220144b3413b9fb60c940128f2d02ce36f46df813b028644dc050920f0d6a1ba41084143884e00b43a4874d0dd21bbc1a18465079242d209dd4ad20fe52aa041c3a700fe00947968fe1014e056409584cf1fbe05e406286db1fb245b4a558fda80ff39f4052805b9fba3f7c7f08e7d00b610040128f2d004e0f0c1eb83d31dca3f641c0805d072e1a2c0918129227e3e1ca568b4f1edd016e7f080251e5a39f402d83f907a63df47ec8381084e251202dc4cd1fc200947968e7d004e01fc02d868b0d221e2437780831b3e3f62041c4cd1cfa418c23f84b3004a3cb401382e51fca3f6c3b281c509823f9c0b282451fad01fe73e813b05ca500c73a89ed1fb63b9403f80831f0d04ee2668fe1004a3cb40138fd90702109ca6840f1a6c63f7a040c0251e5a04a405a868b0d1a019c8c98111004a3cb4094815d010103ae0758e7d07320ffa075c0eb1fb600947968057015603c43458691225a1b7409d812302563b94a4f950d092e3f6483c83c08277100426684dd02f205647f140f181560094796802700ba0dcc1ff40eb9fb6059c0128f2d1f0e02d4092815301d639f401380ab01e21b6c36c868f2266017408880a920f103c60b38fdb01d639f405580251e5a009c7c38153024a05e426683fd06e60174347802281d73e1c012839929420ff47f184e701063b9401c8147012102fe0128f2d024a02d47f080bf0fce39f40628fd88047009479686c3062e008c7e88233046e2912011c15301d63f9c7ed815300e201541fa802281d708e41228fd101323f5a062c331007e0e3c90540bf804a3cb47ef80ab060e3f648318fdb08fe0df483040a988fe418a04cc0af0a6d01fe26680251e5a00b405f8f9709da02a404c816502c63f5c7b7823d046e03147e78fd103f603acab5807e81d73f8434d916d295603c2054cfe100de03ac0548fd1047208dc7f38fd70cb61bc4078d3631fb103ae1f9805522e203ac8b6847f2956418c7ec40bf80de0fcc02a80251e5a0564053812b0fd5020e0128f2d00de0fcc02a84cd02be04a40248fe109da3e5c05387ea8093009479680b507e61e2c23f90631fb200c6a5593b10fcd009601880250106198c076402b805636d2020c34f1fc100c67ef8fdb00623f848718e7d06fa3f7c8718e7d004a54347728049206e1a2c348913f0dde010421180f1017a02fc1c88f6e808300c47f08083099a1192018c083055e00960188fd9004a3b9409e8f9702723e1c0a98083024613348a98e7d005602ac0bc86db0d1e41e402e4031804a3b9409e8f9702723e1c0a981430082048c0418fdf006204d68718e7c80633f6c2668dc1015605e436d86dd0d1e00c47d58fb31f720df47e88fe10fba13aa018c7db07ba3704aa58213044a3f447e7876520b900967ef80251f0e04ec09a8f97045639f40188fd9010637041488fe1071613ac1ed83fe8523029409184cd1fb60df481b868d0d22464c36e817902ae02067eb823d046e3f3c1828fd0804b04d47cb822b1cfa009405280830246133475a86db0db21a3c8c9903701020dcc1e183ff1fbd04d61158e7d00623f64041813528ba3f7c27690631fc23f741a78fda84573f7c0188145a1c63f62018c031014a0fc2018c08300623f840a28f6f04563f1c7ef422b867a048c2668e7d1fbe13b47cb87270db61a3c83c9036828b00c47f08083024613342238fe322a639f47ef84ed1f2e05640bc86db0d1e0a4481b4031824605147b7822b07e23e1c22d8031010613341c08397142a40dc1e18fdf1fba1a4436e8eb51f2e138c88b86111d0e113a115c123026a3e5c7ed8375082a0f0c1e28fdd22a639f42d08fe3092e0ef20a2c083024608ac3a681451fb508ae0918083099a41f436e822b0e4e3e1c09a8f96828b0c941ba8031099a52ac1b48fdf1fc602841fa84e31fce3e5c51d82391fa207ec11f8fce81070ea47ef837307d6048c0a283c301060f5c77283931fb21056018839707e3454c73e4397a06e0294556414588023f7a041d1531cfa3f741d483731fb60fc47ee83a91fb60fb41c98fd922a639f4015804f00ea0dcc041813d02723e5c7c380ab1b6a054c8694083808205148378fdd1fbe0ea41b98f6f088a0e5c1cd8fe11fb639f420a833729523b943a683cd20fa0f0c11580831f0e11fc8ad44459fba0e4c7ec83a906e61114020803b008e3b9473e8e751b8911167b78fdd07263f641d483731fb6) (q (ReplayFast.packedGroup 6 0x19c40708fd1035e04fc7d580430fb900ae7ef800d000a3e5c01584ed09c613a47f1803100463f740128f2d1aea34dc5918f87090607ca018c0051f2e00ac271802509da18ac2748f2d255e34dca1586112a8a0dec16a875520a21afa015c00503063e5a006cfdb00463f7419583ed1ede003401a8371238a3f6c0118fdd06560fb47b7800d006a0dc401886b523120ecc28083b129520dcc01580251e5a02cc02a80751b7a36fc7f385330ade094c7d580330ce2063c01c81951f0d00e60118fdd23120ec423f837302420054034403180463f747ed8f6f001a00d4a54837306560fb401580251e5a02cc02a80752a163f5c1298fab006600c41d9875d0cea063411e8fce806309140118030806b009479680231fba0cac1f687490e9a462483e83b32a163f5c1228031847a41c2015cf6f1fb6008c7ee80251e5a39f40138031005652a2018ce7d1fb600147cb8fdf001f0df41bf8fe1134a3f92006c0251e5a3dbc0118fdd1fb60fb41e18fdf001a3f641e28ee5001e39f483c8035148600ae3a6875120fa1a541b7920e801f009479680b300463f741f680051f2e00e45c5921f20ee048c7c38fe102b60dd43f3800f0d5900367ef83c31fb600147cb800d1dca00ac73e86a5071e115c016c4e307f900ae0118fdd008200140168f96801b3dbc7ef83c300463f747ed83ed000a3e5c0128f2d1b82543409b8f8702b600347e890e31cfa009c056802b1fc200b61c58b0280570df402e800f0d150036a8680450fba04fa002cfdf000a05640118fdd004a3cb40188fd9006a00340158373073239f47ed80ab00ba1a3c3d7402b80623f640118fdd004a3cb40168ee5078a43348c9802b1fb500b600680311fb600b49189078805b00140ac80231fba012408287ae8057008c7ee800507de056403a805500924212006cfe100623f640118fdd004a3cb4002805b1f0e019c03a83ef02b200ac73e802d009e0032033c0231fba00c47ec8005004a3cb4213832706e61aec7ed400d9fc2019c3bb80251e5a00140188fd9084e133c006846480cf008c7ee80050f121a4a02dc0b5024a120c3f391fd205d00c600280311ede009479680b300b60dcc0118fdd07de056403a8d950156356473e4031a1c6019c7c38031009f11fc87340319fb6008c7ee805b21c639f4055804f06e600c400283ef02b201d44cb9085099a46241f183b080cf39f405580251e5a013c0118fdd000a0fbc0ac80750906041c817405b826a008c7ee80251e5a009c05580bb00b900c60128f2d024604aca868ee4800b008c7ee800507da3f6a016c0251e5a3f8421380231fba3dbc059869d00b63b92002cfdf00623f8400282031cfa05140188fe1000a00361ba8fda800b00147eb815700463f7403a80251e5a02840068fe7005a0204033402d815e00b2033c00d1fce00147eb815700623f840118fdd00ea009479691710eae1d0c36b807f1dca00e4033812301220f0c0348fdf071e3f6ca518fd880cf055c0118fdd00ea45c43a187eb099a3f7c201838f00ce3f6203fc157004a3cb40958099005b08e47e8400d800a3f5c0ab80231fba01d40128f2d001a3f6403f8ee5005a029c7ef8083026a013c04d408380623f8404182031cf9020e1b9800d041901fe0188fe10106080c03f4083800a3f5c0ab80231fba01d40128f2d0106028673e804f004e02ac04dd0d31b69020e0068fd91fc637047ef87db2a1a0f741c782d3043a13841fe400d801a020602a8fda80b70f144ff400d80463f7403a80311fc200147eb8157005639f40128f2d001a016c77280a7078a544c842400d80463f7403a80311fc200147eb8157005639f400680a71fbe3b9491b8fe500ce1cfc8968d8d1fb5019e0118fdd064e00941088f2c801b008c7ee807502ae00ac73e8327004a3cb4213803522e2421467486b10e86460c36b834307860f147728039171653dc09181f701321f9c7e8800d1b7251147e7402b809e0e0405590d3005500160188fe100463f7411e8fcf00ce3f6419380051cfa013c1c080ab00561a2c347873d048a3f9cab487a502a6055423f8f8721ce3dba002c005048a3f9a002c0671fbe08f411b80231fba3f3c2bc8fd91fa202041cd91551f56364437c80a31c4e0012040cfd10b663f92033cfdf026a00c47f08203004a3cb40138fdf047a3f3c6da868d2326019c772812b060a08dc7e840678d1a4414345866f0d1e02ac0128f2d004e013c11e8fcf05aa008c7ee87db2a1a091411b81f702463f9c8388fd1288a55a40f78d91001a054c40f40319fbe3f8c01887e88093029c0558af71dc900c67ed80231fba00947968373088e52a40248f6e8047008c0188ee48047019c011407f9cfa016e1b9869c8047008c7ef4049a0fe4842011c0491f2e03ac0114049804600c47728fdf07ae13b42004031804600c45838fde806301dc73e80a51cfa03c47ec8023004a3cb47ed90790ff61a2c896913f148602843b2920f0315008e03f8ee5009200e401180670121008e0118fe31fc23f6c0128f2d01023e1c05a8123006203c47ec404980463f8c0408f8700fe3b947f083a71cfa016c0568fdf1fa20f5c4f68fdb06fa020c091950f0091020e0128f2d2a1a01647ec842705e252aa011c07f1dca008c033c3d71fbd008e35780f11fb2089c0128f2d01023e1c05a807f1dca3f846e080910246) (ReplayFast.packedGroup 6 0x121c48240af801e02aa056c0ad0abe22fa055c90313d2241448185fb015223dc2c7863319f1026e04d88be815302a400780aa815302ac05494e9120a04cca4086650a9a158c47f88bf00da168c05786ff0ed102be4828633001614f446c40ad91ea003e2b4800e8153165405589010152030446c88f103ce24142cf858911f253a431982ab067a288437e925c815324144808589015653a431988a3015223f490088f3120a167c2c4863311e2541470a88ef0a9a413a054c9051202167c2ca8633095211c4a40854d0ac616b445f8e4d0a7a02a496140ab878623e44828633120617ec04c88f501424ab43e787a9120102a600588d8814f0afc00040a3900a2e5447b88fd0b1e17cc0518e14814b23dc2c7836711ea24142ad929c814723dc2c780a311ea156c2318c5a8147166c51983c711fd028622d8205056d026e06088d9120a5214480409991ee026495588ff0bfa026c197890081374aac47f85fd0132185c3ec873b08b6292454084a907f2241495884b309e613d445f88f302ce461a04cc55b0a9e23d495588fe8107037413c4081985a260a03fc4a71a09019e023877280cb0b7c48c40638c024d3a030c5930d8901764ad94cd1171016e3089452803306a42e1801880ab17d42fb8b34809f1b8c1ae81a28093162455e4045837a0012020c5af0cf500fe2fe8b550a7100d63f78034807712a496140358eaa1c6c3ec873b1b8500ce2fb81768057092c16e934e804f16242c88b1a803f1ee449140198b1a079c135852a800300644db800f000a00cc00f87ef12fe14bc013800100563bb2000c01f0032001400789b70fde25fc297800103ae3a42013c01906f2009c00f87c9106e06740fa402b803200044db801f0fde003c002897f0a5e3a4400f8019000a003c4db87ef12fe14b41408373006a16b47fe401f80660064002828100020dcc74a801f00563bcc01a8ffa806700040898019004e0de43088043164a1bac8729439055a50cc1d187db074100ae00f80011d2a0064013800505020dcc85e8ef320061a2c89c81c3047e00aa00fc0190002500c0198017003e08dc064403380320de40138033036e1af43754033803226dc01d800500023a540e994031c1e044c01381ad001e06e412f8043008e08e46a28f530fa62e4c16880d5062a0a140158032807700640009403046e0a9a01ac7e3200500664ef8027033600040078373046a08ec91e8113003200ec15080fd111e010c02381b71a8a00d43f788d480770064013923d0336034c3088241046a06b4007879728e6147c2c3864f0b2e0a74901803b08a612cc46888d52562235a01dc9d108b61f043984019804e48f400081130336034c1218241046a06b4007803b0a3e54ac2c3864f0ca2165c14e92030372350ca418043007e0cfc020845b08de10043e081ff0031010630883a508a62b9c3bd94630fa63cf201fc2a128660e8201dc027247a00040cd823b046a003c1b986bd0086011c0db8d45006a1fbc2a9897e806b3bcc74a8f531de25504091879a804f1bdc02c800f006a00ec293864f24062a8c2fa8abb13be25fc2ce8501004e291c8848b7514f900ee00786f700b200d455d89df12fe16742808635004e291c54c833d06b60d5c1a58aa30bea00ec01f9103133900fe20c8059157610842528b2529823b9c0808a6d13b229f201dca99067a2aec5bb8d810f621d04820403593be00d2018c36b046a00c201cc623048600c201ac6f700b2003c0678001006a16b40184035800208e411a836a806300c401a8ea103b23f3201ac1df03b639e2018d00d1d1e07747e04027801e1bdc02c800128ca002c8a28fbf0b2e0cf41ad8357214613fc283897f100200c403b80352a4e1084013910915762a645bb859d1ace15f201ac07722120794107862315762a640ea87b10e820f42018c59700163efc283880100b213fc884822f03ca009c55185f51576300c4bf4027819e2eaa011c5970e29000600880008033033c80540018032003c15f86e10a4e193c90186f7228a53dc0078059073a25fc32886490a46142c27f8019221201948a9801516fa000418781f5273a008c2b980cf0d921f7c2b8872f2096180432e84b328220e9c2be898280470dec0b3812d02322b3458789ab15ca0ce43c78b18800325fc0a8837b000230940118239019e154c7b54023863a08f409681190b5a033c78489aa80331b8437b8059001e00640088527073a4514121823504820a740114025801619e200cd0fb0dc21bdc02c800f136e001403280110032148c29391450c9e1944901803b004e05340128fb711a900964bf825f060608e41dd8063273a0092013c37b00023c940e88f52804b2df401880cf004a154c0134031960a00c2019cb7d160a25fc40286e50f9e1c6c5c889bf1d8500c62fe89fc805752c45b140279fea40d477a903b037a0f145e34025a73a2aec5368abf134e29f2011c0cf03fe4012007c24d0c92003c37080110a4d003e23983a307420d54a408400801b22f46d888c4800b008c7ee80251e5a3f6c1f6800d0056048c7ef800521c63f645838fe1007e0ae4213913707361d247f29083220a259c3f387ef016203fa002cfdf000a3e5c7ed8e7d001e009479680271fbe00ac09180231fba3f6c1958055000a3e5c03a8dc1066e52a43558ee50ea2441409b86951f0e0184a2080b5015a))))) (q (q (q (ReplayFast.packedGroup 6 0x3fa20cac241046a0c620c6d1d7124d062e1a68bfa830311345d181d903a63c7a0bec24f04aa2baa062c639018905e68e18e9282ef104458e4165872a466469f41638d66249a0a9c47b0cca15a431388350c5d00be1ae821f005e011c0a940a39256028c4978633042a02bc0b0855f001e00aa0b0c92f125a055c495415f8b9e05763f7861682b70d040154159a3b61e420abca7b0bf6201494d415385ae11020a2c2b3022500ae015894a825306c4508411d8b2200ca01cc5f706da284431f8249035a1c947de8228805702bc01c88dd028a04744858129126200ac4a741298252153401c815711b904a608e890b028a02bc01c88dd12461ee4861933f013104760a2811d02a602bc01c88dd0a9a413c4988099040e247a08ec0af007223741278153097604744a485631a7624c412f8dfb1809047601c88dd015e248c3dc90f70a76247a01cc58902a600e433382cf01320474159904f1a76153448f894f129218045148128823b04740a2c59f129d047608e8145129d04764858099015e054c3f887f321861d8456e8949023a04aa0a2c90b028a247a01cc0390a9a02bc49882550b12054c25d8563129216742dc87b92632026201cc0af126209542c481591292154c2ce85b90f72430c04c85970f3a00e408ec1ad0d66247a01cc11d046a00e20acc931129e02640a9812b035a02bc12a8549123d055e2c680af02a612ec82780990066242a0a9c94d0976054c4a74155805e01620a9c5890fad053612a82e6828b0b7c9c041438a265052092c81b02fe1f6ca6d40c98c661b943f887350d8a1c5c16e899f05e6096406440d5a7aa192c0d240af801a02bc23482051192235c2c780d511aa52042a6856311a2168c30087b71186426c16f84b30b8e230206ac00d0cc60d4446b8469040a23247d8836700d6231c6ab80590ab6147428b871b075a1f5414586830c1a0a0c46840af815e2354402814d18c102be46585f5029a0034a40856311a2153406a400d828602bc00685630a9a232c2fa814d11a2035624388d6801b234c06a8145018222f40a98595001a116c05788cb0bea050c31a88c30d921cbc62286fd067a04920a2c8d7028a05362c488d2828b18cc44f800d08b602bc46585f5119e051490088c4828b02bc465814502850356467800d08b602bc46585f5028623242c780d5113e234c31a9201118a051682788c11362026206ac8c90b1e003422d80af1196050c00788c7068203542cb88d3117a230c092d14f0249035646480af1196050c00788c70682233c2fa833311ae18cc85b88cd094a051425980d50931051646780af11962324319800d08b617d4154400d91ae233c0a1800f118e02bc465845d0c1217d431981450ac6189c32486670f3a23140a6889f02a600340608384801b231431988bd001a1b3c6fc41538b1e164446480c111790536091817324021ed40c385b51f4d051630488d10f2a12cc25b88cd0832113a057c1430172231c0a688d70c1211b420880db11920fec2c78e43015e05120a6c8d7028602e446380db1192116c2c784110c12026405785f7028b12e4468414391aa050c0a2845b040a016440281ad11ae235404c940d1185051646a81430132051c0d681451192163c761414591aa050c04c814d0f9e430c0a2414da15a186c2ff87ef1181051e02c87671c6200bc235856a828b48fc1ae8f7d08d647c20a1c8d50f1a050c4648059035a163c46a8ec30131050e46b88d50f1a051446392ab11a220140a141458ab6012446941438bf60cbc469414187ce165c6d294210a49042e0858e3a8057180c015413fa47a123a09dc35708e904d62c992f88267143c0e3412b8a0e1fb2094c58913e5049631a82aa82232ed423c41078aa61f82082c5931e1503de2c88d0281e32ba49b940eb82fa0e72071c59102c103862f9892081ab0e9c86f40d38fde1c6a067c4111aae11a47d88dd32112114a064c263257e35dc6af909107ee05648e6401f8b1238b200cc01f019e2e340698b5d01922b2448089271a762ce41668019171d007e0648ac914ae24045c48553124e14ec87b801e81a72b2452b890101a62e242a9856d124d034e52b80cf171a034c2af800f16d1034e4808ac90192295c0678b8d0ac60bb412f824f0c6a37ec29e40c981922402067cac91202163441f8b8e8193167c5c7407b88220d2203cc3ab0b1604249e3954d23ae055c38687070e1e1cbc3be91b30da6414c2458cf702621754206840f03d201ec03c857d07ee44aa062c5910dcd02fe3bd8736817703dc3b4405f849e06c402f934c816b3d343128f64816309543e140a9826e0602052c5f7273a30ec2a18265067a278484740a38bee0262050cd3500b1026e4c2859d1301026605480ad1206026405280a2813302b4482890301520f0c256835d0b2a026496680a1013602c405a88fb212e198c47e40b58826126c1f4931f25a502c60568903120a17ec45f8e250f9a412c259935f120102b630480a908da104448280ad11ee163c05c88f5015e23fc30084d709664ada057c5630c0e141c31390950c82199c1b18351286e0ad2056c0db015102ae12a9490815302ac05482b70266240c05680b08153003c45f80a911ee163c482863324c6240a055c0a911ee02bc47a858f29d2241405584b911fd02ae50980aa816302c420f88fe816302a447b858f29d2) (ReplayFast.packedGroup 6 0xef40898281007a0a5c14a85470c6201ec88984c3047a1adc0c9865680f7044c01e867d0d4e196414b854700ea18ec140853101660afc17f8117234e03ec1f784cb0d41017e32292030bca49dc029863b008e104421c93370822519c2f28c5080af011c208846d00ae0d7402f86410bca18ec0d2933718a1017e02b846d09f9015e23680470c22002c208933126921c6469f864f0c961914313911b00ab145418f40478bda09c403d9277008e4d2423680e91a7d011e03d85ed0b2e1494045851f24ee15340d680470cc609c413085e90822015c25793d101e203443d18055077a017c0479109013209ec3868683271a32ac0528cda80bf098402f808f8c361f3c861827b0131017e8848b97142230fa02bc07b0bda165c292808b0a3e49dc2a681ad008e198c02f827104c210441b280e9023e34fc21f845b076a0244047861b0f9e430c02b408f87f6049c5068a27145e4d7450f408b8bda49dc03d82711a8a3aac074404780f6017c138826f0bda011c8f7802101d20cec32683b728c101ee13885e909a1011e00584110b32022c1af80470e39017e02f85ed24ed017e13885e900be1344331405f8b2e017c2f4807b0442061a02fc5970bd2002c03d83e709b6017c5dd407b882201ec23484e521dd01eea1c81830c96474c047864b0c9217a40c2830d04de01ec17d82710bda1844005813d162a08b411d82a70806297c04b84471d7a07aa04bc4111a120ef40e4844e811f09c42f484d10c960c4c99882be80bf0a7c149831a80af09dc04c40558a120cea021c0eb0aca21e409990a2807744240608b26803b002415d401b892a50ec969843a802f03b46d28ce700a63dd2004c0af01de41a4004866721821824313804301a2005c00d82530a3a34fc36381712a3e06f40cd401b81a2199c30486270a9a430400d801d049200ec36391ed0b1216742dc87b90f761d8456e8055025d007600d80d1003a00ee9ea81991a7d007602b80170036007486086c702e2547c33386090c4e45cc87d800b218206f4318803b063a43d420e80c70be2144c0cd403b801603fc0c18015011e024410b803a80af007400586670c12006c87d8017218245f436380992a3a06f431885971d1a35ac0cc8524803b006c06890c1003a1b1caa080991156547200ecd3f2336025a00dc6670c12189c2a690c100360924228801d22fa1b1caa08099014650fc38686ed03c222ac08d8778803b006c860860900be45cc03682fd01a2199c3048627218203fc00e841d017650d40b885f10a22144c18881151d2d006e01286092182006c0f2805722fa550404c81b109ee1c3499f951c82370374487405780364304a6f80fe8037199c30486272182015c02f80a301fe034430480bb2a8205c400d8098817710740db8d3e80bf17bc06393f480af199c304862722fa55040b880990146006e0d8854d04ca093c02f8edf00ae39c200bd0c10476072c91e8235002e006c04780ff027e387caa286c72a8247b404c80a30a02169448440438c12002486080430476072c91e8235002e006c4c580ff08aa115c20284190966023c09f812d0132028c45085c111c5023e0478091001609f2021c6670c12189c00490c1038a070c03685310176046c28d804327ea075c22a4043808618243338627083a14740c082cf011d06068608609038614c46c180ff218218240e1845707be0d64015411b8176430430481c300da060408d93f5080a10640e98457096602643bc80a30b8207420e9d0c101fd046e00a825d011d02ee0ef825d218245cc30481c300da14c40ef81d306120c3c33386270236005420e94b903d2113c6ba85130a220a2418880bb09220a1c62f840303dd02ee29892bd099602ec26c81ef9d2e2e944fd411ba7ea106408d82890ef1074e8609173061e18240e186670c4e147428a81e927ea106408d81d283d31074a0541dfa18218240e1806d0a62199c31381810a3607a40f78457089e17bc0ef41ef8cce1824313851b2182070c28e81ef19ce4fd424a81d283df199c005822d047a0c720f4c60922e643040f4898e83a700ac0e9877883d30c2c26d41df8c12199c31390c1038614c44c6886483af031c43241d397fa2ea464441d192da06f448841c5801207146ac86092182070c72f8f311e5e071e1be802a838b01b40cd802a838705dc07641b78a261ce2004c0ef001241a48608609122a06dc0e28975038625244b18957130242dc4b641c38832070a0e2d06909a606de33382d1036e179c14240ef8cce3742004d069001203bc0dbc2d10cce0a14258863b036d03be30490c101de070e21093f481df134c86085290c12071ca57891500da070a004d069038a43042948667122a0b442f385eb083a1064142800902fe048403680ef0386072c91e801727161dc2077c52901de005c0e581c28013199c30482d10bce0a1420c841d0bde17ac860891500121dfc19a93bf0a4a0484a7e4009a182199c00482d10bce0a1420c841d122a134c0e84009848200220e8c24721f6070a0e2c5290cce03648608915018206240e5806d038a070a0e3c5e70c8a06da0e2c38d04ba04420e1c02b07f6070c0de890f121a244448990b71235070e4a3802a8137168c04d41b7a2e643042ee82d1075e00f417f842d08a906ce036869883530654022419d8c661a1c372908683372dec5c3838106fa)) (q (ReplayFast.packedGroup 6 0x12342e285890fbd032e052807500e6032c69680cf80e201d44458ceb0916221425980010cbd032e3c38725007601c403980cb01d221ea065c07500e634b202bc4a700ad02ce04b80cb106620bc04b80a50166209a065c0cb102902ce03a90e8814b029443980a5012e20cc0528091019e039c44a847701a202ca073c0a500e201bc44480e70e461b4c075cd0110bd039e05280e6819f02940678cef0d9646cc07340cf807621f2052c09700ea01cc06780cb105e029407540cb80e201d403980cb19de1b44365872f236634b4074cd5110dd032e01d807100e6219c43d85890195033e06780e881d7025c01d807100e620746a88820819f01d40398d2d0f661c94075803b019d03ae03a80731a5a1ecc39280711aa2028a074c03b0122025c0f68892812f00ec04b80eb01d21ffa075c097109a219c038807301dd03a607480eb100503be42a90af036220f2075c2db00e201cc1658721058201bc07b40e9812e2144439807100e6217c8a48842816702cc42f40978182025a073d24110bd033e433924110a9032e67d8854818f35444364097818e01c403a806f00e6343c3b191b3012e21bc43d8d511135025e03a806f1a1e1d8c38091b30b1e01c403980970b0649b443940c780e201d40398875110621fc69687b30e4a354443440bb80de01cc07b859120b1017e89188108077017c01d807d88e2002201dc03b1062226403e888710ba162431a807100de35b203ec03b106202ec42788990b120824038807500de01cc42e88712a0e1c84160872b0e5e01f41058b430b0502ee104805f0cd201c403a82cf187a223405d874b018e122c44384b3094e10f406740bb913201d403987b10175031e01d883100e201bc3698d0110b900ee44c80c700be19a4038807500e6036401d8d391119031e4278899108221742c6806f00e606c406386fb0415031e03a80730e0202ee696889c80bf017c05d889d00be203405d888d00e201d468c84b7113201d43fa40bb8012202c05d846d101102ee104800908b601c403a807319d6429c3c1833d0e5e02ec480885f0b0a1bf440740bb80ea01c467587870e4a490440140b39a66490202fc0910012199c02f88730c6602cc05d846d10d502ee429807100de35b41048085103902ce2c8858f10921734434405f8cce02cc1048085013201c4037807324821c84391872b0da6340467a8cfb0b22017a059c00900ea01cc05992410e421cbc23688851a5a2222059c00908da2162052cd730e41025e03a806f00e6343c6938d2c812321742fb889d0c6601d40399261113101f619e8075026a0d74440406588da002202fc8230b9a205a012c8451ac9008e04c91d7014500860c6809880230154000800b082200441948023004201a402f8065002212bc0058021029e023402a841106524f44034814b1aae008c0918001004a165c28383fb02260c3497182fb00fa031c048900f0ff22462048c059042614744028f5305de3e3c3e88f72804b008c01240658046000415d8065002212bc005802100aa104419480690296008c00085970ad6044ca32830d0396500c057406588220084008800b00aa0ca403480230002017e15e811300bd008620880650d3e0d44000806508222c7430684110016004419480e5004201540118aae811f2de4015408ba7fa167c2e58a1680cb165c008800b08220ca40728b25086e019407280230822002c008832900aa000430a851f004209cc20d856a80fb000400584110c1a4b8c139819f0f010196000841100ca11a431d85dd08b101962ee8b1c804712bc000841108da182458e93d4802300042088d75002211b470e4011802204e407280e700aa0004208802500ca1834286806902264b8c139819f034e008a032c01100aa4664032808b00aa01f4015408b8cc60154201407d80aa01942b58025070501960088437000235d402a8e8d155e01f2012c0010575004620893d106a20154045841127a212bc9ea8d570002030400883fb004a06d441b851d0a2e032c03682bb02264b8c0e58943037d00962cb800b004a08a409b823d01f1004620893d1095e4f546ab80550002002c00882bb02260fec2cb830d05f2054410d816100b2403c03289868117000454284af27aa0af41758bbd1c06017e25793d51aae29ba02bc00b1ad501561ab875900aa3aac35481ad01a20004208866308d635c402b8a490dc20f3402f800905760e842a685150be20b642fc9341077210042ba895b0be6185c3e790c300f603840a4407b84fe2ec202fceab0eb211ac6b892430c9600043318a491dae0b641dc82bd030e2a140408bcd1f45015e23590d6808f12b4240400180be01ec0458597000203f426880568003002c2cb804700be446c04580010c223a3404784351ad6200418082b0811f01ec045859700af015c966408b800201ec1298057057e011c02f911b0a2e14540fe82f5005501ee20886111a8a0d5c2358eab00f61efc22a407b86ae01567558d451492165c005831e8003011c02f911b0b2e002c03d8a491a8a0d5c7558055000101ee023805f2236142c28480570cd6086202fc5e50c8a49dc901946700be11a432292030bca49dc02b808b007a014c035807b0e66471c8098659022e2eca045c08b0c8a480c029863b0b2e015c1df856b2565022e02f84690c8a480c2f2927700a618ec02b852900d6) (q (ReplayFast.packedGroup 6 0x32458f81550b2206b4059801881931fbc30d8463019e032c00087ef0c36116c0ae85c90e3617cc1028155008631dc0d68afb01922db2067c7ef0e3e0572052c17b0149032e3f7871b02ba17f430d898113be27e2064c0bd00c1031e0bf82d1108e052c8cf88a6818b4c7c3d140c38fde02ca05ed09f23b6057c13b40bb835a02ce07085c90ba6469201dc03b019102ae01d8896814b00ec8ec40979f86405a04ad01914a64072037c58f0bee01ba045d23d100102062cb8053059101fe2fb855f00f3093ca6a40779996287497a8cb280e7185c3e790c300ee09fc553807280ef185c3e790c30d66277402e8c1880e7201430b87cf21861acc6148a4d181901a6327803880bf154c491405d81ba09fc1708ddc806f16440b9920480371eac02c4013806e256c4c1858b0c6a02642fb86e50d921ee4395872f130e2f7c9c685bb0a9a004c1d390df1a1e34b42be833d03f613fca6388ea8027260c31a804712f200dc4ad858b013217dc37287f1130e2f7c009805d08261284685849d09660aa49cf87c708b624642fc8d710532006a02ec04712f200dc4ad898312e24d744c340379306026401b80c100bd00de4c18589002612b431a80990bee087c01786e50c7e034423587b90e2200ac13f81c1035a38c44bf401380d20f0c009837b11720174023896712f2260c31a80991026162401d82790f423c3419380370bb2063c134878508ba19b2034c98312b6162c04c801306f618d42fb95371306256c2c5809900260dec4b3827900d223ac4c1895b0b16026431a85f7067a45145ef850480d3004c0fb8094802701a44c18793014623ac2c68099002624fc168805d074e259c31a85f7018a1b2467d87450e961cbc08081d512fe01cc2588def12e2120c03b816702964f0473480bd0186116c71c40778132011c4c1806911d61634051879312f233ec02e85f70c6a0e9c0808073096237bc4b88483216901ce04c898300d223ac2c680a30f2633ec080805d074e54d40404069930618d40348bdf013217dc05780a300df28445148e150f72076c2dd40699306162c060895a80bb01740f2806f12ce260c31a80990bee162403485d7117101a606080af130616240f2895b00d225fc5ef858100e61ec42af8741129a41042cb8e0c80e716242c092c11d4d01a6280859d0aa6285a02ec013127e01bc02e81ad1306162416789670c6a165c117807700d203044ad8d0f0e5635ba034c09906f64ad40b0405d80de259c4c186350132017445c8589032101764c180c112b6162c04c8a1102c1011e023807500d2025403488eb008e017404080751172256c4c18635013217dc0fc866280d3011c02e808100e6004c49f8079094e165c09d8ee3288e179433e927700d101e601d805d12e2011c4ad80751172260c04c881306f601e40b0405d893e18ec009893f0cd201741678d6a80bb368c03a804700ba23ac4ad88b9013217dc4c1858b0c6a18fc36a8d690e5635b4098896701a2104c919833d020901d64c1804712b6162c0398013127e19a4255817f00ea0364210898711d601fc20980972a6230c4a6083a7096615340454097813223ac4c1810101461e4ca8387210582268446a407f8132004c49f82d11306162c31a89672782015c08087252a0e028a03ac04712b601cc4c18013127e02644b8808100ea259c03f809712fe0e74081802b11d602bc1a081b107fe3f2204bc40702fe12ac1688d8103761eb43d884b30ede1d2c6e9845b079501fe4b8807512ce011c0408013127e05fc25582d112b6260c03f89eb0966271c3fa898680ff0cf4846904127824ecc3b14075808e0204009893f02fe12ac168895b0cd2260c331833d266e0d5c82087630efa1c0403a8d81020225fc0a591990a0e03941a3867d0282049203ac047010225c4009893f0cd2122c259807e808f260c009893f00e6011c06088eb0b1a05fc1688669050a16545eb85e512e234d42928967067a112403a930e808f058407a804711d6260c2c692b50131011e07a84a9002624fc1678599008e03b461e8013127e22e44b881091dc6448c6a040478b32004c49f82cf01ea22e4334832d132a53ec891897102123504261804700d101d622d881a80e701d484f807280eb06b4038c071013101ce04c89830b1217dc162898680e31acc051406f9306026402fc8eb0146229446a4013930e058446a82db0132099481888eb00be256c00988b90f8a457c8ee81ad12fe1cd48618e3128fe259a02fc58f013217dc05540578bea18fa01dc03b00ae1e4401d85fb1029015e02b805f0f9e01cc48087cf012e1b34038806f0b1e01d44178d010262034444289ad10fd025e8ed803b0be60b1440a4075818221fa039c6350b124dc401d405f8f9e017c87b807300ea34b4861885110be210c99f886280bf1f3c384805e81231f3c2f98de080bf017c48040578f9e015c04887cf00ae2402048c7cf0e12017e920886e80af1c2402b885f248221ca02bc03b00ea01cc67980d2807700ec403805f00ae1ffa02fc7fd0122017c04c40918362026202fc5f704a201bc03981f10ba602ea02bc0a5012e01c403a806f018e22444198057111233ac3c386d501d5015e04880b3018e2254332809700be015a063c0b3101a029406587b30e4a00ec0388073019e031c43b40cf814a216c06587b10e96033c380807100ea) (ReplayFast.packedGroup 6 0x196c958403797a22a846608bd3278500c6309856b0b5a00ac230810d00da00c45504025900a2f9c54e401b8946000a00bc5cf0bf617fc13b8b40801b17cc015846317d623944aa86330bf605640304003801a24dc00b8003015d005e01289108007000c00b83c300ba00dc004801b05a2009401583fb0132157c02286251c9201fc47185971426022c9e4896c808b00dc333801b05a206a430c896c802f01f401b4003806e0024238805d006e199c004801b05a2011c02284b1050a03042ca80890bca01b408986250a3e0e1c00b8ce7037215cc8cf800317424f02022cc0d0c72017401580370012011c5b783fb004a2f04549855f00fe2bfc0c48a130396326402281bd0c4a3fca023c065006d009600d803700ba011c02482d10cce0a14159805707f62fa404c85f7004a14a4827854d12e60854039405785a2199c142838d06a5009600d803700ba011c024904f0a9a0acc333800908b60b44142856319322e04613858f0bee18e40128cc905d2096a024c145236e01aa023c937001b003404c403b8c4a0eb2006c973008e238c006803a808f006c0fb80470182254a023c8e300360f0c4b7801112a625cc2c586350bee011c0b387cb05ba0122023c63512be162c02b87250e22006c02380a280930034488404785a60b6c03480fe80730b6c01c403b8b2200ec488400d8092238c006803700360e343058ea500da03044b98047021e0b6ca4084850ac6442c2d1882a808f02bc01b800d08e200dc4b986330c1619942fb86270a9a497a006c04911c625cc02e802b0036030431985f712a600342c7804680e716b46668109205101760078036809325cc05781b10f8a028a01bc03712e6201438d91db009217cc9aa82c4809300dc4b9801b018201640d688050132503401b8973100a1c6c3ea86830036030402480871935012601b8973100a1c6c3ea86830cfe30a2023c55f24bd00de6158cd115562e149b58037193a25cc2cf806e806f006c0608b1919a230ac05b8b84803704b40248099126e00dc00d804702a600ac2fb80af0abe4d0492f401b815a02f43e785f3003629dc50e401b80e602f400d87cf0be629dc659401b8fde01dc01b92f300ba11840d6802b00b2006c95e83e4815b0124542407792e60b840248b5b00ee2cdc16e84b514a901de5d880c880e7026403980772a4a105c4028faf08b6186c3ea868312e625bc043c59f0b6d01de02c81ad12a62014072407380e601640d68805023e02ca039c5a9006d0106402815525ba47ca01bc049126e02644b588b112e605cc2fb8633006e01cc0208077020901062fb8633006e30ac570804125ea2e7c0008c1880ef163c2c482db190601dc33d8b190252327203bc80519a101ce0b980730b0e1624614826505b6040438581ad23ce25b2039c5f70c6605cc08286e50e6a05d453a404185ba18cc0b9804125e101260248125002602b405e87cf1d7229da024c12f0092049400989730c6602b405e87cf26aa01dc08d40498092049400989730c6602b405e91db1d72014c0398d4f16dd01ce09280130092014c02c81ad12e617ec05687ef00e5012602481251d7202b400980bd0f9e29dc6654077824a004c4b985fb015a1fbc03981ad010e0162024c12f099a049400989730c6602b43f781310056118c02480e300ee02b400088e28263049400980ad017a1f3c75c80c914ee16442c780ad026200049f04131824a01dc009412f824a004c4b985fb0c6602b43f78bb11311049609280990146257c458934104ca3c34096c58912dd049651e80ac816f229455540ad815a02dc5c28bdb1d72049458c859115564cfc84f82c512e504964b980ad016e049464e858f0b2e2e145ed82631d7218cc16286c9213e1d843418aab04ee06b46688add12fe46a42a6867e824b02b405b8a1f170a04a409289728253034406e89ad1969049631980ad016e2f6c5c2856119a102de04c89730bf618cc0568eb9016e04a42ae8a9302b2353a05bc0b7024a25cc02988050bf618cc4c4858900ed02de09289730bf618cc4028129095a26b41ae9525082e034421c845b19f2162404c80b717b104a602c81ad1312163c5b7951b1781049e2cb8b99027626ba092c80512e618cc4718591015a3ae4935411f8b22163c57f40ad92e6002423690690056116c05688b112be24443b580af04c618cca4a89b522f61c34387833d0b0e1cb43a286fd085625b42ea85590b464f0a08dced9196500fe281803e822b258493480988213168c669410585b61f2a081c1bd008a18947994101a81220e43fb40ff85b610ca01dc5f70fca00ea027c56b009d03f6168828480a3201422f92f500a1016e16a805a818717cc372863d0c6a030c48040fb88c2509a07cc5910b122b8a07bcbb10dc903d657689f681e306b437280ef97621acc08740eb815e4ca47ff4067843e019c04340e9804e117c6ea40878b2a38c4256808706ba062a073c163013103962c780b281a72ec472b8c34804b009451c4091812202f2052c0a505c5033e2c88128819b423c2ec8a048197430c8eb80d109621c2416887a7172605fc1ec87050865014e25480531dc5032605e87cf0fde17cc372929d289d02f606580c90fde186c22d85a902aa06b406580010fde1c6c05e8acf019a02ca05ec15d16a205742e485f3017a369a064c0cb00021fbc30d845b0e36)))) (q (q (ReplayFast.packedGroup 6 0x3b415d8f550d8e47b4aa28af32a3d00860118011017a1f3c86188050062014c024845b01f6117c01580e7124e0084021827528fe109451192b91449014e05e87cf004600c486185f314ee307c8f691d6809302f43e78023006220142f9816b0092520c75886e4809302f43e7802300624a940ab91ec8063520c2f980f68047520c011803080834cec3724031817a1f3c2f98aed0dc9008ea4180bd0f9e430c2f980c101e2016200fc059035a03ba008c01f0b520044011933b003e02bc2f980310f9e430c37285d30c6a2ca49a68b948063201405e875b0c2e186c95585c90061008e00f8053150a02f43e788050092007c0298a85017a1f3c8618065002203042f98eb11762010406e8022808329dc662401f900a01640d6801f008202f43e790c300b62794a4180ef0885016e00f849f0c7601747718041017a1f543418059035a0044057805b0b1e2d8401580b118de0704635405d80224d6c02080bd0f9e01640d680c28083007c24f863b150a3b8c02c90e51051007e02c81ad002202bc9a08041003e163c02e8e2d168101762c7805c803f2f2400f8cac80bb2014070405b817a1f3c8619454808302f43e780110be6010453b8cac8083163c0644035a6b6032200bc59d10c1004600b8011100a1c6c3e790c3015e4a7407c8bb1287e01049228589165d005e00b805300b206b4402871b0f9e430c077929c802f20142fd863313120044402871b0fb21cec3e7870921862ec42c4805d002e00d40208b49126900d608785a9183d005e402871b0fb21cec008858900ba2ec42cb87cf218617ec06e947f00f647545fc81ad04c2002c4008613150a016c01a4011815e005c03980750056006402c81ad100a01dc040890100fe50342308011183d020602c81ad0e361f54341814d0cfe2d5ca068bee80ff01640d68805120250349de8bf880ef01640d688050e361f3c86180ee80eb01cc00c8a85002e016430980190c222d8423780a7077a147428a833b104a20da039c017015e2c149324017900a1c6c3ea8683015e005c12785910b7d005e03981230182005c402871b0f9e02bc30980750cd20b440bf81ab15c62404a0680cb123901d600188050e361f348258a8500ea4d7c57580911cb203e203ac075150a0a0400188050e361f3c25f84bd00ee0534173858910962b0c12b8a29014901de03a865b100a1c6c3ea868302fa16f203ac8050e361f3482585fb1afa05f498b8aea80e716541aa829b07f243ec93940178c76201438d87cd20961f3c86180af0b2a005c542884700e617ec6be94851376268a039c9a9120250fc4f14017802e0fe42ca83550536127c264945d08de13d427980a8802f184c00b892515220d8403985131dcd01ce2ca85210bbe073452040178b2a18ec309806d0546211c15f8ce7035a18ec402871b0faa1a0c3e790c30832184459181a1296a005c28a8ebb04c209dc5d8938d120101ae035806514920034308856700d10196524806480d71284901806500d601648728421263e128431d92030f460032035c059263e18ec035800d19ce43943d1406b80b24c7c20984a106ae1dcc21f40698c26051a022c04500b10196000800c80831acc0d6804100b1018607480d280bb266c51889e30f3e27d202bc0850005012e24c8002809317cc372929d28ad00b6015802d16f100f6024864305a2012c11890fb0079012e321804905a21c7404690fb00950126370803d822603040248057007a0bfc17e8241022e196404f85ad0aca1d1a02bc63b0779012600c83fb032d006625586691dc6036400c828f0d3a015c00c84ab0cd20364147869d1dc617947df80490012189408940498182016403a40198cd2036406084ab1dc6165c024801902da01645e58080803304ec2558ee302fe006487d805784360442025c63b077a14fa024c47b0011011e2f481691bad00de0f68002805f3a5c1cf802a80330b4ca314017812a00aa006c02504a60064012803719ce0034331836318c5003601b802f001a005a01bc61305762a1401780250056049c1fd80370a3a2de201bc3fb100a409a017c019004a184c015835d095a201410f802f0d5210c415d811325ca15ac04a4017804a06b404c88050c361f3c8618e57002e26e414689888033004404c8019160a009440280ba8033165401281ad0c2600ac5428019135e211a00cc35d0346030416380370032249ca8d891717c900de01b948307a900de0698463004d009602c8025006e011605084c50ecd00de02c802501822014015803701f603d201bca8505a201642ca8805108e05fc61e85e70bba17942f4800313260cf44598037009600f40f1824517a6099c2a5403788c21a146194031805611845e78344804b01640128e3115721d9a012c0590b2a2014309802b259a0cf40128031006e18d4230861b0f521f3a01bc02b100a184c02c8595259a0cf401280310c6a17cc01b821517a900de01588050c2601642ca92cd067a00945418031950a01644028901266a185c3e790c300622f445508cc5267e2c3402980fb12c2425c84c8003096636ec3068419249500c640293350c2e1f3438987d50e521f3c3b6846102d6273c4cd8263085210bc42b840b0812037c1c481af039e02aa012c8050c2615ac5f3883b09fe009448086170faa1f343968713006200dc0b589cf1462266c51593c32156) (q (ReplayFast.packedGroup 6 0xacc486801712ae181404c8263080e002422d85db0a022562009c011005a165c01e800908b6163c009802b8022165c00480050c4a02640158526805b007c0578099005a00be06780a2805b237c05180af013201bc9fb88e8803f0044002801d015e002431280190cce007c07e80110002001415980992a3e0474aa0401f803a007c04c8029005706b4013ca110145007e00080990b22162400f804d23d5007e0088009000a189400c80010cce03f4aa0401d80220014159801d0b22162400f8ad70022161c00480050c4a006404c845b0cce042c0178b05003600566c186530029007e00880050002002431280190b0e4b5422d80990b12163c013810b000603b400d82b328ca005c0e58ca7003e2a5a013c0110132002422d8027003638843ba871104fe06b4014c011000a002431286670dee00a2013c011000a0acc5e2401d8022002422d80cd0131005e5098010800b004433386090c5241a40168011005600040028017004e02642fb800908b6199c00691b9022a1b1caa29069004a1afc29e879511c2007424384b7059e35ac2c7801b12a100ae0089069015e00fc04c80dd0082004400280012a8a00242388115004e1b1c33386090c52153400b80990bee116c00e803b0f2a228425b859725aa006c3a788ad0056025a020c011000a000401f9545001211c408a80270d8e026406e86670c1218a42a6801708b6056c4568595003a00ec3ca88a1096e010201fc0110cce1824314802d8012001400080ed08b600b405a40339ca20042016c0111ca2100a013cb65002100160138005002218cc01f8167013217dc004845b147200b40198587007a2d9425b879512ad00ce008803f02ce02642fb800908b64b6a016c011007e059c04c85f70012116c0268aed25b500160088027000a182c01f816705a202642fb800908b6199c051863914722574026898511da079c0238284804f001401f817f124e25ec008904f0a9a00fc0bf80270b462d944ba4027807e05fc31c80990bee009c1008954804f004401f817f0c720b4404c85f70cce0134013897711ca1f7c0ce81e70e02172c82f4005802200145b285ac800b004401f817f02ce02642fb800908b60014051891b12f618e451c895d009a4cec4768033015d0016008804b009200fc16886670ad201b405781950226001414280eb02f20c0c28e802d2049012e8b3801080930044834803f02fe100a022c519100200140bc80ae807f004433382d1064100f6008866700ad00ae2c786e50ea61ee401581d90925007e2a98102803b100c70540158022006482780010cce0bdc1888d83061600fc05780152a3e009400e9544802b028c00880190622000407692d5015e007c17b803f007a0044000800908b60bb404c8025049e399c7b588e10e0616c400a403fa0d2004201ece6f04763d0c7308f3f1e6a07741618f231dfa339c08c401f848639ba00cc01120d2007c03683ad003200f40cb8677007e19cc3ed9363013a22ca00cc00101da006429840438046406a020c01b25a900ee2fb8078805f0b4400186548047409c0208e9280030044304846d000205dc236800900020ad406a4001802202e4236802301b60594000866307f600ba000c01108da008c05c816510f20004004825f01b60d8c1a8851d0776169c3d14023802211b430886270c82192c27e93308043056c018930e802b03342e8925a801b486400a800c803b0c741679541049e401c16f80a2801b01f40064019801a46e40048113004a00ea00ac0d1003a0064334817f09560b440a58b9309f21f6c6e9846f08e2545c011884707c2024c00a8020804700642558643018e4b3200ec0d1002211c40bf82d10cd2007418e8b93103605fc25582d102963ba442387dd002a538200ec2e9003a15da010c0230042012a015c389005501061bf802a807f0ddc015403586ea00aa018c45d005500962af802a804711fc0904003894a000a010c4190005007e31d8002802f03b440c4013867a4c3a006c00d06f50046009800d8022005c00f8507014206b400694830002183c05e87cd20961f3c86185f30ace039c001804129f2166c51991fb0055007e00b806b0006003400b801f008a06b430980211492013a010c0bd0f9e430c8ed85f301de3f5200fc00d002e000400b801f00d2005c31d800d19ce4394062401f803e008400680350042019c00b401fa682003405e87cf2186005c4028069035a09b400f8aa700f500860068001002d003600b800d00aa00845f38017001a292402c81ad160a00c2010c01713be003200bc0990042005c011803f0b2e00940d688050b1202ca01fc597004a06b440293351202185c3e790c30166546c13f8bd1051a037406089ce804b05b401240238042005c008802313be009448081ad100a018405940238c6a005c00888050b12055c4ef861318fa4db200bc02100222014a418017004620b44de4023802e0f3c00888050be60304011875b0f9e29dc515805119ad005e1e794830042004440280af002e0304011875b0f9e2bc4480803f124e2f8471a8cdc802f2f9c021801716522b5c71a8ae28087520c5f38805168900fe402875b0f9a1c4c5f3845f25da4bd406f80d7139e28ac2bf8e57037a098c0d7803f0155005e00b8557189500c6402898901662e52011c8050eb61f5439685ad17a6008440280af0c26) (ReplayFast.packedGroup 5 0x3c2a68255002e261408080a2802f16240124005800a23b404c8005015e06c42c8801701321c3413b85d31ad1005e34180331309001605785a3002e0014031802b85b6028a00bc00f0a9a168c31980990bee14f400b400d8bee0032003c007001d009631a859d0f7900862d68f68801f003c01280210b122612010c0010042009401594e9015e0954a2b933d006e03044ae8013001900ae04c88ed005e02ba012c0010c660084a7480af0026009492f8aed004200d4000809912ca25dc01c8ad9018203b401591ed00763c6c3448013006100e600585970c6600e40514035800218cca74859f0b1202bc009802527fd008601a801f0132028c0578001007a00a4060803f256a1624010403d8c6601bc2cf8020806b000400b8591003e18cca7480990c7e1c4405781b100e1001e01a8006803300640034009801225a2019c59d00bd001e019803d0806001a002c0050ef500fe0028c6680230e34008403d82de004201dc0051d6500de00294c2806b1884008402d800a24d2015c005030d00a60028932804f00144544023800a24e2010c0051279007e0028940803b001449d40198c4a004200bc00511b5002604c8017001222ba00bc633015e004c00289350bee0094006807912a20304470400fa9020042003c011001e001c811901b038e00d47498d59202d001e002800700660612003c005000200647a680991c0e38240038c67002e1534057925f0b1247aa00bd027004a02ba003c0070d4a001c021851d002e002c02240078032023c008869d000e450c8c5401b8ac6004200cce0b2036006c00c9199011d006600c83468037466401140198022187c0a14017800a02fc07940158b1e0082009c00f00210036012858f24bd00260578011001e009400680090c6e53a44b4821512c90036002893512c2007401286f28013004401b8005802200340008005056602642fb80af121e00544a8858f0012004c362876112ca2b7400b896280130044000800d000a00544a882b3121e02bc004862500320264333801b035a06c44708965120e04ac001855512c5006e04c8001001a00544a8858f004d00560088009000a189400c866701fa00442ca800505660034000890f015e02642fb8015003618dc08e88e1005206b497f87110c7e00762c48964802b004400480050c4a006400a400da9060032009c011000a02bc00080ed0c6a0024312801723da25f42a98d54801b004400282b30012189404c8001003a003406e80af003e00b41678597002e022c009951f115a1de445a85531fe60fec1c5851f23da13fc2ce8106802700b42cb801f007a004c01d833d15b200aa01dc011000a))) (q (ReplayFast.packedGroup 3 0x239a002c2230cc1000600086c68007001c0078019000a002c009800900da00540d98011120e000c00f84ef00450056000802d0062005c011400b802a000404c8009005a03740078019000a004c29480ed001600842d1801e80170004003802d01ba00c4005802300da14c43b480290b1e056c0414015804e00260008025015e00140098015005e0024018802b12f500be009806d002e00ac45d40178a5200442d6809b0d4500560578005004a02642fb8001000e003c00c8013002e00ac45d897b12d203040d9890712ba0054001402b8056457a00bc00f00321534009806d0d32004412a8017116d009604c80af0bee) (q (ReplayFast.packedGroup 1 0x744c08255000e00244ab80c10146000400240098006003c00d89810c66026400e800d015d001e00189810c660264057801d04aa003c2a685f729aa) (ReplayFast.packedGroup 0 0x13001e006c04c80af0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37207 : (runProg 6 (evenMask 217) (s37207,get4 s37207 0) p37207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h64 h76 h84 h87 h90 h93 h99 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s37207 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3985 u12 12) u76 76) u90 90),(R Z7693 u28 28),(R u1 Z5 1)⟩,⟨Z1083,Z4995,Z1083,Z1083⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5522 u93 93),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z3029 57),(R Z6535 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z269,Z4547,Z269,Z269⟩,⟨Z1341,(R Z5117 u84 84),Z1341,Z1341⟩,⟨Z2308,(R Z5686 u127 127),Z2308,Z2308⟩,⟨Z3333,(R Z6811 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z599,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z599,Z599⟩,⟨Z1639,Z5261,Z1639,Z1639⟩,⟨(R u57 Z2518 57),Z5976,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z7059,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1833,(R Z5392 u90 90),Z1833,Z1833⟩,⟨Z2743,(R Z6268 u99 99),Z2743,Z2743⟩,⟨Z3737,Z7303,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4071,(R (R Z7754 u28 28) u40 40),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1118,(R Z5035 u127 127),Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R Z5549 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3115,Z6596,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4734 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1381,(R (R Z5153 u84 84) u117 117),Z1381,Z1381⟩,⟨(R u126 Z2380 126),(R Z5734 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,Z6883,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z4815 u12 12) u76 76) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1658,(R Z5303 u117 117),Z1658,Z1658⟩,⟨(R (R u114 Z2608 114) u122 122),Z6031,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3594,Z7083,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z847 65),Z4922,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1868 u99 99),(R Z5424 u93 93),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u56 Z2828 56),Z6340,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3784,(R (R Z7446 u28 28) u99 99),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4183 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5065 u84 84),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2188 u122 122),Z5588,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 Z3195 126),Z6672,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1459,(R Z5193 u90 90),Z1459,Z1459⟩,⟨(R Z2423 u43 43),(R Z5779 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,Z6899,Z3443,Z3443⟩⟩,⟨⟨Z693,(R (R (R Z4837 u12 12) u76 76) u127 127),Z693,Z693⟩,⟨Z1723,(R (R Z5326 u90 90) u127 127),Z1723,Z1723⟩,⟨Z2652,Z6108,Z2652,Z2652⟩,⟨Z3633,Z7124,Z3633,Z3633⟩⟩,⟨⟨(R Z940 u23 23),Z4953,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5456,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2933 57),(R Z6412 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3832,Z7521,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4313 u93 93),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1235,(R Z5090 u84 84),Z1235,Z1235⟩,⟨Z2256,Z5630,Z2256,Z2256⟩,⟨(R Z3234 u64 64),Z6737,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4774 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1569,(R Z5227 u93 93),Z1569,Z1569⟩,⟨Z2488,(R Z5864 u117 117),Z2488,Z2488⟩,⟨Z3498,(R Z6954 u40 40),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4861 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1757 114),(R (R Z5348 u90 90) u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2686,Z6188,Z2686,Z2686⟩,⟨Z3670,(R Z7158 u40 40),Z3670,Z3670⟩⟩,⟨⟨(R Z992 u28 28),(R Z4974 u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1966,(R Z5490 u117 117),Z1966,Z1966⟩,⟨(R u121 Z2956 121),(R Z6476 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3874,(R Z7593 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4011 u12 12) u76 76),(R Z7723 u40 40),(R u1 Z13 1)⟩,⟨(R Z1100 u30 30),Z5007,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2091 57),(R (R Z5531 u93 93) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6551 u28 28) u40 40),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z291,(R Z4587 u127 127),Z291,Z291⟩,⟨(R Z1363 u28 28),(R Z5125 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2318 u46 46),(R Z5701 u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3341,Z6817,Z3341,Z3341⟩⟩,⟨⟨Z609,(R (R Z4800 u12 12) u76 76),Z609,Z609⟩,⟨Z1643,(R Z5267 u127 127),Z1643,Z1643⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z5992 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3564,Z7067,Z3564,Z3564⟩⟩,⟨⟨Z811,(R Z4904 u84 84),Z811,Z811⟩,⟨(R Z1844 u40 40),(R Z5398 u90 90),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6280,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3750,Z7339,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4093,(R (R Z7762 u28 28) u40 40),(R u1 Z38 1)⟩,⟨Z1124,(R Z5041 u127 127),Z1124,Z1124⟩,⟨(R Z2157 u46 46),(R (R Z5562 u93 93) u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3119 u122 122),Z6616,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4738 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,(R (R Z5168 u84 84) u117 117),Z1389,Z1389⟩,⟨(R u126 Z2388 126),(R Z5746 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,Z6887,Z3388,Z3388⟩⟩,⟨⟨Z657,(R (R (R Z4821 u12 12) u76 76) u93 93),Z657,Z657⟩,⟨(R u1 Z1669 1),(R (R Z5309 u117 117) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2613,Z6044,Z2613,Z2613⟩,⟨Z3608,Z7093,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z856 65),(R Z4933 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R (R Z5430 u93 93) u127 127),Z1876,Z1876⟩,⟨Z2839,Z6360,Z2839,Z2839⟩,⟨Z3801,Z7490,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4199 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,(R (R Z5072 u84 84) u127 127),Z1182,Z1182⟩,⟨(R u107 Z2225 107),Z5598,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3201 126),(R Z6683 u40 40),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R Z5201 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2428 107),Z5818,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3449,Z6923,Z3449,Z3449⟩⟩,⟨⟨Z700,(R (R Z4844 u12 12) u76 76),Z700,Z700⟩,⟨Z1740,(R (R Z5330 u90 90) u93 93),Z1740,Z1740⟩,⟨(R Z2663 u99 99),Z6124,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3644,(R Z7129 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u87 Z961 87),Z4958,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1943,(R Z5463 u127 127),Z1943,Z1943⟩,⟨(R u57 Z2938 57),Z6428,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3840,(R Z7541 u40 40),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4379 u93 93),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u57 Z1245 57),(R Z5097 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2269 107),Z5645,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3306 126),Z6764,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4780 u12 12) u76 76) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u87 Z1584 87),Z5239,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2495,Z5878,Z2495,Z2495⟩,⟨Z3505,Z6988,Z3505,Z3505⟩⟩,⟨⟨Z761,(R (R (R Z4867 u12 12) u76 76) u127 127),Z761,Z761⟩,⟨(R Z1787 u43 43),(R Z5356 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u114 Z2706 114),Z6212,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3677,Z7169,Z3677,Z3677⟩⟩,⟨⟨Z1041,Z4979,Z1041,Z1041⟩,⟨Z1975,(R (R Z5505 u117 117) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2960 121),(R Z6496 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3878,(R Z7605 u99 99),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7737 u28 28),(R u1 Z17 1)⟩,⟨Z1107,Z5013,Z1107,Z1107⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5537 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6564 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4647 u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1369,(R (R Z5134 u84 84) u117 117),Z1369,Z1369⟩,⟨Z2323,Z5710,Z2323,Z2323⟩,⟨Z3355,(R (R Z6841 u28 28) u99 99),Z3355,Z3355⟩⟩,⟨⟨Z621,(R (R Z4805 u12 12) u76 76),Z621,Z621⟩,⟨Z1650,(R Z5276 u127 127),Z1650,Z1650⟩,⟨(R u114 Z2587 114),Z6008,(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3570,(R Z7072 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z821 1),(R Z4909 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1858,(R (R Z5411 u90 90) u127 127),Z1858,Z1858⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6296,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3756,(R Z7379 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4115,(R Z7808 u40 40),(R u1 Z42 1)⟩,⟨Z1128,(R (R Z5053 u117 117) u127 127),Z1128,Z1128⟩,⟨Z2166,(R (R Z5568 u93 93) u117 117),Z2166,Z2166⟩,⟨Z3124,(R (R Z6636 u40 40) u99 99),Z3124,Z3124⟩⟩,⟨⟨Z387,(R (R Z4743 u12 12) u76 76),Z387,Z387⟩,⟨Z1393,(R (R Z5174 u84 84) u117 117),Z1393,Z1393⟩,⟨(R u126 Z2394 126),Z5763,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3415,(R Z6891 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4826 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5315 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,Z6060,Z2629,Z2629⟩,⟨Z3613,Z7103,Z3613,Z3613⟩⟩,⟨⟨Z875,(R Z4940 u90 90),Z875,Z875⟩,⟨Z1893,(R Z5439 u117 117),Z1893,Z1893⟩,⟨(R u56 Z2882 56),(R Z6376 u99 99),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3808,Z7500,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4251 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 Z1197 56),(R (R Z5077 u84 84) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z5609,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 Z3208 126),Z6712,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z440,(R (R (R Z4763 u12 12) u76 76) u84 84),Z440,Z440⟩,⟨(R u126 Z1542 126),Z5210,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5833 u117 117),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3455,Z6932,Z3455,Z3455⟩⟩,⟨⟨Z704,(R (R Z4849 u12 12) u76 76),Z704,Z704⟩,⟨(R u114 Z1746 114),(R (R Z5338 u90 90) u93 93),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u56 Z2672 56),Z6148,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3651,(R Z7134 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z974,Z4964,Z974,Z974⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5469 u117 117),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z2943 57),Z6444,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3860,(R Z7578 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5103 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2274 107),(R Z5652 u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3319,Z6794,Z3319,Z3319⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5248,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2500,Z5930,Z2500,Z2500⟩,⟨Z3519,(R Z6997 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z773,(R (R Z4881 u12 12) u76 76),Z773,Z773⟩,⟨(R Z1791 u43 43),(R Z5366 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2723,Z6236,Z2723,Z2723⟩,⟨Z3712,(R Z7248 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R Z1049 u23 23),Z4984,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1993 7),(R Z5511 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6512,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨Z3882,(R Z7623 u40 40),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4061,(R Z7746 u28 28),(R u65 Z23 65)⟩,⟨Z1113,(R Z5020 u127 127),Z1113,Z1113⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5543 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6580,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4715 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1374,(R Z5146 u84 84),Z1374,Z1374⟩,⟨Z2342,Z5727,Z2342,Z2342⟩,⟨Z3373,(R (R Z6864 u40 40) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z4811 u12 12) u76 76),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1654,Z5290,Z1654,Z1654⟩,⟨(R u114 Z2598 114),Z6020,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3579,Z7078,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z830 1),(R Z4916 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1862,(R Z5418 u93 93),Z1862,Z1862⟩,⟨(R u126 Z2818 126),Z6316,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3760,(R Z7424 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4129 u84 84),(R (R Z7825 u40 40) u99 99),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5059 u84 84) u93 93),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R Z2183 u122 122),(R (R Z5580 u93 93) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6652 u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4749 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5186 u84 84) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2405,Z5769,Z2405,Z2405⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩,⟨⟨Z683,(R (R Z4831 u12 12) u76 76),Z683,Z683⟩,⟨(R u65 Z1704 65),(R Z5320 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,(R Z6084 u40 40),Z2635,Z2635⟩,⟨Z3618,Z7114,Z3618,Z3618⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4947 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5444,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6404,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3827,(R Z7515 u99 99),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z157,(R Z4275 u90 90),Z157,Z157⟩,⟨(R u56 Z1202 56),(R (R Z5083 u84 84) u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5615,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3230,Z6732,Z3230,Z3230⟩⟩,⟨⟨Z457,(R (R (R Z4768 u12 12) u76 76) u90 90),Z457,Z457⟩,⟨Z1556,(R Z5221 u127 127),Z1556,Z1556⟩,⟨Z2482,(R Z5846 u127 127),Z2482,Z2482⟩,⟨Z3470,Z6938,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,(R Z5342 u90 90),Z1753,Z1753⟩,⟨Z2676,Z6172,Z2676,Z2676⟩,⟨Z3661,Z7148,Z3661,Z3661⟩⟩,⟨⟨Z982,(R Z4968 u93 93),Z982,Z982⟩,⟨Z1957,(R Z5484 u117 117),Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z6460,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3864,(R Z7589 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z262,Z4441,Z262,Z262⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5110 u84 84) u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2282,Z5667,Z2282,Z2282⟩,⟨Z3323,Z6805,Z3323,Z3323⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R (R Z4789 u12 12) u76 76) u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1634,Z5256,Z1634,Z1634⟩,⟨Z2504,Z5960,Z2504,Z2504⟩,⟨Z3525,Z7054,Z3525,Z3525⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4887 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1822,(R Z5375 u90 90),Z1822,Z1822⟩,⟨Z2735,Z6252,Z2735,Z2735⟩,⟨Z3727,(R Z7297 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z1077,(R Z4990 u127 127),Z1077,Z1077⟩,⟨Z2067,(R (R Z5517 u93 93) u117 117),Z2067,Z2067⟩,⟨Z3018,Z6524,Z3018,Z3018⟩,⟨(R (R Z3973 u12 12) u76 76),(R Z7643 u28 28),(R (R Z3973 u12 12) u76 76),(R (R Z3973 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3995 u12 12) u76 76) u93 93),(R Z7695 u28 28),(R u1 Z6 1)⟩,⟨Z1088,Z4997,Z1088,Z1088⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5524 u93 93),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z3031 57),(R Z6536 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z270,(R Z4551 u127 127),Z270,Z270⟩,⟨Z1358,(R Z5119 u84 84),Z1358,Z1358⟩,⟨Z2310,(R Z5689 u117 117),Z2310,Z2310⟩,⟨Z3335,(R Z6813 u40 40),Z3335,Z3335⟩⟩,⟨⟨Z602,(R (R (R Z4797 u12 12) u76 76) u90 90),Z602,Z602⟩,⟨Z1640,Z5263,Z1640,Z1640⟩,⟨(R u57 Z2521 57),Z5980,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3547,Z7060,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z4899 u12 12) u76 76) u117 117),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1834,(R (R Z5393 u90 90) u117 117),Z1834,Z1834⟩,⟨Z2744,Z6272,Z2744,Z2744⟩,⟨Z3738,Z7305,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z35,Z4079,(R (R Z7759 u28 28) u40 40),Z35⟩,⟨Z1119,Z5037,Z1119,Z1119⟩,⟨Z2136,(R (R Z5550 u93 93) u127 127),Z2136,Z2136⟩,⟨Z3116,Z6600,Z3116,Z3116⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z4735 u12 12) u76 76) u90 90),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1384,(R Z5155 u84 84),Z1384,Z1384⟩,⟨(R u126 Z2382 126),Z5736,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,Z6884,Z3384,Z3384⟩⟩,⟨⟨Z652,(R (R (R Z4816 u12 12) u76 76) u93 93),Z652,Z652⟩,⟨Z1659,Z5305,Z1659,Z1659⟩,⟨(R (R u114 Z2610 114) u122 122),Z6032,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3595,Z7084,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z851 65),(R Z4923 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1869 u99 99),(R Z5426 u93 93),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u56 Z2830 56),Z6348,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3786,(R Z7447 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4187 u84 84) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5068 u84 84),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u107 Z2219 107),Z5591,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3197 126),(R Z6673 u40 40),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R Z5195 u90 90),Z1461,Z1461⟩,⟨Z2425,(R Z5782 u127 127),Z2425,Z2425⟩,⟨Z3445,Z6900,Z3445,Z3445⟩⟩,⟨⟨Z695,(R (R Z4838 u12 12) u76 76),Z695,Z695⟩,⟨Z1734,(R (R Z5327 u90 90) u93 93),Z1734,Z1734⟩,⟨Z2657,Z6112,Z2657,Z2657⟩,⟨Z3635,Z7126,Z3635,Z3635⟩⟩,⟨⟨(R Z942 u23 23),Z4954,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1924,Z5457,Z1924,Z1924⟩,⟨(R u57 Z2935 57),Z6416,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3833,(R (R Z7526 u28 28) u40 40),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4367 u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5091 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,(R Z5631 u127 127),Z2259,Z2259⟩,⟨(R Z3235 u64 64),(R Z6738 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4776 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1574 u23 23),(R (R Z5231 u93 93) u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2489,(R Z5868 u127 127),Z2489,Z2489⟩,⟨Z3500,Z6955,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4863 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 Z1758 114),(R Z5350 u90 90),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2694 114),Z6192,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3671,Z7159,Z3671,Z3671⟩⟩,⟨⟨(R Z996 u28 28),(R (R Z4975 u93 93) u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1968,Z5492,Z1968,Z1968⟩,⟨(R u121 Z2957 121),Z6480,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3875,(R Z7594 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4019 u12 12) u76 76),(R Z7726 u40 40),(R u1 Z14 1)⟩,⟨(R Z1101 u30 30),(R Z5008 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2093 57),(R Z5532 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3048 121),(R (R Z6552 u28 28) u40 40),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z292,(R Z4635 u117 117),Z292,Z292⟩,⟨(R Z1364 u28 28),(R (R Z5126 u84 84) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2319 u46 46),(R (R Z5704 u117 117) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3351,(R Z6829 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z615,(R (R Z4801 u12 12) u76 76),Z615,Z615⟩,⟨Z1644,Z5270,Z1644,Z1644⟩,⟨(R u121 (R u114 Z2542 114) 121),Z5996,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3566,Z7068,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4905 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1855,(R (R Z5399 u90 90) u117 117),Z1855,Z1855⟩,⟨(R u62 Z2780 62),Z6284,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3752,Z7349,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4101,(R Z7765 u28 28),(R u1 Z39 1)⟩,⟨Z1125,(R Z5047 u117 117),Z1125,Z1125⟩,⟨(R Z2159 u46 46),(R Z5564 u93 93),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3120 u122 122),Z6620,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4739 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1390,(R Z5170 u84 84),Z1390,Z1390⟩,⟨(R u126 Z2390 126),(R Z5748 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3390,Z6888,Z3390,Z3390⟩⟩,⟨⟨Z663,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z5312 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z6048,Z2619,Z2619⟩,⟨Z3609,Z7096,Z3609,Z3609⟩⟩,⟨⟨Z859,Z4935,Z859,Z859⟩,⟨Z1879,Z5433,Z1879,Z1879⟩,⟨Z2842,(R Z6364 u28 28),Z2842,Z2842⟩,⟨Z3803,(R Z7491 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4201,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R (R Z5073 u84 84) u90 90),Z1193,Z1193⟩,⟨(R u107 Z2228 107),Z5601,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3202 126),(R Z6688 u40 40),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R (R Z5204 u90 90) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z5819 u117 117),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3451,Z6924,Z3451,Z3451⟩⟩,⟨⟨Z701,(R (R (R Z4845 u12 12) u76 76) u117 117),Z701,Z701⟩,⟨(R u114 Z1741 114),(R (R Z5332 u90 90) u93 93),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R Z2665 u99 99),Z6128,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3645,(R Z7131 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4959,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5465,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u57 Z2939 57),(R Z6432 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3854,Z7563,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4383 u93 93),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R (R Z5098 u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2270 107),(R Z5646 u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6775,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4782 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5243 u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2497,Z5890,Z2497,Z2497⟩,⟨Z3506,(R Z6992 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z762,(R (R Z4876 u12 12) u76 76),Z762,Z762⟩,⟨Z1788,(R Z5358 u90 90),Z1788,Z1788⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6216 u40 40),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3707,Z7172,Z3707,Z3707⟩⟩,⟨⟨(R Z1044 u23 23),Z4980,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1976,(R Z5508 u127 127),Z1976,Z1976⟩,⟨(R u121 Z2961 121),Z6500,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3879,Z7608,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4041 u12 12) u76 76),(R Z7739 u28 28),(R u1 Z18 1)⟩,⟨Z1108,Z5016,Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R (R Z5538 u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R Z6568 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4659 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1370,(R Z5140 u84 84),Z1370,Z1370⟩,⟨Z2332,(R Z5713 u117 117),Z2332,Z2332⟩,⟨Z3357,(R (R Z6843 u28 28) u40 40),Z3357,Z3357⟩⟩,⟨⟨Z623,(R (R Z4806 u12 12) u76 76),Z623,Z623⟩,⟨Z1651,Z5285,Z1651,Z1651⟩,⟨(R u114 Z2589 114),(R Z6011 u40 40),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3572,Z7073,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z823 1),(R Z4910 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,(R (R Z5413 u90 90) u117 117),Z1859,Z1859⟩,⟨(R u62 Z2792 62),Z6300,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3757,Z7384,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4119 u127 127),(R Z7810 u40 40),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5056 u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2171,(R Z5570 u93 93),Z2171,Z2171⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6640 u99 99),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4744 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,(R (R Z5177 u84 84) u127 127),Z1427,Z1427⟩,⟨Z2401,(R Z5764 u117 117),Z2401,Z2401⟩,⟨Z3422,Z6892,Z3422,Z3422⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4827 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5316 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2630,Z6068,Z2630,Z2630⟩,⟨Z3614,Z7105,Z3614,Z3614⟩⟩,⟨⟨(R Z887 u50 50),(R Z4941 u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1894,Z5441,Z1894,Z1894⟩,⟨(R u56 Z2885 56),Z6380,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3809,(R Z7505 u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4259 u90 90) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1199,(R (R Z5078 u84 84) u90 90),Z1199,Z1199⟩,⟨(R u107 Z2238 107),Z5610,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3209 126),Z6713,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z446,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),Z446,Z446⟩,⟨(R u126 Z1546 126),Z5211,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5834 u117 117) u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3456,Z6933,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4851 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1749,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1749,Z1749⟩,⟨(R u56 Z2673 56),(R Z6152 u40 40),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3653,(R Z7135 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z976,(R Z4965 u127 127),Z976,Z976⟩,⟨Z1951,Z5471,Z1951,Z1951⟩,⟨(R u57 Z2944 57),Z6448,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3861,(R Z7583 u40 40),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4419 u93 93) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5105 u84 84) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2276 107),Z5656,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3320,Z6795,Z3320,Z3320⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4786 u12 12) u76 76) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5251,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2501,Z5942,Z2501,Z2501⟩,⟨Z3521,(R Z6999 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z774,(R (R (R Z4882 u12 12) u76 76) u127 127),Z774,Z774⟩,⟨Z1818,(R (R Z5369 u90 90) u117 117),Z1818,Z1818⟩,⟨Z2726,Z6240,Z2726,Z2726⟩,⟨Z3713,(R Z7255 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u87 Z1050 87),Z4986,(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R u7 Z1995 7),(R Z5513 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6515 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z3883,(R Z7625 u40 40),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R (R (R Z7749 u28 28) u40 40) u99 99),(R u65 Z31 65)⟩,⟨Z1114,Z5029,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5544 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6584 u40 40),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4719 u117 117) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1375,(R Z5149 u84 84),Z1375,Z1375⟩,⟨Z2344,(R Z5728 u117 117),Z2344,Z2344⟩,⟨Z3375,(R Z6874 u40 40),Z3375,Z3375⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z4812 u12 12) u76 76) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1655,(R Z5294 u117 117),Z1655,Z1655⟩,⟨(R u114 Z2599 114),Z6024,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3589,Z7080,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4917 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1863,(R Z5419 u93 93),Z1863,Z1863⟩,⟨Z2825,(R Z6324 u99 99),Z2825,Z2825⟩,⟨Z3762,(R Z7434 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4131 u84 84),Z7842,(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5060 u84 84),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R Z2185 u122 122),(R (R Z5582 u93 93) u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6656 u40 40),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5188 u84 84) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2409,(R Z5770 u117 117),Z2409,Z2409⟩,⟨Z3428,(R Z6896 u40 40),Z3428,Z3428⟩⟩,⟨⟨Z684,(R (R Z4833 u12 12) u76 76),Z684,Z684⟩,⟨(R Z1706 u99 99),(R Z5322 u90 90),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2643,Z6092,Z2643,Z2643⟩,⟨Z3619,Z7116,Z3619,Z3619⟩⟩,⟨⟨Z917,(R Z4950 u90 90),Z917,Z917⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5447,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6408,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3828,(R Z7517 u40 40),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4299 u90 90) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1203 u23 23),(R (R Z5086 u84 84) u90 90),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2242,(R Z5616 u127 127),Z2242,Z2242⟩,⟨Z3231,Z6733,Z3231,Z3231⟩⟩,⟨⟨Z458,(R (R Z4771 u12 12) u76 76),Z458,Z458⟩,⟨Z1557,(R Z5222 u93 93),Z1557,Z1557⟩,⟨Z2484,(R Z5848 u117 117),Z2484,Z2484⟩,⟨Z3471,(R Z6941 u40 40),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4857 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1754 114),(R Z5344 u90 90),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u56 Z2683 56),Z6176,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3663,(R (R Z7153 u40 40) u99 99),Z3663,Z3663⟩⟩,⟨⟨Z983,(R Z4969 u93 93),Z983,Z983⟩,⟨Z1962,Z5486,Z1962,Z1962⟩,⟨(R u57 Z2948 57),Z6464,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3866,(R (R Z7590 u28 28) u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z265,(R Z4455 u117 117),Z265,Z265⟩,⟨(R Z1312 u28 28),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2285,(R Z5668 u117 117),Z2285,Z2285⟩,⟨Z3326,Z6807,Z3326,Z3326⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4791 u12 12) u76 76) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1635,(R Z5257 u127 127),Z1635,Z1635⟩,⟨Z2505,Z5964,Z2505,Z2505⟩,⟨Z3527,Z7055,Z3527,Z3527⟩⟩,⟨⟨Z782,(R (R (R Z4888 u12 12) u76 76) u127 127),Z782,Z782⟩,⟨Z1826,(R Z5377 u90 90),Z1826,Z1826⟩,⟨Z2738,(R Z6256 u28 28),Z2738,Z2738⟩,⟨Z3729,Z7298,Z3729,Z3729⟩⟩,⟨⟨Z1079,Z4991,Z1079,Z1079⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5519 u93 93),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z3019 57),Z6525,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z3975 u12 12) u76 76),(R Z7650 u28 28),(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3997 u12 12) u76 76),(R Z7696 u28 28),(R u1 Z7 1)⟩,⟨(R Z1097 u30 30),(R Z5001 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2083,(R Z5525 u93 93),Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R (R Z6544 u28 28) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z271,(R Z4575 u117 117),Z271,Z271⟩,⟨Z1359,(R Z5122 u84 84),Z1359,Z1359⟩,⟨Z2313,(R Z5692 u127 127),Z2313,Z2313⟩,⟨Z3337,Z6814,Z3337,Z3337⟩⟩,⟨⟨Z605,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z605,Z605⟩,⟨Z1641,(R Z5264 u117 117),Z1641,Z1641⟩,⟨(R u57 Z2522 57),Z5984,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3550,(R Z7063 u40 40),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1838,(R Z5395 u90 90),Z1838,Z1838⟩,⟨Z2745,(R Z6276 u40 40),Z2745,Z2745⟩,⟨Z3739,Z7316,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4089,(R (R Z7760 u28 28) u40 40),(R u1 Z36 1)⟩,⟨Z1121,(R Z5038 u117 117),Z1121,Z1121⟩,⟨Z2140,(R Z5559 u93 93),Z2140,Z2140⟩,⟨Z3117,(R Z6604 u99 99),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4736 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,(R (R Z5156 u84 84) u127 127),Z1386,Z1386⟩,⟨(R u126 Z2384 126),(R Z5737 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,Z6885,Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R (R Z4818 u12 12) u76 76) u93 93),Z653,Z653⟩,⟨(R u1 Z1663 1),(R Z5306 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6036,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3596,(R Z7085 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z853 65),Z4925,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1870,(R (R Z5427 u93 93) u117 117),Z1870,Z1870⟩,⟨Z2836,Z6352,Z2836,Z2836⟩,⟨Z3787,(R Z7449 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4191 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5069 u84 84) u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u107 Z2221 107),Z5596,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3198 126),(R Z6675 u40 40),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,(R Z5196 u90 90),Z1464,Z1464⟩,⟨(R Z2426 u43 43),(R (R Z5785 u117 117) u127 127),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3446,Z6918,Z3446,Z3446⟩⟩,⟨⟨Z696,(R (R Z4839 u12 12) u76 76),Z696,Z696⟩,⟨(R Z1735 u50 50),(R (R Z5328 u90 90) u93 93),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2660 u99 99),Z6116,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3641,Z7127,Z3641,Z3641⟩⟩,⟨⟨(R Z943 u23 23),Z4955,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1931,(R Z5460 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2936 57),Z6420,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3835,(R Z7527 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4369 u93 93),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u57 Z1242 57),(R Z5092 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2264 u12 12) u43 43),Z5636,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3302 126),(R Z6743 u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z473,(R (R Z4777 u12 12) u76 76),Z473,Z473⟩,⟨(R Z1577 u23 23),(R Z5233 u93 93),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2490,(R (R Z5871 u117 117) u127 127),Z2490,Z2490⟩,⟨Z3501,(R Z6961 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,(R (R Z5351 u90 90) u127 127),Z1760,Z1760⟩,⟨(R u114 Z2695 114),Z6200,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3672,(R Z7163 u40 40),Z3672,Z3672⟩⟩,⟨⟨Z1023,(R Z4977 u93 93),Z1023,Z1023⟩,⟨Z1971,(R Z5493 u127 127),Z1971,Z1971⟩,⟨(R u121 Z2958 121),Z6484,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3876,(R Z7595 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4023 u12 12) u76 76),Z7732,(R u1 Z15 1)⟩,⟨Z1103,Z5010,Z1103,Z1103⟩,⟨(R u57 Z2100 57),(R Z5534 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6560 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z293,Z4643,Z293,Z293⟩,⟨(R Z1365 u28 28),(R Z5127 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2320 u46 46),(R Z5707 u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3352,Z6837,Z3352,Z3352⟩⟩,⟨⟨Z618,(R (R Z4802 u12 12) u76 76),Z618,Z618⟩,⟨Z1646,(R Z5273 u117 117),Z1646,Z1646⟩,⟨(R u121 Z2547 121),Z6000,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z7069,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z817 1),(R Z4906 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1856,(R Z5401 u90 90),Z1856,Z1856⟩,⟨(R u62 Z2781 62),Z6288,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3754,(R Z7358 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4105 u117 117),(R Z7768 u28 28),(R u1 Z40 1)⟩,⟨Z1126,(R Z5050 u127 127),Z1126,Z1126⟩,⟨(R Z2161 u46 46),(R (R Z5565 u93 93) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3121 u122 122),Z6628,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4740 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,(R (R Z5171 u84 84) u127 127),Z1391,Z1391⟩,⟨(R u126 Z2391 126),(R (R Z5749 u117 117) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3412,Z6889,Z3412,Z3412⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4824 u12 12) u76 76) u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),(R (R Z5313 u90 90) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2620,Z6052,Z2620,Z2620⟩,⟨Z3610,(R Z7097 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z864,(R Z4937 u90 90),Z864,Z864⟩,⟨Z1885,Z5435,Z1885,Z1885⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6368,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3805,(R Z7496 u40 40),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z87,Z4203,Z87,Z87⟩,⟨Z1194,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1194,Z1194⟩,⟨(R u107 Z2234 107),(R Z5604 u117 117),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3203 126),Z6700,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R Z5206 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,(R Z5828 u117 117),Z2454,Z2454⟩,⟨Z3452,(R Z6927 u40 40),Z3452,Z3452⟩⟩,⟨⟨Z702,(R (R Z4847 u12 12) u76 76),Z702,Z702⟩,⟨Z1743,(R (R Z5333 u90 90) u93 93),Z1743,Z1743⟩,⟨Z2666,(R Z6131 u28 28),Z2666,Z2666⟩,⟨Z3647,(R (R Z7132 u28 28) u40 40),Z3647,Z3647⟩⟩,⟨⟨Z971,Z4961,Z971,Z971⟩,⟨(R (R Z1948 u40 40) u46 46),Z5466,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z2940 57),Z6436,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3858,Z7566,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z4391 u93 93),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u57 Z1253 57),(R Z5100 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2271 107),(R Z5648 u117 117),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3317,(R Z6783 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4783 u12 12) u76 76) u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1606,Z5245,Z1606,Z1606⟩,⟨Z2498,Z5898,Z2498,Z2498⟩,⟨Z3512,(R (R Z6994 u28 28) u99 99),Z3512,Z3512⟩⟩,⟨⟨Z768,(R (R Z4878 u12 12) u76 76),Z768,Z768⟩,⟨(R Z1789 u43 43),(R (R Z5362 u90 90) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2720,Z6224,Z2720,Z2720⟩,⟨Z3708,Z7184,Z3708,Z3708⟩⟩,⟨⟨(R Z1046 u23 23),Z4981,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1990 7),(R Z5509 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z6504,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3880,(R (R Z7613 u40 40) u99 99),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4047 u12 12) u76 76) u127 127),(R Z7740 u28 28),(R u65 Z21 65)⟩,⟨Z1110,(R Z5017 u117 117),Z1110,Z1110⟩,⟨(R u121 Z2117 121),(R Z5540 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3092 u64 64),Z6572,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4671 u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1372,(R Z5141 u84 84),Z1372,Z1372⟩,⟨Z2334,Z5715,Z2334,Z2334⟩,⟨Z3359,(R Z6846 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z625,(R (R Z4808 u12 12) u76 76),Z625,Z625⟩,⟨Z1652,Z5287,Z1652,Z1652⟩,⟨(R u114 Z2590 114),(R Z6012 u40 40),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3574,Z7074,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z827 1),(R Z4911 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1860,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1860,Z1860⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6304,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3758,(R Z7388 u40 40),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4125 u84 84) u90 90),Z7817,(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5057 u84 84) u90 90),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2173,(R (R Z5571 u93 93) u127 127),Z2173,Z2173⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6644 u99 99),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4746 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5183 u84 84) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2403,Z5766,Z2403,Z2403⟩,⟨Z3424,Z6893,Z3424,Z3424⟩⟩,⟨⟨Z679,(R (R Z4828 u12 12) u76 76),Z679,Z679⟩,⟨(R u65 Z1695 65),(R Z5317 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R Z6076 u99 99),Z2632,Z2632⟩,⟨Z3615,Z7107,Z3615,Z3615⟩⟩,⟨⟨(R u114 Z897 114),(R Z4942 u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1897,(R Z5442 u127 127),Z1897,Z1897⟩,⟨(R u56 Z2891 56),(R Z6384 u40 40),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3823,Z7508,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4263 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 Z1200 56),(R (R Z5080 u84 84) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z5612,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 (R Z3210 u122 122) 126),Z6715,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨Z447,(R (R (R Z4766 u12 12) u76 76) u84 84),Z447,Z447⟩,⟨Z1553,Z5215,Z1553,Z1553⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5837 u127 127),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3458,(R Z6936 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4852 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u114 Z1750 114),(R Z5340 u90 90),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2674,Z6163,Z2674,Z2674⟩,⟨Z3656,(R Z7136 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z977,(R Z4966 u93 93),Z977,Z977⟩,⟨Z1953,(R Z5472 u127 127),Z1953,Z1953⟩,⟨(R u57 Z2945 57),Z6452,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3862,Z7586,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4427,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1296,(R (R Z5107 u84 84) u93 93),Z1296,Z1296⟩,⟨Z2279,(R Z5659 u117 117),Z2279,Z2279⟩,⟨Z3321,(R Z6796 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z493,(R (R (R Z4787 u12 12) u76 76) u90 90),Z493,Z493⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5253,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2502,Z5950,Z2502,Z2502⟩,⟨Z3522,Z7036,Z3522,Z3522⟩⟩,⟨⟨Z778,(R (R Z4884 u12 12) u76 76),Z778,Z778⟩,⟨Z1820,(R Z5371 u90 90),Z1820,Z1820⟩,⟨Z2729,Z6244,Z2729,Z2729⟩,⟨Z3715,Z7293,Z3715,Z3715⟩⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z4987 u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5514 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6516 u40 40),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z3885,Z7632,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4067 u93 93),(R (R Z7752 u28 28) u99 99),(R u65 Z32 65)⟩,⟨Z1115,(R Z5032 u117 117),Z1115,Z1115⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5546 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3102,Z6588,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z308 7),(R Z4731 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1376,(R Z5150 u84 84),Z1376,Z1376⟩,⟨Z2346,Z5730,Z2346,Z2346⟩,⟨Z3376,(R Z6876 u40 40),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z4813 u12 12) u76 76) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1656,Z5296,Z1656,Z1656⟩,⟨(R u114 Z2602 114),Z6028,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3591,Z7081,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z843 65),(R Z4919 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1864,(R Z5421 u93 93),Z1864,Z1864⟩,⟨(R u56 Z2826 56),Z6328,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3763,(R Z7444 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4139 u84 84),(R Z7844 u40 40),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5061 u84 84),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2186 u122 122),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 Z3181 62),Z6660,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2415,Z5772,Z2415,Z2415⟩,⟨Z3430,Z6897,Z3430,Z3430⟩⟩,⟨⟨Z689,(R (R (R Z4834 u12 12) u76 76) u117 117),Z689,Z689⟩,⟨Z1712,(R (R Z5323 u90 90) u117 117),Z1712,Z1712⟩,⟨Z2646,Z6100,Z2646,Z2646⟩,⟨Z3620,(R Z7118 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z926,(R (R Z4951 u90 90) u127 127),Z926,Z926⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5452,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6409 u28 28),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z3829,Z7518,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4307 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u87 Z1210 87),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2253,Z5625,Z2253,Z2253⟩,⟨(R Z3232 u64 64),Z6734,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z459,(R (R Z4772 u12 12) u76 76),Z459,Z459⟩,⟨Z1560,(R Z5223 u93 93),Z1560,Z1560⟩,⟨Z2485,(R (R Z5849 u117 117) u127 127),Z2485,Z2485⟩,⟨Z3472,Z6942,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1755 114),(R Z5345 u90 90),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u56 Z2684 56),Z6180,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3665,(R Z7154 u99 99),Z3665,Z3665⟩⟩,⟨⟨Z986,(R Z4971 u93 93),Z986,Z986⟩,⟨Z1963,(R Z5487 u127 127),Z1963,Z1963⟩,⟨(R u121 Z2954 121),(R Z6468 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3868,(R Z7591 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z267,(R Z4467 u127 127),Z267,Z267⟩,⟨(R Z1313 u30 30),(R (R Z5113 u84 84) u93 93),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2294 u76 76),(R Z5671 u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3328,(R Z6808 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1637,Z5258,Z1637,Z1637⟩,⟨Z2506,Z5968,Z2506,Z2506⟩,⟨Z3531,Z7057,Z3531,Z3531⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4894 u12 12) u76 76) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1827,(R Z5380 u90 90),Z1827,Z1827⟩,⟨Z2740,Z6260,Z2740,Z2740⟩,⟨Z3733,Z7299,Z3733,Z3733⟩⟩,⟨⟨Z1080,Z4992,Z1080,Z1080⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5520 u93 93) u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u57 Z3020 57),Z6532,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7651 u28 28),(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3999 u12 12) u76 76),Z7703,(R u1 Z12 1)⟩,⟨(R Z1098 u30 30),Z5002,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5527 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R (R Z6549 u28 28) u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z290,Z4583,Z290,Z290⟩,⟨Z1360,(R (R Z5123 u84 84) u117 117),Z1360,Z1360⟩,⟨(R Z2316 u46 46),(R Z5698 u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3339,Z6816,Z3339,Z3339⟩⟩,⟨⟨Z606,(R (R (R Z4799 u12 12) u76 76) u93 93),Z606,Z606⟩,⟨Z1642,Z5266,Z1642,Z1642⟩,⟨(R u121 (R u114 Z2535 114) 121),Z5988,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3563,Z7064,Z3563,Z3563⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R (R Z4903 u12 12) u76 76) u127 127),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1839 u40 40),(R (R Z5396 u90 90) u127 127),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2772,Z6277,Z2772,Z2772⟩,⟨Z3741,(R Z7322 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4091,(R (R Z7761 u28 28) u40 40),(R u1 Z37 1)⟩,⟨Z1123,Z5040,Z1123,Z1123⟩,⟨Z2151,(R Z5561 u93 93),Z2151,Z2151⟩,⟨(R Z3118 u122 122),(R Z6612 u40 40),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1388,(R Z5165 u84 84),Z1388,Z1388⟩,⟨(R u126 Z2386 126),(R Z5743 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,Z6886,Z3386,Z3386⟩⟩,⟨⟨Z654,(R (R (R Z4819 u12 12) u76 76) u93 93),Z654,Z654⟩,⟨(R u1 Z1666 1),(R Z5308 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6040,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3606,Z7091,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z854 65),Z4926,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5429 u93 93),Z1871,Z1871⟩,⟨Z2837,Z6356,Z2837,Z2837⟩,⟨Z3789,Z7484,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4197 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1177 87),(R Z5071 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2222 107),(R Z5597 u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3199 126),(R Z6680 u40 40),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),(R Z5197 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2427 u43 43),(R Z5788 u127 127),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3447,Z6919,Z3447,Z3447⟩⟩,⟨⟨Z699,(R (R Z4842 u12 12) u76 76),Z699,Z699⟩,⟨(R Z1736 u50 50),(R (R Z5329 u90 90) u93 93),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2661,Z6120,Z2661,Z2661⟩,⟨Z3642,(R Z7128 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z958,Z4956,Z958,Z958⟩,⟨Z1934,Z5462,Z1934,Z1934⟩,⟨(R u57 Z2937 57),(R Z6424 u99 99),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3837,(R Z7529 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4371 u93 93),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u57 Z1244 57),(R Z5095 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z5643 u117 117),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R u126 Z3303 126),Z6746,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z484,(R (R Z4779 u12 12) u76 76),Z484,Z484⟩,⟨(R Z1579 u23 23),(R (R Z5234 u93 93) u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2491,Z5874,Z2491,Z2491⟩,⟨Z3503,Z6978,Z3503,Z3503⟩⟩,⟨⟨Z758,(R (R Z4866 u12 12) u76 76),Z758,Z758⟩,⟨Z1771,(R Z5352 u90 90),Z1771,Z1771⟩,⟨Z2700,(R Z6208 u99 99),Z2700,Z2700⟩,⟨Z3675,(R Z7165 u40 40),Z3675,Z3675⟩⟩,⟨⟨Z1032,(R (R Z4978 u93 93) u127 127),Z1032,Z1032⟩,⟨Z1974,(R Z5502 u127 127),Z1974,Z1974⟩,⟨(R u121 Z2959 121),Z6492,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3877,(R Z7596 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4031 u12 12) u76 76),(R (R Z7736 u28 28) u40 40),(R u1 Z16 1)⟩,⟨Z1105,(R Z5011 u127 127),Z1105,Z1105⟩,⟨(R u57 Z2102 57),(R Z5535 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3059 121),(R Z6563 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4645 u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1368,(R Z5128 u84 84),Z1368,Z1368⟩,⟨Z2321,Z5709,Z2321,Z2321⟩,⟨Z3353,Z6838,Z3353,Z3353⟩⟩,⟨⟨Z620,(R (R Z4803 u12 12) u76 76),Z620,Z620⟩,⟨Z1649,Z5275,Z1649,Z1649⟩,⟨(R u121 Z2548 121),(R Z6004 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z7071,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4907 u84 84) u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1857,(R (R Z5402 u90 90) u127 127),Z1857,Z1857⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6292,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3755,(R Z7360 u28 28),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4107 u117 117),(R (R Z7798 u40 40) u99 99),(R u1 Z41 1)⟩,⟨Z1127,(R Z5052 u117 117),Z1127,Z1127⟩,⟨(R Z2162 u46 46),(R Z5567 u93 93),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3123 u122 122),(R Z6632 u99 99),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4741 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1392,(R Z5173 u84 84),Z1392,Z1392⟩,⟨(R u126 Z2393 126),(R Z5752 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,Z6890,Z3413,Z3413⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1678 1),(R Z5314 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2623,Z6056,Z2623,Z2623⟩,⟨Z3611,(R Z7100 u99 99),Z3611,Z3611⟩⟩,⟨⟨Z866,(R (R Z4938 u90 90) u93 93),Z866,Z866⟩,⟨Z1888,Z5436,Z1888,Z1888⟩,⟨(R u56 Z2879 56),Z6372,(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3806,Z7499,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4247,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u56 Z1195 56),(R (R Z5076 u84 84) u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z5606,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3207 126),Z6708,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z436,(R (R (R Z4761 u12 12) u76 76) u84 84),Z436,Z436⟩,⟨(R u126 Z1541 126),(R (R Z5207 u90 90) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,(R Z5831 u127 127),Z2461,Z2461⟩,⟨Z3454,Z6928,Z3454,Z3454⟩⟩,⟨⟨Z703,(R (R (R Z4848 u12 12) u76 76) u127 127),Z703,Z703⟩,⟨(R u114 Z1744 114),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u56 Z2671 56),Z6136,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3649,(R Z7133 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z973,(R Z4962 u117 117),Z973,Z973⟩,⟨(R Z1949 u46 46),Z5468,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2941 57),Z6440,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3859,(R Z7568 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4407 u93 93) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z5101 u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2273 107),(R (R Z5649 u117 117) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3318,Z6793,Z3318,Z3318⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4784 u12 12) u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1614,Z5247,Z1614,Z1614⟩,⟨Z2499,Z5918,Z2499,Z2499⟩,⟨Z3517,(R (R Z6996 u28 28) u40 40),Z3517,Z3517⟩⟩,⟨⟨Z772,(R (R (R Z4879 u12 12) u76 76) u117 117),Z772,Z772⟩,⟨(R Z1790 u43 43),(R Z5365 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2722,Z6232,Z2722,Z2722⟩,⟨Z3710,(R Z7217 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z1047 u23 23),Z4983,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u7 Z1992 7),(R Z5510 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z6508 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3881,(R Z7614 u99 99),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4055,(R (R Z7743 u28 28) u40 40),(R u65 Z22 65)⟩,⟨Z1112,Z5019,Z1112,Z1112⟩,⟨(R u121 Z2119 121),(R (R Z5541 u93 93) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6576 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4707 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1373,(R (R Z5144 u84 84) u117 117),Z1373,Z1373⟩,⟨Z2336,(R Z5716 u127 127),Z2336,Z2336⟩,⟨Z3372,(R Z6858 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z632,(R (R (R Z4809 u12 12) u76 76) u117 117),Z632,Z632⟩,⟨Z1653,(R Z5288 u117 117),Z1653,Z1653⟩,⟨(R u114 Z2596 114),Z6016,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3575,(R Z7077 u40 40),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z828 1),(R Z4914 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1861,(R (R Z5417 u90 90) u127 127),Z1861,Z1861⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6308,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3759,(R Z7413 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4127 u84 84) u90 90),(R (R Z7823 u40 40) u99 99),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5058 u84 84),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2177,(R (R Z5577 u93 93) u117 117),Z2177,Z2177⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6648 u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5185 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2404,(R Z5767 u127 127),Z2404,Z2404⟩,⟨Z3425,(R Z6894 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z680,(R (R Z4830 u12 12) u76 76),Z680,Z680⟩,⟨(R u65 Z1703 65),(R Z5319 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2633,Z6080,Z2633,Z2633⟩,⟨Z3616,(R Z7108 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u114 Z909 114),(R Z4944 u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1902,Z5443,Z1902,Z1902⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6400,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3826,(R Z7512 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z141,(R Z4271 u90 90),Z141,Z141⟩,⟨(R u56 Z1201 56),(R (R Z5081 u84 84) u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z5613 u117 117),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3229,Z6716,Z3229,Z3229⟩⟩,⟨⟨Z450,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z450,Z450⟩,⟨Z1554,(R Z5218 u117 117),Z1554,Z1554⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5843 u117 117),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3469,Z6937,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4854 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u114 Z1752 114),(R Z5341 u90 90),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2675,Z6168,Z2675,Z2675⟩,⟨Z3658,(R Z7147 u40 40),Z3658,Z3658⟩⟩,⟨⟨Z980,(R Z4967 u93 93),Z980,Z980⟩,⟨Z1954,Z5481,Z1954,Z1954⟩,⟨(R u57 Z2946 57),(R Z6456 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3863,(R Z7588 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z247,Z4439,Z247,Z247⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5108 u84 84) u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2280,(R Z5662 u127 127),Z2280,Z2280⟩,⟨Z3322,Z6804,Z3322,Z3322⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1633,(R Z5254 u117 117),Z1633,Z1633⟩,⟨Z2503,Z5956,Z2503,Z2503⟩,⟨Z3524,(R Z7043 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1821,(R (R Z5372 u90 90) u127 127),Z1821,Z1821⟩,⟨Z2731,Z6248,Z2731,Z2731⟩,⟨Z3725,Z7294,Z3725,Z3725⟩⟩,⟨⟨Z1076,Z4989,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z5516 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6520,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z3886,Z7639,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4069,(R (R Z7753 u28 28) u99 99),(R u65 Z33 65)⟩,⟨Z1116,Z5034,Z1116,Z1116⟩,⟨(R u121 Z2126 121),(R (R Z5547 u93 93) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3105,Z6592,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1379,(R Z5152 u84 84),Z1379,Z1379⟩,⟨(R u126 Z2377 126),(R Z5731 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,Z6880,Z3378,Z3378⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R (R Z4814 u12 12) u76 76) u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1657,(R Z5297 u127 127),Z1657,Z1657⟩,⟨(R (R u114 Z2607 114) u122 122),Z6029,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3593,Z7082,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4920 u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1866 u99 99),(R Z5423 u93 93),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u56 Z2827 56),(R Z6332 u40 40),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3764,(R Z7445 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4147 u84 84),(R Z7845 u40 40),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5062 u84 84),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2187 u122 122),(R (R Z5586 u93 93) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6664,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5192 u84 84) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2417,(R Z5773 u127 127),Z2417,Z2417⟩,⟨Z3441,Z6898,Z3441,Z3441⟩⟩,⟨⟨Z692,(R (R Z4836 u12 12) u76 76),Z692,Z692⟩,⟨Z1714,(R Z5325 u90 90),Z1714,Z1714⟩,⟨Z2648,Z6104,Z2648,Z2648⟩,⟨Z3632,Z7119,Z3632,Z3632⟩⟩,⟨⟨(R Z938 u23 23),(R Z4952 u93 93),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5454,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6411 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3830,Z7520,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4311 u90 90) u127 127),Z164,Z164⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5088 u84 84) u93 93),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2254,(R Z5628 u117 117),Z2254,Z2254⟩,⟨(R Z3233 u64 64),Z6735,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z460,(R (R Z4773 u12 12) u76 76),Z460,Z460⟩,⟨Z1566,(R Z5224 u93 93),Z1566,Z1566⟩,⟨Z2487,(R Z5852 u127 127),Z2487,Z2487⟩,⟨Z3488,Z6948,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4860 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,(R Z5347 u90 90),Z1756,Z1756⟩,⟨(R u56 Z2685 56),Z6184,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3668,(R Z7156 u99 99),Z3668,Z3668⟩⟩,⟨⟨Z989,(R Z4972 u93 93),Z989,Z989⟩,⟨Z1965,Z5489,Z1965,Z1965⟩,⟨(R u121 Z2955 121),Z6472,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3873,(R (R Z7592 u28 28) u40 40),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z268,(R Z4539 u117 117),Z268,Z268⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5114 u84 84) u93 93) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,Z5680,Z2295,Z2295⟩,⟨Z3331,Z6810,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z4794 u12 12) u76 76) u90 90),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1638,Z5260,Z1638,Z1638⟩,⟨Z2507,Z5972,Z2507,Z2507⟩,⟨Z3545,(R Z7058 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z800,(R (R Z4896 u12 12) u76 76),Z800,Z800⟩,⟨Z1828,(R (R Z5381 u90 90) u127 127),Z1828,Z1828⟩,⟨Z2741,Z6264,Z2741,Z2741⟩,⟨Z3735,(R Z7302 u40 40),Z3735,Z3735⟩⟩,⟨⟨Z1082,Z4994,Z1082,Z1082⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5521 u93 93),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z3022 57),(R Z6533 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z3983 u12 12) u76 76),(R (R Z7692 u28 28) u40 40),(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37207 ok37207)
