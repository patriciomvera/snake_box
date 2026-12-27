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
private def s32129 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1138728) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 8043699245025388494892) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385855918090) (lf 138001058660388) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 202317522370664)) (node (node (lf 1400971) (lf 1035927979182309430) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 954863185017077814) (lf 16040583343) (lf 16040583343)) (node (lf 48933972254741) (lf 138004682899566) (lf 48933972254741) (lf 48933972254741)) (lf 2105595)) (node (node (lf 10403111059) (lf 136350985551916) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115755) (lf 1117002667207360584) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810645) (lf 7969741127546529169444) (lf 1810645) (lf 1810645)) (lf 3293467)) (node (node (lf 14966579355) (lf 15435907174) (lf 14966579355) (lf 14966579355)) (node (lf 1663171) (lf 1130491476795719692) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 8560262132181328658494) (lf 16040927463) (lf 16040927463)) (lf 3178841))) (node (node (node (lf 1597579) (lf 868359) (lf 1597579) (lf 1597579)) (node (lf 96218878664867) (lf 1116987273641803820) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082885) (lf 1130534359494672422) (lf 114912724082885) (lf 114912724082885)) (lf 111830139851395718072385586)) (node (node (lf 647185) (lf 105560230330379) (lf 647185) (lf 647185)) (node (lf 106114751783085) (lf 105561572507706) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967054487) (lf 936839991085285384) (lf 14967054487) (lf 14967054487)) (lf 14093884496544902529086)) (node (node (lf 10256632915856606773254) (lf 112162400469046) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956087) (lf 1008922873220038740) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018337) (lf 8781695104366632828964) (lf 53332690018337) (lf 53332690018337)) (lf 3260715)) (node (node (lf 1335331) (lf 116553870114856) (lf 1335331) (lf 1335331)) (node (lf 14295834821) (lf 1130500273425743892) (lf 14295834821) (lf 14295834821)) (lf 8121032745) (lf 3440993))) (node (node (node (lf 10000343173) (lf 8456044555) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 116555346772020) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 1130522265537675312) (lf 14966989007) (lf 14966989007)) (lf 8523817079)) (node (node (lf 1433759) (lf 119856096591962) (lf 1433759) (lf 1433759)) (node (lf 11363716796102272647188) (lf 1117012562409111610) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564368585) (lf 8560262102494514708488) (lf 14564368585) (lf 14564368585)) (lf 3416479)) (node (node (lf 10805797005) (lf 116561118134336) (lf 10805797005) (lf 10805797005)) (node (lf 35738356162593) (lf 1117019159881777254) (lf 35738356162593) (lf 35738356162593)) (node (lf 9445746397716005191840) (lf 936856485773213734) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359035)) (node (node (lf 15235113123) (lf 105560230330408) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 138002669158422) (lf 48933166948361) (lf 48933166948361)) (lf 109412288176133265261412394) (lf 3408241))) (node (node (node (lf 79791760605864921497911300) (lf 112159514787892) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 1035927976698921014) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 1130522266477199422) (lf 941365585509941392) (lf 941365585509941392)) (lf 1693419988130267224)) (node (node (lf 11879456905) (lf 14227767336) (lf 11879456905) (lf 11879456905)) (node (lf 135802505339063) (lf 9150593972437638709312) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696389844702937114) (lf 828759098526138390) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3244303)) (node (node (lf 2214846491) (lf 136353133035596) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695649) (lf 1130491476527284232) (lf 141300197695649) (lf 141300197695649)) (node (lf 15235326117) (lf 972891880533196848) (lf 15235326117) (lf 15235326117)) (lf 3195205)) (node (node (lf 88858040197222780681601030) (lf 8043600165833586163756) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906181) (lf 1130531060154433562) (lf 128107668906181) (lf 128107668906181)) (lf 7449960527) (lf 3187075)))) (node (node (node (node (lf 548871) (lf 12214951990) (lf 548871) (lf 548871)) (node (lf 57727112224777) (lf 8265096202707324796972) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043708269824413548682) (lf 1130525563267301412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 202317388120112)) (node (node (lf 9887797105876965343236) (lf 105557411708939) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416622121) (lf 8486511180285328752694) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785989) (lf 1130534363252768862) (lf 121510330785989) (lf 121510330785989)) (lf 2105581)) (node (node (lf 7748434236364146507923) (lf 12885426228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 954875279644983372) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451407) (lf 8560054952304818077732) (lf 69825364451407) (lf 69825364451407)) (lf 3244321)) (node (node (lf 8191210140627843104918) (lf 1032298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235375299) (lf 1130500272888872972) (lf 15235375299) (lf 15235375299)) (node (lf 15638257831) (lf 8560262138778398425162) (lf 15638257831) (lf 15638257831)) (lf 3473755))) (node (node (node (lf 873787397950750852) (lf 1032203) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 95668988559498) (lf 100062672109620) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724033677) (lf 1130507971483648042) (lf 114912724033677) (lf 114912724033677)) (lf 2023603)) (node (node (lf 385031) (lf 1117002668079775816) (lf 385031) (lf 385031)) (node (lf 97318457409680) (lf 109958276907066) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967005335) (lf 828759097586614280) (lf 14967005335) (lf 14967005335)) (lf 17249018049)) (node (node (lf 100066162565266) (lf 12214681654) (lf 100066162565266) (lf 100066162565266)) (node (lf 69823216705567) (lf 1117009264277127252) (lf 69823216705567) (lf 69823216705567)) (node (lf 193520556769312) (lf 7969786164642314584102) (lf 193520556769312) (lf 193520556769312)) (lf 3457325)) (node (node (lf 3422871587) (lf 1008906378532012072) (lf 3422871587) (lf 3422871587)) (node (lf 13758931077) (lf 1130525562193559572) (lf 13758931077) (lf 13758931077)) (lf 15638257865) (lf 3359079))) (node (node (node (lf 11074117765) (lf 94561892663303) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 1117012562409111604) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 1130534360165761072) (lf 16040714443) (lf 16040714443)) (lf 8523800631)) (node (node (lf 1187857) (lf 136347495776267) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 126450951569466) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 8560027917512914272268) (lf 16711885001) (lf 16711885001)) (lf 3178761)) (node (node (lf 10805747853) (lf 12885934144) (lf 10805747853) (lf 10805747853)) (node (lf 106115691421873) (lf 137999045009434) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 8560262118987189125158) (lf 1859683) (lf 1859683)) (lf 3522875)) (node (node (lf 29140078338083) (lf 112157300195368) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027399365) (lf 1130491477735243802) (lf 14027399365) (lf 14027399365)) (lf 893035) (lf 3359091))) (node (node (node (lf 109960827576452) (lf 7113965579) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243495) (lf 7527136373262611120182) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1130514570298343492) (lf 1728595) (lf 1728595)) (lf 136904835801273)) (node (node (lf 14027202705) (lf 868392) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 918844282260521032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 6272631660065350516762) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195157)) (node (node (lf 2080595991) (lf 126458065109076) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545760) (lf 1130500272620437512) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 129757943185604) (lf 972881985465417790) (lf 129757943185604) (lf 129757943185604)) (lf 3162443)) (node (node (lf 88859811120685952352403462) (lf 918828887084318764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013001) (lf 1130496975696117792) (lf 119311039013001) (lf 119311039013001)) (lf 69826438324327) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 13691347020) (lf 548899) (lf 548899)) (node (lf 25841543503907) (lf 8265123224305089069100) (lf 25841543503907) (lf 25841543503907)) (node (lf 981897982089117834) (lf 101166210785318) (lf 981897982089117834) (lf 981897982089117834)) (lf 1007735)) (node (node (lf 11611021453) (lf 119856096297018) (lf 11611021453) (lf 11611021453)) (node (lf 3288703017) (lf 1035927978309894198) (lf 3288703017) (lf 3288703017)) (node (lf 990910679573217476) (lf 828752500516749320) (lf 990910679573217476) (lf 990910679573217476)) (lf 1941693)) (node (node (lf 14295408787) (lf 14630469684) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 981896877409255500) (lf 12953559213) (lf 12953559213)) (node (lf 12913288357382577569822) (lf 7969786163542802956324) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3211559)) (node (node (lf 10625756967207516225552) (lf 900814488306286632) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11953832472922519257092) (lf 138002669076492) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 9076870068535266394278) (lf 3211615))) (node (node (node (lf 2483101701) (lf 9328558120) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416811) (lf 1008911876090232884) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 1130525563669954602) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1859795)) (node (node (lf 81605370723245044590002182) (lf 1117004867103031372) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 112157300195386) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621060246) (lf 8781442887394336833544) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3195139)) (node (node (lf 10404224882845061103626) (lf 13690830906) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96114251522628260181950494) (lf 1117012562409242714) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 141302345490593) (lf 909828290939273254) (lf 141302345490593) (lf 141302345490593)) (lf 3375413)) (node (node (lf 11208532131) (lf 100064014286888) (lf 11208532131) (lf 11208532131)) (node (lf 1695945) (lf 1130493676490096662) (lf 1695945) (lf 1695945)) (lf 61030211084331) (lf 3359083))) (node (node (node (lf 13221798021) (lf 981879282806915079) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 123153758814260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 13960151163) (lf 123709085573325) (lf 123709085573325)) (lf 16712130743)) (node (node (lf 2214731785) (lf 136348771008632) (lf 2214731785) (lf 2214731785)) (node (lf 65425170161687) (lf 7822320312737077985344) (lf 65425170161687) (lf 65425170161687)) (node (lf 1117015867454554312) (lf 8560081960708442816524) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3293449)) (node (node (lf 12684796045) (lf 13422641224) (lf 12684796045) (lf 12684796045)) (node (lf 141300197744825) (lf 138001460928574) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859779) (lf 8560081977201117233194) (lf 1859779) (lf 1859779)) (lf 3309887)) (node (node (lf 11611185285) (lf 119855223881768) (lf 11611185285) (lf 11611185285)) (node (lf 14564335817) (lf 1130500273828397082) (lf 14564335817) (lf 14564335817)) (lf 892973) (lf 3252619))) (node (node (node (lf 109960827576452) (lf 8456142859) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702695) (lf 9150449851752004452406) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1130522267282505802) (lf 14295916739) (lf 14295916739)) (lf 1121531562716496056)) (node (node (lf 1812127763) (lf 11543199788) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 8265123239698251857992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 8560262112390119358490) (lf 15101305051) (lf 15101305051)) (lf 3211543)) (node (node (lf 6375596055) (lf 126458467762266) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1130514566271811592) (lf 1597507) (lf 1597507)) (node (lf 129757942939812) (lf 114362766786634) (lf 129757942939812) (lf 129757942939812)) (lf 3375437)) (node (node (lf 126455515504802) (lf 8043645201829859950636) (lf 126455515504802) (lf 126455515504802)) (node (lf 1663051) (lf 1130511269347491872) (lf 1663051) (lf 1663051)) (lf 16040902862) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 14630871130) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 9150593961442522431532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495254455082893380) (lf 1130514568285077542) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 1007699)) (node (node (lf 13758734477) (lf 136348770959418) (lf 13758734477) (lf 13758734477)) (node (lf 4362477609) (lf 981890277923356730) (lf 4362477609) (lf 4362477609)) (node (lf 990910679573102740) (lf 8781388844198808289288) (lf 990910679573102740) (lf 990910679573102740)) (lf 69826975227967)) (node (node (lf 10256632915856606773254) (lf 16643981364) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 1117004865827848268) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 936856485638996004) (lf 14967070927) (lf 14967070927)) (lf 3457321)) (node (node (lf 12953329809) (lf 1035922479140667432) (lf 12953329809) (lf 12953329809)) (node (lf 14295802051) (lf 1130488178797658132) (lf 14295802051) (lf 14295802051)) (lf 7047274537) (lf 3318163))) (node (node (node (lf 4630618117) (lf 126453166161960) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 954875276826345524) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731147) (lf 1130507971886301232) (lf 7449731147) (lf 7449731147)) (lf 991349)) (node (node (lf 1695889) (lf 119856096428122) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 1035944469373550650) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 8560145008904202862600) (lf 66526426865737) (lf 66526426865737)) (lf 3260675)) (node (node (lf 14698143899) (lf 16643981370) (lf 14698143899) (lf 14698143899)) (node (lf 105565935550622) (lf 1117015860944126048) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709622460577) (lf 1044936279760633894) (lf 123709622460577) (lf 123709622460577)) (lf 3522869)) (node (node (lf 11476983971) (lf 126450682773544) (lf 11476983971) (lf 11476983971)) (node (lf 1892559) (lf 101165137092630) (lf 1892559) (lf 1892559)) (lf 61030076604459) (lf 3506539))) (node (node (node (lf 1122313) (lf 94566456066059) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 900819985864540214) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 138004682702958) (lf 123709085556881) (lf 123709085556881)) (lf 2039929)) (node (node (lf 10805715085) (lf 475176) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 9150539929242110165056) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 1044936278552674324) (lf 52232909840411) (lf 52232909840411)) (lf 3260685)) (node (node (lf 990895282853200012) (lf 119860458373196) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 106115557171377) (lf 1130480481410842632) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906709731) (lf 855785096081817648) (lf 15906709731) (lf 15906709731)) (lf 3440961)) (node (node (lf 30239724216359) (lf 136347898544168) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012041) (lf 1130511268944838682) (lf 15638012041) (lf 15638012041)) (lf 15906480301) (lf 3449251))) (node (node (node (lf 352267) (lf 864791188308672523) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 918834386655871030) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 118761215402072) (lf 1728659) (lf 1728659)) (lf 1007707)) (node (node (lf 10134659219) (lf 116559775957036) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 1008916276150272072) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 6494001601647080685604) (lf 15101305045) (lf 15101305045)) (lf 3162395)) (node (node (lf 12819112095) (lf 126458870415456) (lf 12819112095) (lf 12819112095)) (node (lf 1614019) (lf 1130531058946473992) (lf 1614019) (lf 1614019)) (node (lf 65428391780391) (lf 130855843856494) (lf 65428391780391) (lf 65428391780391)) (lf 3375445)) (node (node (lf 26940786663461) (lf 8265042159511796252716) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979639883) (lf 1130534359092019232) (lf 58829979639883) (lf 58829979639883)) (lf 131407076245678) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 11543085067) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 918828889097732140) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 1130507971080994852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1657385143260479536)) (node (node (lf 1663115) (lf 100064887128118) (lf 1663115) (lf 1663115)) (node (lf 8781505959783715651750) (lf 8486484158687564480566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486623812) (lf 1130531064315183192) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2056429)) (node (node (lf 12013723795) (lf 11543756844) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 8043735291414593568844) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810637) (lf 8560036937906308562980) (lf 1810637) (lf 1810637)) (lf 3326235)) (node (node (lf 12819095703) (lf 136354877866086) (lf 12819095703) (lf 12819095703)) (node (lf 1728707) (lf 1130493675819008012) (lf 1728707) (lf 1728707)) (node (lf 131407277777063) (lf 972891881875374148) (lf 131407277777063) (lf 131407277777063)) (lf 3277145))) (node (node (node (lf 1335443) (lf 868363) (lf 1335443) (lf 1335443)) (node (lf 783720904639398026) (lf 94566456573996) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 1130500274902138922) (lf 114912724082829) (lf 114912724082829)) (lf 2056439)) (node (node (lf 253963) (lf 105561572507659) (lf 253963) (lf 253963)) (node (lf 106114751766673) (lf 918844280247222330) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023641) (lf 7969741112153366380552) (lf 2023641) (lf 2023641)) (lf 14093884496544902398014)) (node (node (lf 100615985488019) (lf 116560447045686) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576148527) (lf 1035944469642133588) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556818520) (lf 828755801064947750) (lf 193520556818520) (lf 193520556818520)) (lf 3309867)) (node (node (lf 2617548835) (lf 123151745187880) (lf 2617548835) (lf 2617548835)) (node (lf 13490495621) (lf 1130507970007253012) (lf 13490495621) (lf 13490495621)) (lf 7047028777) (lf 3490145))) (node (node (node (lf 11074084997) (lf 9329164328) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 116556688949300) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 1130525564072607792) (lf 16040730831) (lf 16040730831)) (lf 8121147495)) (node (node (lf 1695903) (lf 123154631311456) (lf 1695903) (lf 1695903)) (node (lf 11363716796102272647188) (lf 119855223881786) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711885013) (lf 8781623031379431981064) (lf 16711885013) (lf 16711885013)) (lf 3449251)) (node (node (lf 12684894363) (lf 119859653066816) (lf 12684894363) (lf 12684894363)) (node (lf 175926223028272) (lf 136347898544234) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005126304) (lf 972891879862108198) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391803)) (node (node (lf 8338730055520019054755) (lf 105561572507688) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 1130525562327777302) (lf 57729259970569) (lf 57729259970569)) (lf 109412288167125515646877738) (lf 3441009))) (node (node (node (lf 9740205152082650513412) (lf 119856096297012) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154468903) (lf 100062672142390) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 1130525565012131902) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 141303956300009)) (node (node (lf 14026940553) (lf 14630469672) (lf 14026940553) (lf 14026940553)) (node (lf 101717107859607) (lf 105561572851776) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388194831515674) (lf 114361558548502) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260687)) (node (node (lf 2214846487) (lf 13691240524) (lf 2214846487) (lf 2214846487)) (node (lf 141300197630113) (lf 1130493675550572552) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906709701) (lf 8560262124484747264048) (lf 15906709701) (lf 15906709701)) (lf 3227973)) (node (node (lf 88859811084653856798556166) (lf 819749697295401004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502109321) (lf 1130534358689366042) (lf 119310502109321) (lf 119310502109321)) (lf 7449960495) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 475147) (lf 286731) (lf 286731)) (node (lf 57727649128457) (lf 954857686116761644) (lf 57727649128457) (lf 57727649128457)) (node (lf 927853687049044106) (lf 1130534359360454692) (lf 927853687049044106) (lf 927853687049044106)) (lf 958563)) (node (node (lf 81000834017446539126980612) (lf 105562444922938) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719401) (lf 1008906379203444790) (lf 3288719401) (lf 3288719401)) (node (lf 117112149942421) (lf 1130534363923857512) (lf 117112149942421) (lf 117112149942421)) (lf 2105565)) (node (node (lf 1220629) (lf 13422362676) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 8486484170782192386124) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451359) (lf 828759099465662500) (lf 69825364451359) (lf 69825364451359)) (lf 3277089)) (node (node (lf 1318945) (lf 16644030584) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 138001058463756) (lf 1613893) (lf 1613893)) (node (lf 16040911075) (lf 1044953874765250648) (lf 16040911075) (lf 16040911075)) (lf 3490139))) (node (node (node (lf 1089541) (lf 94560953106443) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 100064014286900) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 1130514568553513002) (lf 130306155323533) (lf 130306155323533)) (lf 2056419)) (node (node (lf 385055) (lf 1008918476045942860) (lf 385055) (lf 385055)) (node (lf 105564995960976) (lf 981896874993221690) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728663) (lf 7010555456314998652936) (lf 1728663) (lf 1728663)) (lf 17248821441)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 8486511200076538052698) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025212113) (lf 8560081975002093977638) (lf 123710025212113) (lf 123710025212113)) (lf 3178801)) (node (node (lf 6644097059) (lf 1035927976698888232) (lf 6644097059) (lf 6644097059)) (node (lf 14295801989) (lf 1130534358286712852) (lf 14295801989) (lf 14295801989)) (lf 16712016073) (lf 3408231))) (node (node (node (lf 13221601413) (lf 94567328596012) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 1035951066443415604) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827023) (lf 138001461477438) (lf 1827023) (lf 1827023)) (lf 7986798647)) (node (node (lf 1140957193) (lf 136348770959466) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680279) (lf 126452293746746) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622493385) (lf 828753600296828940) (lf 123709622493385) (lf 123709622493385)) (lf 3211529)) (node (node (lf 14832378005) (lf 116561655005256) (lf 14832378005) (lf 14832378005)) (node (lf 106115691421857) (lf 137999447662624) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181492323) (lf 8781695105466144456742) (lf 7181492323) (lf 7181492323)) (lf 3211583)) (node (node (lf 29140078370853) (lf 116555346772008) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270277) (lf 1130493676758532122) (lf 14564270277) (lf 14564270277)) (lf 7315742797) (lf 3391859))) (node (node (node (lf 109960827576452) (lf 9329000500) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468967) (lf 8043645207327418089526) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 138002669535300) (lf 6107603027) (lf 6107603027)) (lf 1153058410315186392)) (node (node (lf 1204243) (lf 16643981352) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 918844283602698312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 6493992588950267789338) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227925)) (node (node (lf 4228112411) (lf 14227947604) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 138001058430984) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 129757943185572) (lf 1044939579503476798) (lf 129757943185572) (lf 129757943185572)) (lf 3195211)) (node (node (lf 100617059360931) (lf 981879282807029804) (lf 100617059360931) (lf 100617059360931)) (node (lf 128107132035209) (lf 1130500274231050272) (lf 128107132035209) (lf 128107132035209)) (lf 61030076833871) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827026571307) (lf 981879283881033772) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 101166210834470) (lf 1679437) (lf 1679437)) (lf 974947)) (node (node (lf 13758505101) (lf 7114014727) (lf 13758505101) (lf 13758505101)) (node (lf 35737416605713) (lf 100064014712886) (lf 35737416605713) (lf 35737416605713)) (node (lf 990910679573217428) (lf 7010501413119470108680) (lf 990910679573217428) (lf 990910679573217428)) (lf 1810621)) (node (node (lf 14295408773) (lf 15033172020) (lf 14295408773) (lf 14295408773)) (node (lf 1581245) (lf 1008918473831350348) (lf 1581245) (lf 1581245)) (node (lf 15101321435) (lf 8560081973902582349860) (lf 15101321435) (lf 15101321435)) (lf 3227943)) (node (node (lf 10625756967207516225552) (lf 918828887084204072) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11953868501719538221060) (lf 1130525561656688652) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1908841) (lf 3244383))) (node (node (node (lf 4630585349) (lf 100064886702120) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 105560230330420) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1130531061228175402) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1859763)) (node (node (lf 1187979) (lf 112158642372619) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 112158642372666) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 855785093397463048) (lf 1777753) (lf 1777753)) (lf 3219847)) (node (node (lf 10404368998033136959498) (lf 14630469690) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691372719) (lf 119855224012890) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709890961617) (lf 114361558679590) (lf 123709890961617) (lf 123709890961617)) (lf 3391797)) (node (node (lf 11476967587) (lf 105557411708968) (lf 11476967587) (lf 11476967587)) (node (lf 15503843529) (lf 1130494776001740822) (lf 15503843529) (lf 15503843529)) (lf 59930564976683) (lf 3391851))) (node (node (node (lf 73735) (lf 94567328989228) (lf 73735) (lf 73735)) (node (lf 8707709976289488486540) (lf 136347495776308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573321) (lf 16846028984) (lf 123709085573321) (lf 123709085573321)) (lf 2023655)) (node (node (lf 3288473609) (lf 11543085096) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 8265042170506912530496) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 114361558466572) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 846764701211852940) (lf 136352864600136) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 106115691323553) (lf 138002266234954) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859747) (lf 909828291207708714) (lf 1859747) (lf 1859747)) (lf 3350935)) (node (node (lf 94569074278532) (lf 126450951569448) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638077641) (lf 101165405528090) (lf 15638077641) (lf 15638077641)) (lf 7315497005) (lf 3375481))) (node (node (node (lf 1138699) (lf 9329164340) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 864791192469504054) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1130525565817438282) (lf 14295916691) (lf 14295916691)) (lf 2056315)) (node (node (lf 5570224147) (lf 105564659515436) (lf 5570224147) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 981894677043822664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 828753601639006240) (lf 14832853205) (lf 14832853205)) (lf 3227927)) (node (node (lf 6375858207) (lf 14630600794) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 138002669043720) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 118761215950936) (lf 1892455) (lf 1892455)) (lf 3391821)) (node (node (lf 126456052375714) (lf 864785693569187884) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829174317131) (lf 1130514567882424352) (lf 58829174317131) (lf 58829174317131)) (lf 16040902830) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 15033171979) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1008900882987483180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495254455082893324) (lf 138002669289510) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 1007667)) (node (node (lf 7527046280383705464964) (lf 8456192011) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288670225) (lf 1008911876090232890) (lf 3288670225) (lf 3288670225)) (node (lf 1777875) (lf 6494001586253917896712) (lf 1777875) (lf 1777875)) (lf 69826975096895)) (node (node (lf 1252017190627065862) (lf 1032244) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 35738356244527) (lf 112158642618444) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070879) (lf 972891879727890468) (lf 14967070879) (lf 14967070879)) (lf 3162411)) (node (node (lf 15100813457) (lf 94565113888808) (lf 15100813457) (lf 15100813457)) (node (lf 117111747322053) (lf 1130491477332590612) (lf 117111747322053) (lf 117111747322053)) (lf 66527500754985) (lf 3342687))) (node (node (node (lf 4630683653) (lf 9329000488) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786292748) (lf 981896874993221684) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449862223) (lf 1130511270421233712) (lf 7449862223) (lf 7449862223)) (lf 958549)) (node (node (lf 1302667) (lf 1117012562409111563) (lf 1302667) (lf 1302667)) (node (lf 100067571941522) (lf 116555346772026) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769417) (lf 936856483759947784) (lf 66526963769417) (lf 66526963769417)) (lf 3285391)) (node (node (lf 14698111123) (lf 1032250) (lf 14698111123) (lf 14698111123)) (node (lf 105565935485086) (lf 123153758896224) (lf 105565935485086) (lf 105565935485086)) (node (lf 141302345375905) (lf 1071957877524906022) (lf 141302345375905) (lf 141302345375905)) (lf 3359031)) (node (node (lf 12013854883) (lf 7114014760) (lf 12013854883) (lf 12013854883)) (node (lf 126457663258818) (lf 138001058545686) (lf 126457663258818) (lf 126457663258818)) (lf 58830516477995) (lf 3539307))) (node (node (node (lf 40134926016521) (lf 100064886702132) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719403) (lf 918834384642457654) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 1130511271360757822) (lf 123709085524113) (lf 123709085524113)) (lf 13872496543863466164312)) (node (node (lf 11879456909) (lf 12885426216) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 954868682575216704) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 8560262109091584475156) (lf 50033349713947) (lf 50033349713947)) (lf 3293453)) (node (node (lf 990895282450497676) (lf 123158993305676) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115557105825) (lf 1130484879457419272) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638225093) (lf 114361558761520) (lf 15638225093) (lf 15638225093)) (lf 3473729)) (node (node (lf 56628003282983) (lf 864785690750517292) (lf 56628003282983) (lf 56628003282983)) (node (lf 119311039013061) (lf 1130514567479771162) (lf 119311039013061) (lf 119311039013061)) (lf 1957999) (lf 3473785))) (node (node (node (lf 614411) (lf 918834388870463542) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 918834387998048310) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 138003609157726) (lf 14698569923) (lf 14698569923)) (lf 1007675)) (node (node (lf 10403094675) (lf 119858310889516) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 1035937872572366920) (lf 16644513974) (lf 16644513974)) (node (lf 15101305037) (lf 828753601907441700) (lf 15101305037) (lf 15101305037)) (lf 3195163)) (node (node (lf 14966595743) (lf 15033253984) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 1130534357481406472) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1044953873154637912) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391829)) (node (node (lf 22542605918217) (lf 9150485875051465343020) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979607107) (lf 1130494776941264932) (lf 58829979607107) (lf 58829979607107)) (lf 131407076245678) (lf 3506559))))) (node (node (node (node (node (lf 155655) (lf 11543863340) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 9150503889449974857772) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 1130514568150859812) (lf 120410282221763) (lf 120410282221763)) (lf 202317522370608)) (node (node (lf 1155085) (lf 1116992772475125814) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 981884781439172662) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623764) (lf 1130534362850115672) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2056413)) (node (node (lf 12013756563) (lf 12214255668) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 8265096220299510841420) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 8781397866791225835556) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 14966579351) (lf 15436071014) (lf 14966579351) (lf 14966579351)) (node (lf 1859779) (lf 1130494775330652172) (lf 1859779) (lf 1859779)) (node (lf 16577798375) (lf 1044949475913433156) (lf 16577798375) (lf 16577798375)) (lf 3359067))) (node (node (node (lf 1597587) (lf 1138794) (lf 1597587) (lf 1597587)) (node (lf 95669055742090) (lf 1116987274044571692) (lf 95669055742090) (lf 95669055742090)) (node (lf 112713566560397) (lf 101166479269930) (lf 112713566560397) (lf 112713566560397)) (lf 2023651)) (node (node (lf 385035) (lf 954873077803057159) (lf 385035) (lf 385035)) (node (lf 864788446912544912) (lf 954873077803057210) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777815) (lf 8560036922513145774088) (lf 1777815) (lf 1777815)) (lf 14093884496544365527102)) (node (node (lf 12282159251) (lf 119858981978166) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705591) (lf 1035944470984310868) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315872) (lf 828759099599880230) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326251)) (node (node (lf 2885984291) (lf 8456142888) (lf 2885984291) (lf 2885984291)) (node (lf 14295867589) (lf 1130514567077117972) (lf 14295867589) (lf 14295867589)) (lf 66527500509225) (lf 3514795))) (node (node (node (lf 13221568645) (lf 94561490010123) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 1035947767908483124) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695947) (lf 1044931878425788464) (lf 1695947) (lf 1695947)) (lf 8121147447)) (node (node (lf 1695919) (lf 123154631475296) (lf 1695919) (lf 1695919)) (node (lf 1387172460461588500) (lf 1035951066443415610) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272265) (lf 8781695088973470040072) (lf 15101272265) (lf 15101272265)) (lf 3482023)) (node (node (lf 10403094669) (lf 12885770304) (lf 10403094669) (lf 10403094669)) (node (lf 175926223028256) (lf 137997837049864) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397715736690848) (lf 1044949473900167206) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3440955)) (node (node (lf 1351717) (lf 109958276907048) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 1130531059885998102) (lf 57730333745161) (lf 57730333745161)) (lf 109412288176132714901618730) (lf 3457393))) (node (node (node (lf 9740205152083120300038) (lf 123154631229492) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228243499) (lf 1116992771199549494) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 1130531062570352702) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 141303956185273)) (node (node (lf 11879587985) (lf 15033172008) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 1116998269160849472) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 1044936278686892054) (lf 122610245001371) (lf 122610245001371)) (lf 3293455)) (node (node (lf 4228128799) (lf 119860995244116) (lf 4228128799) (lf 4228128799)) (node (lf 7121298999747529801888) (lf 1130494775062216712) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906709669) (lf 8781695110963702595632) (lf 15906709669) (lf 15906709669)) (lf 3342661)) (node (node (lf 88859811120682653817520134) (lf 819749698637578284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 1130493677161185312) (lf 128106595131529) (lf 128106595131529)) (lf 8523735143) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 1138746) (lf 286739) (lf 286739)) (node (lf 10920940892388331929636) (lf 9150539918246993887276) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 981897982156300426) (lf 1130496976098770982) (lf 981897982156300426) (lf 981897982156300426)) (lf 958547)) (node (node (lf 9731940485) (lf 112155286781963) (lf 9731940485) (lf 9731940485)) (node (lf 35737416605737) (lf 1008906380545622070) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237829) (lf 6125057697579801018376) (lf 121510599237829) (lf 121510599237829)) (lf 2105533)) (node (node (lf 1243022085866012676) (lf 13690830900) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11585104751532957843482) (lf 981896876067078220) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913153249393756454942) (lf 7010555471708161441828) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178789)) (node (node (lf 1297071879269629968) (lf 94561892663336) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 46734412161093) (lf 1130507969470382092) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 1071975472529522776) (lf 16577847527) (lf 16577847527)) (lf 3539291))) (node (node (node (lf 872488965) (lf 94567328481320) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 7114014772) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 138002669322282) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056403)) (node (node (lf 647199) (lf 112157300195339) (lf 647199) (lf 647199)) (node (lf 105564995944592) (lf 1008918473160097850) (lf 105564995944592) (lf 105564995944592)) (node (lf 2023647) (lf 7969786148149640167432) (lf 2023647) (lf 2023647)) (lf 141303889002688)) (node (node (lf 50031738740763) (lf 12214845494) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251527134608856825886) (lf 1008926170412744794) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 141302345490641) (lf 855785095410728998) (lf 141302345490641) (lf 141302345490641)) (lf 3211569)) (node (node (lf 3422904355) (lf 100062672109608) (lf 3422904355) (lf 3422904355)) (node (lf 7822338331541218279556) (lf 1130488178931875862) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136355080093896) (lf 3424615))) (node (node (node (lf 11074183301) (lf 864785690750451719) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 123152416636980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1958095) (lf 138002266783818) (lf 1958095) (lf 1958095)) (lf 16712130791)) (node (node (lf 2214731789) (lf 8456585227) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 8456585274) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762026697) (lf 7453250294686092181516) (lf 136903762026697) (lf 136903762026697)) (lf 3227913)) (node (node (lf 12684894349) (lf 123158724870216) (lf 12684894349) (lf 12684894349)) (node (lf 106115691389105) (lf 137999850315814) (lf 106115691389105) (lf 106115691389105)) (node (lf 13060772241828601151522) (lf 7453277332776530870314) (lf 13060772241828601151522) (lf 13060772241828601151522)) (lf 3244351)) (node (node (lf 10773096719422698307588) (lf 119853881704488) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638012101) (lf 1130494776270176282) (lf 15638012101) (lf 15638012101)) (lf 7315742765) (lf 3506547))) (node (node (node (lf 13422895236) (lf 136347495333899) (lf 13422895236) (lf 13422895236)) (node (lf 7449600047) (lf 8265006136212335362102) (lf 7449600047) (lf 7449600047)) (node (lf 1745107) (lf 1130534361507938372) (lf 1745107) (lf 1745107)) (lf 1153058410315186360)) (node (node (lf 1543675923) (lf 1032232) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 954873079279550536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 828753601236353050) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326229)) (node (node (lf 6375596059) (lf 136353669906516) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933327044768) (lf 1130507969201946632) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 127558517031076) (lf 1071961177267748926) (lf 127558517031076) (lf 127558517031076)) (lf 3260747)) (node (node (lf 127005875298467) (lf 94565114003500) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107668906121) (lf 138001058627616) (lf 128107668906121) (lf 128107668906121)) (lf 69826438324303) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 14228217940) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 9150566939844758159404) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 138001058676774) (lf 42336231399437) (lf 42336231399437)) (lf 974931)) (node (node (lf 11610988677) (lf 7114014731) (lf 11610988677) (lf 11610988677)) (node (lf 4362477613) (lf 1116992771602710582) (lf 4362477613) (lf 4362477613)) (node (lf 972894631594852500) (lf 7969732104954111623176) (lf 972894631594852500) (lf 972894631594852500)) (lf 1153058959399813308)) (node (node (lf 116558232961156) (lf 15435874356) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548461) (lf 1008918475173527628) (lf 1548461) (lf 1548461)) (node (lf 15101321423) (lf 8781442902787499622436) (lf 15101321423) (lf 15101321423)) (lf 3260711)) (node (node (lf 12953329823) (lf 981879282806915112) (lf 12953329823) (lf 12953329823)) (node (lf 13490495683) (lf 1130534357749841932) (lf 13490495683) (lf 13490495683)) (lf 8121032807) (lf 3277151))) (node (node (node (lf 1409392645) (lf 9328607272) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 1008916274136809524) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 1130534359763107882) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 1302673) (lf 1117009265149542484) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 981901273039798330) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 114361558433800) (lf 53332287332425) (lf 53332287332425)) (lf 3227907)) (node (node (lf 10404369013426501148682) (lf 15033172026) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115691372703) (lf 1035951066711900256) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709890896033) (lf 972878685722574886) (lf 123709890896033) (lf 123709890896033)) (lf 3424565)) (node (node (lf 12013838499) (lf 112155286781992) (lf 12013838499) (lf 12013838499)) (node (lf 1892553) (lf 1130496975025029142) (lf 1892553) (lf 1892553)) (lf 61030076801099) (lf 3441003))) (node (node (node (lf 188423) (lf 1116987273641295883) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 8456585268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 138003608961118) (lf 123709085556937) (lf 123709085556937)) (lf 16577781943)) (node (node (lf 3288604689) (lf 426024) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 9150485886046581620800) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905995) (lf 8560262104693537964044) (lf 52232909905995) (lf 52232909905995)) (lf 3195149)) (node (node (lf 990879889287708812) (lf 13422805064) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 141300197744817) (lf 138003608412254) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 1044936280029069354) (lf 15504007363) (lf 15504007363)) (lf 3375425)) (node (node (lf 1368103) (lf 136347495776296) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 138001058578458) (lf 14027399305) (lf 14027399305)) (lf 1941709) (lf 3408249))) (node (node (node (lf 106507) (lf 100059450884103) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 8043699250522946633782) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 1130531063375659082) (lf 1794259) (lf 1794259)) (lf 1040507)) (node (node (lf 3422773267) (lf 109962706092076) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184567) (lf 981894678385999944) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853197) (lf 114361558630432) (lf 14832853197) (lf 14832853197)) (lf 3277079)) (node (node (lf 10805829787) (lf 136354072559706) (lf 10805829787) (lf 10805829787)) (node (lf 5570650179) (lf 1130522262853320712) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616103) (lf 122059750834270) (lf 61029942616103) (lf 61029942616103)) (lf 3457357)) (node (node (lf 126456052433063) (lf 864785694911365164) (lf 126456052433063) (lf 126456052433063)) (node (lf 50032947060803) (lf 138002669240352) (lf 50032947060803) (lf 50032947060803)) (lf 131407076245678) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 15033524320) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 1035922479409578028) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249124496039062568972) (lf 1130525563401519142) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 811091)) (node (node (lf 253969) (lf 9329164346) (lf 253969) (lf 253969)) (node (lf 4362477585) (lf 105560230330426) (lf 4362477585) (lf 4362477585)) (node (lf 1827033) (lf 828753600028393480) (lf 1827033) (lf 1827033)) (lf 69826438225983)) (node (node (lf 1252030384766599174) (lf 12214288438) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 69823350956091) (lf 981901274113589332) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708908190) (lf 8560262117887677497380) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195179)) (node (node (lf 15101075617) (lf 1116987273641295912) (lf 15101075617) (lf 15101075617)) (node (lf 13758963909) (lf 1130494775867523092) (lf 13758963909) (lf 13758963909)) (lf 57731273269289) (lf 3375457))) (node (node (node (lf 4630814725) (lf 136347495235595) (lf 4630814725) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 981901273039798324) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448523) (lf 1130514568956166192) (lf 14027448523) (lf 14027448523)) (lf 958517)) (node (node (lf 1433739) (lf 1117012563684425818) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 1035947767908483130) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549291054346960968) (lf 972891877848842248) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3293443)) (node (node (lf 981871590588432522) (lf 109964048269376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015575691422) (lf 1117015861346893920) (lf 105015575691422) (lf 105015575691422)) (node (lf 9445746397716005191888) (lf 7969849215037097885734) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3408183)) (node (node (lf 15235080355) (lf 8456192040) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 1130507970141470742) (lf 1646665) (lf 1646665)) (lf 109412288176133265261609034) (lf 3285391))) (node (node (node (lf 9740061023700435124228) (lf 9328607284) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719399) (lf 954863182198292534) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322191048) (lf 1130514569895690302) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1693419988264583272)) (node (node (lf 14026940557) (lf 13422362664) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 981890278997311552) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696389844703002698) (lf 6272631657866327261206) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162383)) (node (node (lf 990895282853150860) (lf 126457528238156) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 106115288670369) (lf 1130485978969063432) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638225061) (lf 1044936280431722544) (lf 15638225061) (lf 15638225061)) (lf 3522881)) (node (node (lf 56628540153895) (lf 1008900880973856812) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035269) (lf 138002669191194) (lf 128107132035269) (lf 128107132035269)) (lf 7449960551) (lf 3506553))) (node (node (node (lf 1155211) (lf 981884783653765174) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 8486457137089800208438) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 127557308473448) (lf 14698569875) (lf 14698569875)) (lf 2056411)) (node (node (lf 12013707411) (lf 123156845821996) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 1035937873914544200) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843421) (lf 7010510435711887654948) (lf 1843421) (lf 1843421)) (lf 3244315)) (node (node (lf 10671579287) (lf 136354475212896) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1130485979237498892) (lf 14161584323) (lf 14161584323)) (node (lf 15638257891) (lf 1071975470918910040) (lf 15638257891) (lf 15638257891)) (lf 3424597)) (node (node (lf 57727112241189) (lf 900814491930394668) (lf 57727112241189) (lf 57727112241189)) (node (lf 99739700883462732043010058) (lf 1130496975964553252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7449976881) (lf 3539327))))) (node (node (node (node (node (lf 286727) (lf 1138740) (lf 286727) (lf 286727)) (node (lf 57727649128485) (lf 918828890439909420) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416439491) (lf 138002669273124) (lf 120410416439491) (lf 120410416439491)) (lf 202317522337840)) (node (node (lf 9887652990688889487364) (lf 105557411708935) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 981884782781349942) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308434414017740820) (lf 1130531064717836382) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2056381)) (node (node (lf 14161240211) (lf 475188) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 954875278302806092) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 7010528450110397169700) (lf 69825498701915) (lf 69825498701915)) (lf 3211553)) (node (node (lf 14966841503) (lf 16643981418) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 1130496974353940492) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 8560262135479863541828) (lf 135805324288167) (lf 135805324288167)) (lf 3391835))) (node (node (node (lf 1597603) (lf 16644137080) (lf 1597603) (lf 1597603)) (node (lf 94569476931722) (lf 1008906378532012084) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323589) (lf 138001058709546) (lf 130306155323589) (lf 130306155323589)) (lf 2023635)) (node (node (lf 253959) (lf 1035937874786959432) (lf 253959) (lf 253959)) (node (lf 105564995961004) (lf 1008916274136809530) (lf 105564995961004) (lf 105564995961004)) (node (lf 1827027) (lf 8781397851398063046664) (lf 1827027) (lf 1827027)) (lf 17249018081)) (node (node (lf 12282224791) (lf 123157516910646) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705583) (lf 116556689129556) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556818464) (lf 7010555472807673069606) (lf 193520556818464) (lf 193520556818464)) (lf 3375405)) (node (node (lf 2886000675) (lf 100059450884136) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 138002669142036) (lf 117111747289221) (lf 117111747289221)) (lf 16712016103) (lf 3228003))) (node (node (node (lf 10000375941) (lf 94567328546860) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 119853881704500) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 1130531061630828592) (lf 14966972619) (lf 14966972619)) (lf 8523800679)) (node (node (lf 927837191354318986) (lf 1117019160754192486) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1499191) (lf 123152416636986) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 6051225687487578062860) (lf 16711950553) (lf 16711950553)) (lf 3383707)) (node (node (lf 12684845205) (lf 136352327729216) (lf 12684845205) (lf 12684845205)) (node (lf 175926222913568) (lf 137998776573974) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746396616225063072) (lf 1071971071664439334) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3473723)) (node (node (lf 29139809902627) (lf 981896874993221672) (lf 29139809902627) (lf 29139809902627)) (node (lf 12101532535098123517960) (lf 1130534358420930582) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1941613) (lf 3482023))) (node (node (node (lf 9664798852) (lf 126453166161972) (lf 9664798852) (lf 9664798852)) (node (lf 7449468971) (lf 100064014319670) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229187940496) (lf 1130534361105285182) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 141303956054201)) (node (node (lf 14027071633) (lf 15435874344) (lf 14027071633) (lf 14027071633)) (node (lf 105015642742935) (lf 8265060189303468556360) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 8560262110191096102934) (lf 120410684874907) (lf 120410684874907)) (lf 3178773)) (node (node (lf 6375612447) (lf 123159530176596) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545776) (lf 1130496974085505032) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15637979301) (lf 114361961480254) (lf 15637979301) (lf 15637979301)) (lf 3457353)) (node (node (lf 88859811120685952419553286) (lf 864785690750566444) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128107668971721) (lf 1130494776672829472) (lf 128107668971721) (lf 128107668971721)) (lf 8523735119) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 13422911560) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 954857687458938924) (lf 1400875) (lf 1400875)) (node (lf 981896882577490058) (lf 1130500274633703462) (lf 981896882577490058) (lf 981896882577490058)) (lf 958515)) (node (node (lf 112709673787525) (lf 112159514787898) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055115281) (lf 1035927976967716918) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311307415701) (lf 6493992579054663139336) (lf 119311307415701) (lf 119311307415701)) (lf 1941725)) (node (node (lf 1243039678052057092) (lf 14227767348) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11585104749883086422042) (lf 9150566957436944203852) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424664121374) (lf 7231916400593078714404) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162407)) (node (node (lf 1297089471455674384) (lf 864785690750451752) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 97926090784102505085681668) (lf 1130514566540247052) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 8781695132953935151192) (lf 16040911015) (lf 16040911015)) (lf 3162463))) (node (node (node (lf 1409359877) (lf 3489988619) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 918839882200645684) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 1130522265135022122) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056371)) (node (node (lf 647215) (lf 112159515033676) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 1035940071326974010) (lf 1466419) (lf 1466419)) (node (lf 1826967) (lf 8560081958509419560968) (lf 1826967) (lf 1826967)) (lf 3187075)) (node (node (lf 50031738707987) (lf 13422362682) (lf 50031738707987) (lf 50031738707987)) (node (lf 96114251527134608588390430) (lf 1035947768177016922) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025113761) (lf 882806693175001126) (lf 123710025113761) (lf 123710025113761)) (lf 3260721)) (node (node (lf 6644129827) (lf 1116992771199516712) (lf 6644129827) (lf 6644129827)) (node (lf 1646787) (lf 1130491477466808342) (lf 1646787) (lf 1646787)) (lf 61030211084363) (lf 3457383))) (node (node (node (lf 13221666949) (lf 864785690750451723) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 1117015860944044084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 13960151157) (lf 16040845519) (lf 16040845519)) (lf 2040055)) (node (node (lf 3288473613) (lf 136347898544139) (lf 3288473613) (lf 3288473613)) (node (lf 65425170161703) (lf 136347898544186) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930377) (lf 8560054939110678544396) (lf 136904298930377) (lf 136904298930377)) (lf 3260681)) (node (node (lf 14832377997) (lf 126457259802696) (lf 14832377997) (lf 14832377997)) (node (lf 106115691389089) (lf 138000521404464) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892579) (lf 936845490925207594) (lf 1892579) (lf 1892579)) (lf 3277119)) (node (node (lf 11611185315) (lf 1117012562409111592) (lf 11611185315) (lf 11611185315)) (node (lf 13490495625) (lf 1130496975293464602) (lf 13490495625) (lf 13490495625)) (lf 893005) (lf 3539315))) (node (node (node (lf 13422952585) (lf 136348770959412) (lf 13422952585) (lf 13422952585)) (node (lf 11879702699) (lf 864791191127326774) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 138002669584458) (lf 14698586323) (lf 14698586323)) (lf 1153058410315055288)) (node (node (lf 1812111379) (lf 11543150636) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 954873080621727816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 1044936278955327514) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162391)) (node (node (lf 4228112407) (lf 14228111444) (lf 4228112407) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 1130511267736879112) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 129757540286628) (lf 114362364133444) (lf 129757540286628) (lf 129757540286628)) (lf 3342667)) (node (node (lf 100067236438178) (lf 94566456180780) (lf 100067236438178) (lf 100067236438178)) (node (lf 8560262142083443753096) (lf 1130507970812559392) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 69826438291535) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 14630469643) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 1008900881645305900) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551710733) (lf 1130507971215212582) (lf 59928551710733) (lf 59928551710733)) (lf 974899)) (node (node (lf 13758472325) (lf 9329000506) (lf 13758472325) (lf 13758472325)) (node (lf 35737416572945) (lf 918839882200645690) (lf 35737416572945) (lf 35737416572945)) (node (lf 990909030104334484) (lf 8560027915313891016712) (lf 990909030104334484) (lf 990909030104334484)) (lf 69826975227999)) (node (node (lf 1237015) (lf 868404) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1035940071595622476) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 114361558663204) (lf 15101321375) (lf 15101321375)) (lf 3309863)) (node (node (lf 15100813471) (lf 1008900880973791272) (lf 15100813471) (lf 15100813471)) (node (lf 13758931139) (lf 1130485979774369812) (lf 13758931139) (lf 13758931139)) (lf 7047274569) (lf 3293535))) (node (node (node (lf 2483134469) (lf 105557411561483) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 109959619084340) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 138001058758704) (lf 6375989323) (lf 6375989323)) (lf 1126035161941164210)) (node (node (lf 1433745) (lf 1008926172627337306) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 1008922871206674490) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 1044936277747367944) (lf 66526963769429) (lf 66526963769429)) (lf 3252619)) (node (node (lf 85232590957989897410068490) (lf 868410) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935550638) (lf 1035951068054077536) (lf 105565935550638) (lf 105565935550638)) (node (lf 141302345441489) (lf 999900283486847014) (lf 141302345441489) (lf 141302345441489)) (lf 3473717)) (node (node (lf 15235063971) (lf 119852807700520) (lf 15235063971) (lf 15235063971)) (node (lf 1892547) (lf 1130500273559961622) (lf 1892547) (lf 1892547)) (lf 61030076801067) (lf 3457387))) (node (node (node (lf 319495) (lf 1116987274916986924) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 864791188308705334) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724066449) (lf 138004280049768) (lf 114912724066449) (lf 114912724066449)) (lf 2023607)) (node (node (lf 9731940489) (lf 12214255656) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091763) (lf 8265096213702441074752) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909905947) (lf 828753600833699860) (lf 52232909905947) (lf 52232909905947)) (lf 3244301)) (node (node (lf 990895282853200020) (lf 116561923440716) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 141300197744801) (lf 138004682154094) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007331) (lf 8560262121186212380714) (lf 15504007331) (lf 15504007331)) (lf 3408193)) (node (node (lf 30239321546787) (lf 8456585256) (lf 30239321546787) (lf 30239321546787)) (node (lf 15638143177) (lf 1130507970409906202) (lf 15638143177) (lf 15638143177)) (lf 1941677) (lf 3424633))) (node (node (node (lf 221195) (lf 100064886734902) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 8486421108292781178934) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 1130534361910591562) (lf 1728707) (lf 1728707)) (lf 1007723)) (node (node (lf 5570256915) (lf 112161729380396) (lf 5570256915) (lf 5570256915)) (node (lf 12886417590) (lf 1008916274808094792) (lf 12886417590) (lf 12886417590)) (node (lf 1810651) (lf 6272640672762163413028) (lf 1810651) (lf 1810651)) (lf 3293463)) (node (node (lf 10805829783) (lf 14630764634) (lf 10805829783) (lf 10805829783)) (node (lf 6644392003) (lf 1130525561388253192) (lf 6644392003) (lf 6644392003)) (node (lf 61029808365607) (lf 127557308973160) (lf 61029808365607) (lf 61029808365607)) (lf 3490125)) (node (node (lf 1035927981531652258) (lf 7822320301741961707564) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829979623499) (lf 1130525562998865952) (lf 58829979623499) (lf 58829979623499)) (lf 16040706222) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 15435874315) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 9150620983040286703660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495254455082844172) (lf 1130531060959739942) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 811059)) (node (node (lf 385041) (lf 918839882200645643) (lf 385041) (lf 385041)) (node (lf 91880723694654925561987088) (lf 1116998268757737530) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16577716441) (lf 7010510420318724866056) (lf 16577716441) (lf 16577716441)) (lf 14093884496544902529118)) (node (node (lf 1252030385236402182) (lf 109963377180726) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 35738356211759) (lf 1008922871877861460) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 8781623046772594769956) (lf 1843297) (lf 1843297)) (lf 3244331)) (node (node (lf 1008911880453079184) (lf 94566456066088) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 112713432342661) (lf 1130496974890811412) (lf 112713432342661) (lf 112713432342661)) (lf 8121032777) (lf 3408225))) (node (node (node (lf 9463472261) (lf 136348770959400) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 1008922871206674484) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712335) (lf 138002669371440) (lf 1712335) (lf 1712335)) (lf 2023543)) (node (node (lf 1695883) (lf 119855223881735) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 119853881704506) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101272277) (lf 1044949471886901256) (lf 15101272277) (lf 15101272277)) (lf 3318163)) (node (node (lf 10805797013) (lf 112163071557696) (lf 10805797013) (lf 10805797013)) (node (lf 1581121) (lf 1117019159479009382) (lf 1581121) (lf 1581121)) (node (lf 8302034753247350751392) (lf 8560145025396877279270) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3424567)) (node (node (lf 12013887651) (lf 981890277923356712) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745221) (lf 1130514567211335702) (lf 57730333745221) (lf 57730333745221)) (lf 109412288176133265261609002) (lf 3375473))) (node (node (node (lf 9740205138888510980100) (lf 105557411659787) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 981884780365168694) (lf 4228259887) (lf 4228259887)) (node (lf 8265082710607389065360) (lf 138002669486142) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1693419988264583256)) (node (node (lf 10805715081) (lf 13690830888) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091735) (lf 981890280339488832) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696389844703002650) (lf 828753600967917590) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211535)) (node (node (lf 1302559) (lf 13691076684) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 1130488177992351752) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906660549) (lf 8560145030894435418160) (lf 15906660549) (lf 15906660549)) (lf 3547567)) (node (node (lf 56628540137507) (lf 94566456131628) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455598217) (lf 1130525562596212762) (lf 114912455598217) (lf 114912455598217)) (lf 8523735147) (lf 3539321))) (node (node (node (lf 1269899) (lf 1008906381418037302) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 954863183674900534) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 138004280246376) (lf 1744981) (lf 1744981)) (lf 208915397509228)) (node (node (lf 14161191059) (lf 11543593004) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 109959619362888) (lf 16644571321) (lf 16644571321)) (node (lf 14832804045) (lf 936839992964333604) (lf 14832804045) (lf 14832804045)) (lf 3277083)) (node (node (lf 12819095707) (lf 15033417824) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1130488178260787212) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 1071984267011932264) (lf 128108608643239) (lf 128108608643239)) (lf 3490133)) (node (node (lf 26940786663433) (lf 7822338316140471222316) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 1130500274499485732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449944113) (lf 327691))))))
set_option maxRecDepth 524288 in
private def p32129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcea1f1c3e318b13a0e37f87bd0ed93a06382818e9ce703c402a8e72943f1a1c3408a1e9cff0cec063833f086a39f60c680b116ae1c12731c6870d020cdc19e827306dd0f8e7318e7907c631241a6833b016a0a9273dc6af0d92017273cc179069e0cea1f1ce3d186a0f8c1168c0b045e2e547318bf91cda2dec737c05301aa38dc12d80791cde061c0c1817f19122f1c5f1899d1cef03c473ac0b11ce71b84738c6b70de6046a737c25b067a0cec16e833f1842069c7324e6d809239ae06b80669cd305fc7124e6387c638f461a80b704b209f41398c211892069c116822f18162e540248e63066e0cfc1a78bf91cca3982733c0f9025139960ff80d51c6e015c0c687050e121abc35b870f0d9a078c02e8573006632046da8c6c9cc702dc71e8c3507c609cc624822d181608bc5ca827d1842069c12c80c1058e0b7c7318bc69cbf015c0f0870f0d5e1b240698e371cbe000402e4e638092074c0118e2517c605a40788e5f1cc3019c5bd4e5f80ae07fc72ec11903c2396e37a87bd0e29396608c805d0dde1f843644e578fc61ba272ac3d500d1394e20983fc9ca32fe4727c34f18b139361a68c589c7b020471e4e4b8846103235fc6bf0e2d392601f80669c8f1fdc3d9c7e90f65391616f81289c8709cc720c0db055138fe38b80b10d7e1b92718c67d1c6138f613c82249c7736cc6444e3985be0d3c19b4e3782be19f40b0816317c62f1c71ac07f1c61029e05580a71c67069c0f0433986722f1a718c101027938be14f80b10e562d5e3f086dc933b19f421b83ed9bd231da1f1c3ed07c6387c5ab86730c56188c18b8e2f04fa09cc6108c491c6226744cf8d9b0b2616442ca89989c6307fc7108b7a9c5f0f8c70f83371c422dec4698c59069a31240ff8205184238b62078c0a9c4326440334e1f816a02dc19e440f836207ba1f6c3e3066e0fb42d3840f003226440f98b7b184231641a68c490d4b07fc469440f87da16ac1f18337081e31641a681d3189206c4469806d184207fc5bd440f866e302c62c834d1892234c102806d16f50fb6341862b0c4615ac2b4805103a606c471043e38d0618ac352840f16f6264403683ed07c615a2207c40f0d02188c70f8c8b0cda0b74610820311a5387e20786a50cd231626ccc1b103e11f1630186c58d8a1f12207c40f1202164c35284b30ce60c5c2ce8902943f02dc0708a0586de0cea4c8c6830c56010c022856e8b3b19043508d990cb5103e352840f19161a0c315856907962642207c62b0d0615a46458623081e27ec4ce859d143e385c2c8440f90ae19f450a8a21073a0e5420746a58d061a043158623062e321470f8a050d4a15ac2b4866b191601444fd83c5190236bc5bd46a59c3e38b43528a209c5b0c5c70f8a050d02188c33785a705be3204341862b1b6a38742b78a258036009c0e946c7808a36ba352c67d1c3e28545128593062e19cc31686230b9218043df86c70f621fcc35286a10a0a184c2de84b109b2060c0928e2517c538ae06b806a940b2d5c3398a050b5616a45108a25143e17243238e298d42389e3f986c70fcb1f9433f4a058d061a0433e862b0c4615a4335839d072a288450a8857081f281420783f718ed389633e8e2380fe04f270fce170d0618ac31183171c3e15a4710c5911b6a320270fcb570ce6164c4818d9b8c82366a70ec62d0c46386e1dd844b096138661bc86850d0236d41dd844b0a79385e16e8c5886730b7c62c43378672030419b4df58976167c6fa4e15873613fc2484e039c061d020dec4c30cdd06ee0dd81bd0c6d384e04984329c0b19047024e118faa1e7e3f487328d871f5c36187590685149e33f85270f3e1f9a707c6510d520bd43374e0d836e00a2705c6c70ea9382632486a28e771fd439d4e078a461dec3cfc7e90f3d381633a86a29c071fd43984dd7857e1cd633f8dd70e69380631c865e8efb1f643be47798ef21e163fa87849bff06742a34dfd8fb21cd26fdc3130d2937e613b82229bef19d434f86010fe61fd43df4df58cb61e8629184678fae1f643d0445d88ba02e42334df38ad21a3c2484df18c920c8416949918b3e16844c84def802e00941d64ded81c2019a6f5c381081137a60418445070210426f3c70f0fc21caa6f2c0b5017214726f1c64f0ce1378618886949bbf194c1dd4ddd81be01a26edc7bd0de91616222857d877615f42c286369bb302fc0144dd78fb21faa0dbc1b5036e18da6eac08316ee111c2084dd38c9e19aa6e8c0e71b9f0fa40344dcd889e031a6e5c6250c6212c26e4c0df00cd371e06f83e300d137162698db31b6d1e3e3f0878e9b8713ec2194dc187d601aa6dfc52f088211926dec0e100d536ee1f2806a9b7303941ae82aa8a7709d42fc44098106111420445358c4612c2296c53b0a6a1a52295c52d0a561a526dbcb7109b22dda6d6c08306f636b26dac43f07920de41dd4db382f614bc220851c9b6310fc1ea83ba9b5f038c1ef80689b5b108421e84089b5719fc1a187e70fd21d5a6d4c5d90c5a369e28183150d29369633c83f70b96137433f87851b471fd43f24da1847219fc39487c70fd9367e27d86949b3b19e41fb84e288a7114c22d80c69b3719743508d998fa6365e3fa87f29b2b18e4322865e9b2711c423980288bc717842f180b09b23174414a86088833173c20c420d83ba083232dc6390cb5) (ReplayFast.packedGroup 6 0xdbc19b833b058e0b9c0af818702fe39925c5cde917b51cb64e1833900120ecc745827d02f20cec19e82c705ce1cb45c54a0580ba000408c485380863702396cbbb045e099c03c872d02d203c402a80cf045e099c03c8853140a031c21a8eaa940b039c62948538106214c2dc8c4c8e5b0cfc5ea8e25002e008c0cc806703a63004067803713a6021c14f86d50fc61cb24e1c009076630da360c04100cd0ece13e86870d0a0b7473c8e910679002613e800903621b04004827d06721a1c3408a050766057c0c3818302fe05e41b78337058e270a757cead01613a563e886f2938701f47378c371d5e3a524e0c9c10bbe270a758c5df11d93abe02480669ccb09845dd8bed17aa015407880d502323994756c6f31d531f443704e959d3e2eec5b5805504c2034c5ea8e6501e23aa21d9c27d140a00240d8804900fa39bc19c86870d020cec063836f02823a540f88c370b1210fc1d9806b16e6082c62b4eab81623aa63708ea78d6e1bcc0904ea59d4a2f7c0b88bac9d4b05a40b68bc29d2b3a54751c43f18593a5633e8de9087e112c6378bdd1d2a31ea003c2610cfa0a7c717872b000e01543578bb50e3637a410d8ea18b722efa74fc07700f22f3a74ec0d316e53a6e02481d2801309f403e8009067a0b7450280c71d3310fc6294851979e05a45da43e38fc21bba004c00904fa01f47378339016a057c0c3818302fe05e41f1807904ce3a6442881ef05ba39244e94e9997fe2ec45e58be51812035421d8e7690a30ce413e807d1cde00241f1826700f205e40c1818702be02d44288beb176e310c21d8e8f1c922da274ac5b909b2273273bc0551ced3a3e02a803101a23a0e02e8b5781622d5c3644851867209f403e8e6f00120f8c0d2817902fe060c0c3815f01861a1c341824f045a1b044284e659776315402a843b0161214603e867d1776314c02a8e8f1c963132360c2dd03dd0f8e13e81ef05ba309a004c6870d0609f403e8e6f049e0ce433e80190046009c73486c11cca02d4061815f030e05e404d8411082600240c183e28013008c73481a100321a1c341827d1cde093c03c826710a201540048e9517a2310c61e80f1087613642dc84011d0604ca74bc7bd0dfd3a56102822d1d1e019c5b84e8f84ce01e433e84390b72284c10d871d0d661b7c05880d5179213645fb400997fe2f2c5f28c09180a03c406a80089ccb09f419e82dd140a019c60089d3986e08145b548518d0e1a0c13e8e6f049e214419e82dd05ce2eea428c0231cd2009c33e80c3030e060c2088bb717622eb45df8bc3045a16e426c8a1287c70f8c5da46c18d0e1a0c13e807d1cde093c19c86c105ba07b442889d31332309a502c6870d0202d406c8a0493a7274c4d6c5e513ad266610a89bd0bd226e2428c99b133e17a44cc46c1804639a401380190d0e1a0c13e807d1cde093c0ea867d062e0cdc70f833d067e026c061815f030e060c0bc841308221b045db8bb5175e2f0c5d88bad177e098403c80d50876136411688511c5d1b063438683049e01541f18e650b721b044d64e6584ce01e461e8c0517e631cc11680d5087638ba360c67d0ce616e44cd89bb139a275c15a864905a61cf4360874306161364604822d18850f8e5f48c23179e30c461580d504c201dc07880098876136400443398d0e1a0c1f18e8f00fa0ce43b6827d1cca093c737c1b9045139963b68e3718b1393619f818c9c6f0d3416e83368edb0ce46058e8f0eda308471b81fb1cc938de19c8c0b1842068c02b83e304561a1c3418e4d013a02ac0af8e3717f23a14624824f04f20cf419d8e51858e0cfc7494de79bce0a7a726c339181630840d180571d1e01f43b683e31ca231241398241186a01e41318e6f1c9a0cf416381e10e261f4437080c7086a02c2726c3e31d1e090461a826300f2015c0c38c89133a02c437086b70e2638cc1638e4c9cdf3a3c7288c491d0a2fe43b680d11ccb39245bd4e4d9c9a0cda728c339181630840d18e8f00fa0f8c11586870d060a1412782790452008c7348be300ee394470b80d517f239e462c4e5184f23a3c03e876d086a267406381871911385e12e8057016238bc370833f0d6e0cdc38982c703c10ce6747876d07c608ac1218245009230d4624807904b60ce40af8187030605e46448bc717f2267402a80d501621b8435b87131c2e30847288e2f1c66398619f82c7066d38ee33e8e2f1902267471d4e5183fe398270bc27d0362385c0f74e4f82d2046219cce4f058e3a3c1f18245189239945bd80d300a60ce45fc8243186a096c728833b04fa05246108bab03fe38cc0178e7b0e1d394619c8e509c9f0ce45fc8e4f066d399619c8bf91d1e01246e4433986723a545bd4e5f8d5e1bbc08d43399d1e0f8c1218c351cde09f461081a7048a312412d8339066e0cfc73243399d1e0f8c1228c4903fe090c61a81a704b60b1c72f83389d2b3a3c024876d00cd3a4e14f8de703c139be0c58e8f07c609146248243186a01243b686870d020cec1b78e6f1cc13a3e1f18e8b1d0a1a1c3428e8f1d2305fc0ac4e8f87c63a2c1398e4d06753a363f186fa9d171a1c341825304ae020413c8e868edb0f8c3438683016602d405b833b05461db41298e8984ae3a1e0d982288edb037464046bb8fc61b7a004c1330df61bfc35986bb0dbe1db4058800907f93a160bc827306a6)) (q (ReplayFast.packedGroup 6 0x10dc77b4f1b850239e4343868502ad3c660c182df06793c5e1428eb5050205fc734833d0046005c16e86a516ca074c78ac20517f5265e05182851d6a3c5433e8995133e0a0473c86850d02030c221844f067a150c16e89970a0e307278ac0a3050a3ad470bc2810bed214607d8e68905706c40e940a78c7a2142051c0a701460a0435280171cd23afa352c067017217da053c0a701460a0473c8e3d0d0e1a14774882b002e39a474f86a51c2e3c2402481589c8b060c722482b9c7a20ac7348e9f01460a0473c8ee9014e176c18b86a51c2e07fc1008f09168a2de4786c6870d0a19cc31689031b3624043348157022a159c24846a58d4a2d9a70bc281034e2dbc70b482b81460a044158de7818617da415c02301460a0473c8ee9014e097402b833b067e074c784882b1c5e2dbe21a85f6814f028c1408e7904ba38f4343868502be027471c833d06760b1c16f833f1dba3894011801701f605740e98e6b1e12379c05340a398fe057c0518b6f1c4a005c6e48c7f01462dbc0af8e2501f6005c76fc6870d0a39ac0ae4dd597e6058c5df4b6f9d7e372476e82df1c3e019a428c2b31de5028e63f80a302be097402b8e3d0cfa2144509899b13da288c0ff82011e1204b42858b6716f22d7c0d38e250436009407580fb0e3e37545ad87d10ace2dc435a8b6f06e600ec009485198fe057c19c88511dbe3b747128023002e074c7848f149dbb3b745d68161175d3b7e19c8e3d18fe214471c85b902be0ecc76f816d02c212bc5fb4edf8cfa2e2a71cc15f17d205840b18bcf07662ed2428cc7f0146027419c8e3d1c7239e405e80c51e1a21445b381ff1dbd3c362dc8f0d03fe3c562ef899e9e1b057c33e8b5d16e205a42088b5f004a389263fc28518fd3c1e08c80f101da2e622f7c0570dc61c5405885ef03d11aee10d80b10d761c7238dc7e10e3531fe63f86ae9db73c1c76d8b8698ff0ce44c8806700da038c1ec8c7e9e0b19f46f48c6f01c60f540374dc588723bac4e1cb8f18de1ffe1ea86b3807e38aa357c9c306723ad435786b308723bfa359c3391d6a270c35780d500ae09843ff8b6700f202c44cc86df0d661c741308291034e01e410d85b91dfd1ffe0408279044a08a41158e8b0486008c0d08f091cd2385c03b8b5e8d5f07fc3ff86af11da17b447449ad8cfa1ade6f48c2a8d5f07fc06a805704c202c436e86e10d5e1adc364871300ba23b447480030bd2078a4ccc05704c202c437086b70e26069c75c8e170ae626644d649c39d6a0ce433e8f0513863ba45b081ff1b8a3bd66f48bf29b8b015c130807b087202c437086b70e2637145f48e9d810209e411282290456068470b4dc580ae09842dc89ad1d71270e7828ef504c219f473c834f017a031413c8337058e3c544e18e8b013205042068f171e1a034c74e8b6716be37142dc8add052e2732786ce9f1e193c5e74f8bdb177e2dc407880d31d553c5633e843908763bac789cc6f1b6631ca4e1c67d1bd20d3c19b82c71cf209e402b826113862dc461580d303fe01e40588ea91c653b863e8871293870d3c19b82c71cf209e477a805704c201ec7898141138616e47708f0d9e1a07fc5ae8b5f1dc703c47554ee18cfa034c74e8b5f1b8a27341478a1293872ed44e18ee11dc53c4e03d805704c23c3c05886df0dc21acc35b871d0de61c4c7898bb513863c42789c07b00ae09840d38e330b7207fc10d822f16b13c4608c8bb49e1f034c0678b589e1b3a7c02b80b10dc21adc3898e33176a270c7718c2a9e17267c2ef899a9e1307e40ff8b629e0f08dc1178bfc9e0b3c140bc80df00ce3afc00b8e249e0b3c1403380e317e93c163438685002e00fc73481589e071c24780c7d10d993bfe33e8de916e13b5e02b81ff1dad3ad675a8ef583060b7c71c812907661a1c34280f902ad3ad60048eb51dea19f45d98eff02c605c45f38c1d1b66306a75ac07300ee01e45e68c0d02fe3ad277ac0c91de93bfe0048bb300aa0ce477c826101621b8435b86f31dde3bf602a811a9df716e460c4ef98cfa10e477bcde918313aae02a8eaa9deb034c0678b651c922e12777c0eb01e23bba779c2bd1c060c2a778c7f50e8131fe2ff8c7e9ddf39a45e64eed81860cf2775c67d1bd13ba606a80d316c13b9e2f28ae29dcb18f415e8e110cb93b8e03d88511d553b8671e80c901aa034c0678be9185a2d9c5c38179069e00fc034807d013611540cf4edf9c7a05fc71280fb173e015c130834f02820cdc5c382c7006a021c36986af0e1e079c2ee85e514453b760b1816917913b6e1168b829bbb01046ee4ed9952617945474ed7805e017276ac62f0c4605e473c82ef06793b4e3f186d49b470b1c71947c98c4219fc6d187c89da3389c3514ecf895e31ea6e2cdc516c13b362f285dd16653b2e1ea8ec09d931f8c38e4ea99d521c4a763c19d06dd3b160b080b101123b0e36e87e10da52b2e56585df15913b060348ebf8d0e1a1401f804102b5392e21e8e4a9d7b1b840584ebb834208a275cc1a703c5392e03e867d1c953ade34386810c5e188c177836f066d3ad671282791d67008c1144e9184f208a2732c14117d538c60ce851c9b8319f421c872d9bd230f21d9c07f1c6100260048e8b1c7a0ecc3968c26986f19f421d8c2d1b6630c24e1c0eb01e239a45e7472d867200241d9827d0d0e1a0403c89c30e5a) (ReplayFast.packedGroup 6 0x8c0f883170ce61a044c48937122e0acc18587410fea1f4c32f89871693169c336465f8c7a1d541048c008c1f23a478389450c1e0d0c1028f7b122d183e33e8973126e262416183b30d0a19cc34087570eb21d743f487d90ebe1d0c3eb87fd0616183c30b86a30a0a3d64283898712f6197c2598540865302d415542c385aa23a4343868105862f445a4832916be07fc5ea8bcd05ba2f5c1b58f0686530ca45cc804100ce038c5ee4b4986522e645a48b5f1c6301046e44b4985862f4416a88e90cfa188c31681ff17aa2f347ba82e317ae2d24258817b089638c47834b4991d20b0c5e88bd50652082c5f08b490cd23d0c7b989889e8723a416a82c317a22f547ba8bd703fe2f341058be11e86160c13f85f29ee7261c3aa87d50fd21ccc7a3891685870ca45cc8f4516be3dcc5498f7306522d2416a88e90c5e188c16182ed05ea262449b8987122e0acc15f87390ebe1f7c7bb42c39ee63e2c138893713120ca45a482d511d218bc31182eb179a0bd40fd8203130e245c3aa82b31c220b0a7c5cf7305aa23a434386850c5e188c7c582eb179a0d740fd8bcb02b2036c7b74f8b85aa0b8c5ea4f898d921f84377811e9ee73dcc139833b0306061c5ef8bd51eb20bfa7c3c7231f0b1e6436d4f8397963e0606d824505493dfe13882aa9eeb0b747428f749efb1ef4390821a9beb19042838df490433a145e84329922e20841948f7b8ce6262449b8945063a029a410c32911d22f544108b5f040a07ec5e88bcd1c6e3dce5eb8f07931224dc18e89449043042c4104825808a01b2410c6870d0a056c75f8e6a8653245c1948b5f0ce624dc4108bcd104a2f2c05383171ee5209647481f917a226446f64821904624dc412882113120ca45af8bd505aa042c16388e905c60b745d68bd702de3c1c19386f50f7a1c847b98bcb038e072c10d8bcf1ef306e413b82289ee71a1c3408f731b9237b41b5432985aa2f5417a810b169223a44c489371046245c4c383290fd21f547bbc5a10ea90ca6159805316920b5416388e90ce61ccc3a182bd06160c3c0e381cb03f60c9c194821b179a1c7c17187d1175a1bcc7834f75979a07fc5e84f7382161a1c3428f718092056a35ec72300261e6435e4ef387663bca7b7c24505513db613881ee9ed719747b4c67f0faa1fa43f34f67831a3d9673887088e331f1c38c4f63807e057216ac93705aa24a419289889ec302d43604f5f8bee2f8a7aec6870d0a1a041b585431eaf09d43f94ef3818606045e1869d0a4b17dc5e3446788ce1492526c20517950b5616a89368f0f1a1c34280c1016a05d43c382a493030d3419b42d585aa24a23aac6410cb90b563aa8673056a0b540e28981066e2d447798a3293030b544c08c4b149a2f54731ce851cd2050401180171d16074a526ce6302fe2f524c0c8e90c56188c526834d1eae0cf413e82810e8a077417d89810b4e16427abca4d02fe060c0c38bdf1eb20bea526c2d511d23d445eb8a4d18720d7459a8f5705f52cd603f867d166a04f27abc11703023d646314b358d0e1a14011801701f61e1c0e94a4d80fe1a1c33e86810d060a141b58175027a050401180170332074c033825316da08a40ff8277182d1e1e122815c8e8b3ad4607473d8fd21e1a16ac9890c920ad447486730e7a18f418587410e8a1d243fa87d90ebe1cc439f87fd057a0b5416981fb022e077452682fb18962dac70f8e20949b19cc704862b0d0628a4282867d0c4618b459785071eae2cd2514c5a70ad51cf64c48a2914a629343398f5d0e79293615a86490ce60b5408b8a471c123d743fb4a478cfa291c311862d0a0a141c7ab8a4c945319243398639145219743ea8f5d8fd21d0c78b4f5b87a61182514c62b0d06164c2b5475591d219cc51482b50ea93d66282867d0c4618b44c489730a0e25ec7abc4c7096128a6474867314520acc3aac30b0e821fd43aa829906853d563ec87d69ea71b940584f5197ae0ecc5de4f4f9d0a3a2a7a6cbbb1e970ecc5ea477b8fd21dea7a4c63d1e8f0acc15f4f4581c21b0279bc229185129be19f8a6f1e6e2b327a1cbe30cfa2b3434e8bdf1e8336cc5ee4f3f897e124a79ec9ed14460c744f94f3b94de2a7279cc0571c66078475d8bce95270d345ea4a6f94de0c641928ae294df2a4c18e8a6e9c170d0c70587409e6f0c845314f35843e1c7c3e887131e673ae4798c5730be13cbe15982bc9e5b317421c8c669e5301fc7944f2b82fe0cf2794c227044a008c0608e249e4f083c1ae81411db62e241198bfe876705f41d94f21805a00bc5c6814517453c5e15a832506153c2e14087f3888617da374c7f50fe63812352c6e90fc61b2a051c6a50672028c7854c57979e16e45ed40a3850a1a9400480a3182a07e40ff820118022dac62b8f17143f02d406f8a1e9e2f214c62946a581460a047908f17182a07e40ff8c0116d6010c3524db79b6e2d7a792c3f718dd3c5e78b86230c5e0a0419e80a31e420bbc1d9867d132a17dc2248443089e31ec63784d917b93c8e096850b17bd3c86140858f0be53c6e22785f69e2f0a0405182850186060c0bc85fb0b1e3ada786c443018d265e12d825d1819028e14280a31d6a0a0473c85db062e265c78b8f1b1e420b745a68f2316ca08141058bfb183e01340e980231e193c8e02086a49e43028c1428eb51e3f0a046f3833c9e3b))) (q (q (ReplayFast.packedGroup 6 0x1e6438b81e1001a000c72c400b814a06040af80c10176014c5c18f8904d22e6c0058a050f321c5c71981e11d7630c2502c0530da21bdc5024b9b97063e2413480a502ea057c060805301a2032c5c081451e8e2e6c5f480ed1c663eb672d811880172e0c7c48269014a057c06180c100a63eb43de86e30e2a07840f3800b0ae602c42fd8fb3887626727d6c0a5172d3aa675481e69f1302940bf817502be014c7908bef01a23e2402e4b83818202d45c182aa9eef19f4543831d14bd2e5e37a815f00a6047a5c1c17503f63dbc052818102be030c06080bb00a60cfc5cb82691f5a3ecc5fe8c091e8e08a45c181a10bee01d47bb8c0b0d3a0cba7d9c181146630c4519815f018602d406082a90bee091461a8b8708761a7403a8fb181620cbc37187bd0e9d3ebe5f48a3317c93dbe05a80c101a2032c5f28f6f17013eb613480a5025603cc0ba818102be030c06080531f261ef4385874f065e3ea45fb869d1f5717dc5fc4fa982be06325cbc0a5025603cc0ba818102fe057c06180c100a62fbc60180d1146630a47c987bd0e160632052c12b01e605fc06180c10cfa2e5c16680a503fe07ec61c8c03146630a42fb8c670b7237a462e4fa7816a03041554b97825603cc0ba817f0766014c3438681175e2ef40688269172e0dac72681ff06823bcc444832511453bce1d98175175e05fc5de834103022f0c7d0815f018238bc1158f29176a08547798aa0972f0ecc3c38b7d005a06045e18fa102fe2ef41348175175e03440af805301823e9405886dd0fc21c1436980b5031a021c19f822b05491e1e1d9818117863e840bf8bbd04d205d45d780d102be014c0608fa501621b743f087050d9205145cb802f00ba07ec3c34fa580f201d45da8fa39e8e2df27d0c67d086e3e766f48bbe814b05d40bf80c100a60b347908bef01a2017436486cb0fc21f8c36e86ef0daa3e74052825d04c630e46148f291e8e08ac0438b8c9f3b05fc0af80531f3a2e8c076811a9f3f10dc0584f9d82fe05d45f780d10302318c0af8053028a2e3403a80b11f3710dc7ccceeb18b9393661c82cd176d1e1e0ba83b302be2ec45d78e4d0f0d3e5e0af80b501821a1c341825517ca39341524f9384c6069c03c86e30e2a02c40f485730bd617ec7c94f95819203440658bc916fe0d7412282ac9f2726746444f9184e63caa7c7c0f102d201e418282cd1f1b04c43eb8f8b9d2a1bf27bfca6f15393df637282190e471e643914e8797fe308c0408e869ef7069c7bb832b065e0c1434e8f2717c53dde3a687510fa21e6438986e503d202c42b9843b0a7626727bacf7517c528ce0d98a329eeb0c1461a4f73882230f23b1c7d10ec53d7607c8e449eb30d341554f4780fa09041124f2784ea17da761cec301613c1e02482430366074a737c6df0161382e06880cb17ce05045c24b3581de03b45e683b31765294e61183051871291e0408f789467020411f8226945b3c0c0c649d39e021b5a3ebc0f102311f3e18282188b4b03942d247a782fe1d56139833a8b4b0ecc31786231d0a3dfc179423580f20862079c2d5058608d407983b300fe1a1c31786230d0605047a785a505d91d0e31c87548e67389407d815c846b1ccc11a8c01046a1ccc07982c31e522ff448b88ff1e4e3dea399c2c305aa1a8c0e983b30c5e188c01181b11cd20bca351c07f0d0e1a1433e8017009a012409e817502b916961798f7904a603941ae8f7e846b0b0c03f88e9038a08d407981751c4a0504011865f14aa072c5114235846a03ca2a6c31d068508d64748209046a18e43aa87d70fb21d6410281c505860ecc03f82d500b2062c0ba854d1c4a0504011865f1e5216940e5834714663c9c1ae8c228b4b0b0c03f81c502ea050471280230cbe23fa11ac8e9040a071416183b300fe0b5402c867301e6062c0ba8e250282008c2a685a50396197c51189ed144208d417a89f28cbf1a1c341825704aa183e13782288b4b0b0c1d982d50ce629545298a2d148e0bd45198347063a1d5c3ae87e90ebe1d0c3fe830b0c2e1a8a2a6c62f0c460bb474289d2846b0c7415980a70616081470541c78b1e17ea079c2c3038e06040bf815f05aa183c32f82f5067e0ecc33e898912e6245c4c3823501e63d445e185070d3a25ec7ae8bc681e703444c48641126e0acc31e88e90ce61694007800d01e603b47a38739031a1d7c38487df0f9e1f443aa86210f4e166c2a645a585aa0b1c7a142358cfa25cc4c48bef17ee141c34e897b1eba2fe20e3c2d50c1e197c17a833f00a6016416183b300fe0b1c474862f0c4619cc71280eb01f6262449b8823122e261c1598f071e862e6c2d281190dea08d43de809f1dd21c845f5834d166a0bcc5f28271038e072c737821b17d116960b8816f1c0a0c2c3fb83278fd21d0a11ac02f056618f402986ef0dea1f843de86c90e42017c2d287550faa1fa43f387330e8619fc15e830b061e08d40e3832704353d0e02980d102c6063408c8e950e113c1e307865f0586245c411893713120ecc47486870ce61a045d780d11e0e2edc1b58205062e029a783c2c307662ebc03f82d5067e23a43178623069a2cd41798f51176209c40b28327038e072c737818d176a3df438547418f7a1c8232fc60f05860ecc16a86870c5e188c340836f05da05fc59a862f0c460b0c1d982d505da09cc17788e91cd2) (ReplayFast.packedGroup 6 0x3d1c0d9822b181e2fec102829e9753002c5e6807700ca03440af80c10176014c0c68b350e160c143de8c0d0db208945cec22b03ed2cd607880770ed9029600580d102be014c1668bd701e23d9a032c33f014a019459a4b979cbe1b22207c0c1017606840d38f3680cb002c1638337059a2f5c07880d102be014c0328f65031d019634386850316002c0ac82c7066e0b345eb80f1022e06240af805302361bbc3f086c900ca103c24e8c60881f0ef428f80c3016a317c1e0845f0852316a032c6870d0a062c0058159058e0cdc1668bd7022e062428280d100a6017c032803103fe103c7264b35867e02941638337182e0c64190893a8edb04c473886fc83ef00b404341e58016057c05a80c10d4607941558bd083cb057c35181e501a2014c03b87d70dde1bd43f087bd0d921b8c38a8fa7171207dc01681fb00b91a8e06881ff04ba2e0a2c1c5730bf50c6e61a8a3318150796068815f016a0304029831b00ee1f5c37786f50fc21ef436486e30e2a07940ff81fb055607de0af80c301823a1c0d38263016207a46e085730bf63122052c33f0316002c343868502b2029418d80770d0e1a140c5800b02b2014c0af831b0fae1bbc3f086c90dea1ef438a81e503f607fc37987d10dfa03c406081f7026604c426c840f1d0e310c107818714a5103e0608f471f0230245fe81871f1e300a0f2c0d102be030c06080531706017412e826304d6000c0188e8703ca3d1c2b985fb18690c6e068800b02be030418d8b8304ba098c5e88f47179d0c6e00580c103fe07ec20741f782be014c0fb87bd0dea047a0fbc18b01a21b3c0fb831a881f3e0c5e841f78e2a1a1c342818b0016056406180bb0cfa00cc0fb840d1c96109463541f78062000c0608c05081e07fc0fb440f81a2057c06180c100a62e0c0f2826904d615cc62e85fb0ed90c6e343868500160564060805300ba07fc0fd8eeb180a07de7c08c3c814b1a1c342818b00160564068811702be014c5e6807701e21f5c37a86f30f7a1f4437186fd026204cc0528c191c96306a052c07702be18bc31184d9183a061c1798c1714de0c6c1fc80b08017057c06180c1017619f40bf81750016160c05281f71c16305c5f38f931f6a303479482290456009c2088c1900f6103c1a08c0f172e3d1c3de8b850db2021a207cf931c1606347a1870b166a1ef45ce86d9028a021c5c241f78186030452381f70d463aec20746a38cfa01e403d86b6881f291c0ba817f02be014c2078c2917d203445d48a470186030413681c71869103e20780a50b0605fc0af80530d460004790811904ca3aba207c0cb081d1a8e0ba80590d463e240bf86a31f2e057c0298ba9975202c27cbc26504b630e2351c17f02be030c06080530d46103c5d480b11d1f099413381c718cd2ea6052858302be014c5d486e0881f04ac0798175018603040688bf51702392c2078bf28d47291c09580f302ea057c029808501963a3c1158213046602c436e87e10e0a3e5c0d886a303a53a3e06580a50b06057c02980870dae2ea63e886f3023d07de52380a50b0605d40c0817f02be02d4060805318c62fdc61880d100f209940fb80b10dba1b843f087d10da61c143798fa902320cfc1a0800101da310c5d482a5028a08ac0438b9283ef060433e8fb8814b160c0058175030205fc0af867d058e07dc60e8c6317ee291c618807904ca163c60480a51d1e3ee67dc8fbb9bd231ca7dcc0c3018210e40e38c88814b07dc0c082c7001630742c78c09148e30c409580f30186030405d867d041207bc6438027014a1044644831f8b7231ca0fbc00b02ea05fc0af80c3018202ec029867d03ee382c60b8be71de63e4c7da8c0d1e5208a41158027036610445fd8c1900f60c7c3f186d5010e2e147a38c0f0682097c7dbc2051c5d0c7e36f870701620c7c0c64fb5801604ac07980c301823bac60c85b91f4b17dc6104f93805a00bc5c2814517393c7602980330786017a779c67d1e3907de06180c103ee3aee21d85f713391e1e1368c34881f16e47d541f7858e03040fb8787081e19f46f48c049cb3291c2c78bfc8f0f07dc52382c70b0605d40bf815f0186030405d867d03de07d4013841117e63174615807904ca3a3c104858918e907de52382c70b0604ac079817502fe057c060807b03ee16e46148be904da163c5fe8e8f041207d42c48c328b1f030420741f7858e1e1c72c81f70b1e38b616380c11c5907de06180c103ee17ec0d88c0a9cb301ec523858302ea05fc0af80c30182071c6338bf9186a09947474787818207bc0fa81b10b1e302c2c482091915160e005812b01e60ecc5d98a47176a3bac5df85b9178e075606180c1038d029606180c10b0617ea005c12b01e605d40c0817f0766057c06180c100a618bc31181d505e602940058baf177a2f0c06882691f4239647d2878701622df436e86e1005a1f843e886d30e263aec0fd8bb114662ed40d381e90ae617ec0438bc7042a1a745334ebb818202ec71981e11d762ed272cc3b302fe002c5de826902ea2ebc06880a50c5e188c0ea82f3025603cc02986870d020dac5db81ff068221e4779400b82ea01640058e591f1303447748bea9cb3002c052812b01e606040af80c30182014c72c81ff03f63a1c7c987bd172d3966052815f1f1209a45c14b9b818202ec71981e11d762fa25c1c053140a)) (q (ReplayFast.packedGroup 6 0x2eb403b8b4702be0304029867d0ce63bac5df84d90b722ccc55f86970d3a0c1c5de8ed5175e034405886df0fc61c743b5821b0802100c090c5d306ea0ddc3e440a580ca06145d980a503fe2edc5d4800b175a061c5de81fb176228cc5da830503ae01dc134817b175e03440af805302422f1c33e821f0e3a1f8c6f486df177e10e405841218cfa2f1c2dc8f9c814b01940c28bb3030e2ef40bd8baf0c5e188c17980a514de1ad40eb800b175a01dc13480d102be014c09087170f321b9405883f905f33bac5df412184d2078418c83211379029603281851766075c0058bad00ee061c5de826902f62ebc068862f0c460bcc0af80c30182014c33e812103c615cc17c85fb176e2f1c6f48bbf087202c436e86df0fc21f8c369871d014a2ed418285b9043d0be60eb800b175a01dc5de815f0d0e1a04142836b1e762ea45e385eb1dcd075e06080bb0342069c1148bb48243014c0328185030e2ef40058bad02f62ebc06880770c5e188c179815f0186030434386810e2e1e64372812106d63cec2f1852482430614032817b175e03440058bad00ee2ecc0c38bbd04d2057c02987170f321b9405887130fa21d3438f86db018603040528bb5034e0c14196821f0bda1492052c00b030a2eb403b817b175e034406080bb044a3d1c11581f716f901963178623022e019405281d705f20c5c1798121059a160c2f780f104d20c5c08b800b02be014c4d3818910f229b40d18e5c934f057c16682690b0617bc078805302f62e6a48ec67d08723bd243cc3170016062462a8c4306ba39cc52b412180ca02940eb82f9059a045c3178623062e0bcc2c185ef00a60a140698ba910f2048448e8c8882430b342c185ef062e1a1c340817b06d6048248ec07704d224746188305134d24760af80c3018202ec33e8229044a009c11584111c5e10e4639487980a609a4166858301a62ea42f780770016057c06080bb1d76247443c869d08763ec243cce3b1eea08ac11245ef84d2002c0af80c3018202ec5358f390e261f443a6832f0d3a3d7a2c1c2cd04d2002c0af80c300a607fc0fd8583179229ac5ea8bd117960d745198f9510f23dec5e7458383f607fc166826902be030c060805300ee2fec5f58f6f1f5e069c1828a6706561d343a787d10f7a1c4c2f781e90b062fe25fdc1fb03fe0b340bd8a6d17f631541ae8c4294db030448e83051d0e30041ae81e514e6141c0cb8a6c9803309c5198c0085f3029403282f917de3ad40ff8c4b18720d7477b4eb585f201945f7811701822e5c75a81d7032a002c7778bd69e6f16e46144eef8cfa37a462e84d9137d3b9e135805301a602c437087d10e26078c2ee8ee685f3030408b8065172e3ad4052800b1daa2f2417c8eef00162f2403b815f018603045f6834d17d6034c7d58beb08763a744cc8be885f302d406081ff17da3d645f541d780ca045c00580c103ae2e5c17c8bd71daa2f225cbc17b030e2fba17cc1d7067e02940328117016a030417c81ff1dee3b545cb4ef7816a03041558c3885f3030408b806503ae3ad419f80a5018618bc3118eef05e63bdc17c4f2187760ef403042f99896103c078833f022e014c17c81e30e2e1e647758c5d09b23c8217cc0c30182188c31685730bf6319c2ba8c65096219a417c4f2180ee057c38081328f971fa43e586209def09ac2fb8c669ddf029403281170186030476a8337058e3aec1358faa9d77014c078815f17373eb45cd4eb598c63b545fb41d7814a045c3178623062e0bcc0eb4e7380ee09a406080bb00a60c146188229044a3d1c0d0822b17260784065802d010e3e1438b49b193620c744d34bfb816a03040ff82ab18850486166826902f603c40af80b50182014c09086f50f7a1c545cd81ff172f0aac5f54a6b97be05ec5e441d7859a075a366c53907a211920ebc91d063a24b2052c065022e002c060867d0c5e188c5e68be71daa05ec1798c17183a02940eb86b58cfa3ddc18c83211585029606080c3014a3e920f2c67d14d62b7c1928a98814b01945f3817b183a030408b8ed5182e002c5e6867d0d3a029460683051586075e26c8ef6814b01945f3817b183a030408b8ed5182e1a741368ef300162f3403b815f018602ec029867d0452089401381b3045610445fd8c1909b22b7c60a835d181e034c7db406580ca02940eb81e50d6a0b1c4c08c148d6b019405281d71dde3d0a0f2c0a500ca075c0c58117018603046078eb70bee3ad20ecc379091e0eb20ebc18701a2002c0af80c30176014c33e81e5172e39cc384870b0fa21ef435a86cd0de61b8c75d805d03fe07640eb8bd1188601dc07880b1002610dc1b88f729d77057c0298eaf8002046a739c0d11f51397e078811a972f0794163818701a2002c0af805313022f5462a80f11cbe30045cb8c6a9cbf002c5ea807701a2057c0298a33184e39cc13180b1086e3bac62641e58016057c3518bfd17a22f541a681e498d7014c0fd803100b90296032800b014a31ac5fe8bd698d731ac0af80a501a209a45c181fb0d46019400580c3018219f45fe80f317a22f2c51985f717c6382e6f48c56950b17845424c6b814a002c0328bcd17fb03c47a14323860a0caa052c065014a0c8c60b4ba981861cbe06085f686472ea45c2800b179a0194068815f018202ec029818d166a1c2c19183050f7a30343978229044a) (ReplayFast.packedGroup 6 0x291c74f815f00a619f433980090a4a08c417c8065148e002429285e700161a1c34086db065e001c5e48be906d60c145508a9d0b722e5a197c4391381001e0bd85e700ca0024523852505f21b6c0058e9f02be014c05886dd0dc61f843de872b0e9e001c34e8a6b18620c1419582c70b1e1adc6044007801601945238e9f001214940af805301621b8c3de874f05f20cbc163832d0dba1f8436481770bce1b6c0038e590062081402e4007801601945238e9f02be0c1407982150b1e293400346db801601945238e9f02be014c5fc8c351eea05ec644899d01621b7437187e10f7a1cac3a7832b1c5a1ade102822d053d0be60328a47001214942f3800b1d3e057c029867d0db60be45f18bf91eea05dc0bd8bc7191203c44ce80b10dbe1f8c37d813709b20fb217cc053001601942f38009148e149436d867d13661adc2d885b90b6e27045cb82f917152e5e33e869d15c605ec77a4ae38cfa3eea4e0c67d123a10ec57142f9860a19f456185e7001601945238e9f02be014c33980b10dc61ef43a78331058e27045cb817702f60be416584d71f752e5e52386870d06163c5f2824f05a308b44f742cb85a20b2c3e449c1818602ec33e862b0d062d4c2c7840d08220e5c2b746b79d3e057c33e8be9179e30dc0bd80b118621b8c3de879510f21ada4d9ce9f02be0b0c53782c713662fa461b81771dc62ed24d9c15f0cfa0c14566869d1366270438e87e30dbe02c448e8ae382f63eea4e0c21d051a26ea4d9c43901621b7c3f186fb0e3a266e10f800d02611b6e5238e9f02be19f43398231972e2fbc5eb8b5118ce30a463181771f362ef405880f10dbe1f8c37d871d0ed63e642dc84d908060dd45998011026e0ddc34b821b060e08c43e445e780ca291c06180c101761a1c33e86810d06062c2fb800906d626cc2f383410532319c61485ff18ca1b6c01381b10822093c62e85b913351b6e03280c10b1207c22f3c065018603042fb80090d021a1c0c5836b1366291c292800b0d061b6c2f38be3186a1c3412781b100ca291c0058f7517c6057c060805303de316416382e306562f1c3a680f11d4d179e0058065148e3a7c0af80530bce39f236dc00b00ca291c74f815f00a62f5c63385e701621b6c71745e78bc2179c57149b3818603042fb8295052226cc4e08c6693670a4414a89b305220a5406180c10bee002c0328a4713823dd236dc2050dc2300c36d87d10b1e2ef437982c70fad2f16631818517792e6e36e80b0937b392c62e470d86820c144f346db9806312c171858e8a4b3e5c12f8c2880cb030c06085f700c9103e74f8bcf034e160a0fbc67d086e2e2a052c581188d01960328183014a07360e6826b04da305a0e6cc2104d2319a052c52500ca05dc0c180a50016057c06080bb00a607dc6108be317f2319c644899d00ee02c436e87e10e1a103c61a8229044a06840d9822b181607ec01881cc881f002c5f1807702be014c4ce80b10dbe1f8c37d80c3017619f41828131026a000426c8c77081a104c7628b951c9632020fbc52500ca060c052800b0cfa07dc60e8c6317be103c61883050db6228e21c8fba8db7103c61881a700162f7c03b815f00a619f405886df0fc61c7410f85ef8b723eea207c00b17be01dc0af80c3018202ec029867d0452009c0d081b30822302463981fb006210e44de41f78a4a01940bb81830d0e19f434081f706d617bc45186db081e2f9c60b8c19181e1a745cd4a6d86822b7a207c0c1081e29b40ff81fb1d0d103e3408687030605dc1b580c1017619f40d081a3081e08a4743869d17d230ac5cdc34109b22b7a536c43b02be014c03b80b10dc61ef43ca86e10fa21c4c3408687030605dc1b5858303c20b1c5e2869d14da2e6c5f984d90d692f1621d815f18ba13642f2851094db1a745cd834114da1ad25cdc077087619f456f8ee714db136461e48a38d021a1c032818302ee0dac21d800b02be030405d8bcd17ae2f245e88bcf0d3a07fc1a082291146068477345ef8d021a1c032818302ee07dc1b5843b0016057c03c85ef179a2f5c5e48bd1034e07fc1a08ee683ef10ec292800b0cfa07dc0798bcd1c16002c0af80c3018202ec02982291e8e28cc01381a116fe2f2c03a802d03f626f605889a78b061b742b987e10d923c820fbc43b0a4a057c0298077016217bc36d86e30f7a1e5436e87e10da601940c180c1017626f434e89a709b230ac1128f47045607dc5c749bd80ee030405d8c29044a3d1c11581f71719269e0af851090f31a7426c85108db7030c06080bb0cfa0fc42088027045226b22f7c43b0a4a057c029807701621b8c3de874f0dbe1f8c3b5871d00ca060c33e8de900ee10ec0af867d0ce617bc60b840f16a2317426c81218b722afc10d8b330802100c1838697024117be33e86730d3a0c145618331159a136426b85b70b6230645a985eb859e0b243e441d78cfa075c5f745e38b722afa292c06502ee060c052800b018219f406880d301962f245f78bf717f22fac5c08bf51e8e392c5f481d797e60c142dc84d9157d019605280650016057c06080bb00a62eb45d98bc300ee075c7d08525176a08a401381b3176207ec5d48bc704d6178c2c180d301963e8c5db45e38186188c31685730aea2f141dd83d70961160e71f81e28a4b019406180c10a4a01945d98263014a2f0c7d081d70016)))) (q (q (q (ReplayFast.packedGroup 6 0x1d3410c8295065914466f48c6e87eb3cc42c143779d0a30f20eac7f303a90c1e61e8c2b062e1a1c340868301ce03745f9836b05f32e3c129822f0e19071e34386830102089411480c70366071a0eac307025b136463740a1825e0be4050812d05020ddc631412d9786001c1bb8c63067a0cec163833f1e862fdc73c8c54814304b403b805301420fd412c8275050209ec0ea8c291f3630e4065802d045e3b0c04343f5860e0fd2200c22d01450fd605084d905f204bc0038e5d18ba0a0419e833b058e0cfc7a18bf31cf2313217cc2f906ee318c1408f1918a90dde1828c3104f61fcc63d42f9814238b414084d905f20c1e22485f685f331741408f191899028626c83051c1609ec05087f318dd071e06e82568143020413d8229004e19f4224841080cb110c005c27b0bed001e06080c30016001c065806516fe2f7472585f70db5019606180c10cfa071c0bc817b1dd60c1c2fb80a100ca318c6398c89060a178a032c0a1060e3bac0e381790cfa0be455f8ac300ca1a7461b406582be002c0328a471d3e0c1c0e3817702f2028406080c30bee163c37e87d10de62f1c1bac0f113650be60e3817b02ee188c31684b1038e05e406180a1060a0be462f40a18182030c03280070bee291c61a81c702f230a40bd8c310d3a05dc5da80f1060e02840af80530a2239c43c94307838e05ec0bb86230c5a12c40e380c31dd60c1c17c8c6e860f071c0bd81770c5a136429a817b18f6030c17cc0b50d99075e29c846483ab318c62f8b8d09b226f20e3c00701a603440328beb038e38dc5f641c7800e03440658b8117ea392c5f98065148e2fa45d48bf90b7219f45f781c7060a0dcc55f8bf107ea10a455841c7800e03440658b8117ea392c5f98065148e2fa45d48bf90b72034c5f5809f00163a7c5f781d7060a2fdc0c28baf01e2071c5f281b1048a3a6a0e3c0530062069435e821e800f019406180c10cfa001c6f481c70db5001e0058065148e3a7c0af80c30182014c0ea800702ee05e40bd8c011c7602c436f86e30fc61ef437d871d0ed61e540e3867d1bd219cc59a858f172e03c409b8305060e2d446318c5d0b72100c2008b3300220dd41bb869705f2086a2c7cbc70b1e319a59acc29135a30c443c8c348b1f03c41828136800f07540058065148e3a7c0af80c30182014c33e8007030e06146008ba91bd2163c61786fb0fc61b7c59a80b0985f04cc09a80f1060a2ef22c7c0c1018601940c38c010016291c74f815f00a61e1c2c780b0972f2ef45df82318462100a003c065148e2e5c5d480c10186300419c8267000e38dc6134b97975201940038e3b03aa002c5238e9f02be014c0588c2f1c6e060c19c800b00ca291c74f815f00a602c436f87e30ed6075433e8e731bd22e5c00780f108062efa5cbc00b172e0192739c065148e309a617c6df0fc61dac37d8e9f02be030c05a867d026a04cc0078c2f060a319c6f4840318b930be37187bd0f2a1b7c3f1876b185226b45f48c31186a0ff434e84130a1e147c2908c2d185e0f4422f431f8d3a0c7a730c67d185230c461a89c18d3a25da0eac00b00ca291c74f815f01860304029867d03aa05dc0bc817b1c5a30047058e3b01621b7c37187e30f7a1bec38e876b0e9e2ea46f48bc51cba0c1433981ad18e62d4c26b869d159a270419841ad860a19cc2dc84d909b608c4566821d043e0ffc5aa8699035939765e184d9177d2f1664484d907d90756032815f0186030433e81d5030e06146008bc51c7e37a40e38b359e5a0c1459a8e59978e10e45df4b3580a62cd271fca47038e1e1a600ce8f148e30a40e383fa978b07540c2800b00ca291c74f815f01860304029867d01621b7c3f186fb0e3a37a40e3858f178a04c400680f1043e3a845e34bc583aa163c37087d10de6061c282815f025e0c145e2458f8dc21f4437986dd0fc21c140c38065148e30a42c78be897f71f4437989b28f0f26b421c8c348bdf0fec60041d5801601945238e9f02be014c7058e3b0bde06240ea833904ce02c436e86e10fc21f4438286f30f0e2f0c5fd8bf68f0f01945238e0b001617bc0c481d50672099c71d8e9f02be19f426c8de91cee2efa0eac1d500c917be0328e3b148e382c0058e9f02be014c33e81831c5a0c1413280b10dbe1f8c37d871d175204c40068219043e08ac3c385ef19111e1e0058065148e3a7c0af805301621b8c3de874f000e02d406084d907da1a743c3832c9c77030c060867d0bee3ecc7dc43ed8cfa0fb2716c67d18c637a426c8c5c9c1726b426c8c30986f16e462e4c019852099c6334bc593662f125fdc18d1cc21f5a5cbca471d3e057c02980b10dc21f4437989b317752e2e34e8510949b123c26849c18b6216dc16549b380a6046a4cec0b501820aa23c3c33f05491b6e0328a4700161ade07985e798ae2f8a201c5b90805163e0058065148e2f3c0af8053030a2ed43eb8b35063206321fdc2650f0d0cbe16381ee835f38dc62a400780ca030c0608007035e30e40e38008835f001c06180c1035e37042fb8c48835f01945238007184609940058bd1060a2d3c74f815f01860304029867d0ce602c436f87e30df61c743b58de9187a08c40e38c490b722b3455f821f043a0ffc34c84db035b06bc0d682f98ba61f22118c265060a003c008813707f6087a003c0c3018217dc2f3800b00ca) (ReplayFast.packedGroup 6 0x1a0c1388307018e036c6e141a983520c140b580a100ee014c38784af177e03c43b6470f83521c3c18283f9126d2aa61a08a9c8e1f06a4132816b014201dc02980b10dbe1b843f187d10df61c74379870f0db612bc72f8bbe8e1f06a4132807702d6014c05886e10fa21bcc050844b13ae15e438749d780a6397c3c9470f8142112c0d4826500ee05ac02980b10dc21f4437983050356069c09687930e1e26f64cd85f0934f3b3c5e0499b80a615cc2c181ff04060292387c2750e1d1e4e2578bc6825b05ac03b812c8e1f112c18b80070c5e188c2fb84af0bd60bcc5e382cd10ed1c3605c80c505511b6e182826502d601dc2dc899a8d2f113c2bc45b18882113c64041a98cfa37a40b580a1000e19f42bb85b1035210e43c384af18de02047bc8e591b663be41668bf30d461a5c61e41a98b6209b40b580a100ee014c05886e10fa21bcc0d48a4707eb12bc72f8bb4835316c4136807702d6014c05886e10fa21bcc05082c90db606ac0d484af025a2efa0d4c0a102d609b403b805301621b843e886f30356136c0d441ab80a612bc72f8bb283530204136805301621b843e887130de61b743f0872b062e18bc3118673095e1274179811f03fe0fd4113822b053e29bc2ee858303ce06a41668b4703550fd637087d10e261b743f086c900a6009c0d081b303c607842b982cd1c3a2ec41de83f4823f014c726811f176d1b6e04080a1000e1a5e13785eb8d0a19f4340844b0a3a031c24e80e901ca151a164c26d00ee05ac60684af059116c60508577062e19f43178623186a31dc0408f79184216c41fc84af19020bcc5e38db314de03c416685b79e862fe22d8cc3501023de46108317039a05ac03b84af025a2f1a18dc6e10fa21c4c61a80811ef2308418b81cd000e014c18d826f03f6068c11481e100460b1c1668129178d15de22785770af309fc2fb4577889e05ac0d682cf095e002c6068c23176a135e0ff8331859a2e0a167c25f04d2303a164c12d176906b62278f26825b03c41668eaa814319f46f480a1025a322403b8c73035a034406980cb17ee310c5c98e8518c606bc61885b9060a0b241388db918a90b2656680d31886032c5c981af186231ec04f8c89183a069c10f871f0fa21c4c2f2809f00a618ac3118eb91592016c2c883d3155106be1378f46835b02840968c8918e610e40d68c63059230c42dc82cf183a06bc00442cf814204b464482c9186201dc09582cf188607fc4eb89991e4626ea167c00704e61a5c19d42c980ee001c02980811ef209e471e8c1d04520cf419d822b04d606840d982c7067e30240fd81e10e2e1c3c3cc87e10dca1cac058829f02c2310c7428bf6835b02840968c89087201dc029816b04da02c436f87e30df61c743b582c9148e06b461842c9814204b4644843900ee05ac029826d01621b7c3f1871d183a0b2461885b9060a069c10f42c9825a30740508c89087201dc0b5805304da02c437187bd0e9e136c5aa867309ae310c0ff85fd0bfe31ec64385b1016e03141e98461082615dc2bc8331159a0b3c16485b50f9115e621c80b10dbe1f8c3b585df0bca0ffc00885828aef17f403b816b04da0c0c0d585790aee1f222d8c007087e071a26bc0810dba1f84369812d00ee09bc7a38225173a2e4a1fac03100c10cb63a28c14860f020c21e80e9018d04b633e8de90259077e19c8c6683ab00b4045412d89b202847d9816d00ee31dc0ea812d1856077c62e827d04e60ddc36d41df8142136463b869d025a30ac182893a825f136460c869d060a2b342db85b116a6135c0b686730dc61ef43a785eb066104b60ea8259017a028426c8c771f6605b403b800700a609e47bc826f18ba306461e869d01a602c436f86e30fc61ef437d874f025a0cc416382cd1cba04a40758130825b02847d9807702da075412c805309b209bc61e80d301621b7c3f186b10dba1f8436480bd1ef230640ff8c7704f23174062812d16a6135c339812f060606ac2b985751b6a31d463483d300660eec03083710782004c63881df094a3aac72e41ab81621b843e887130b06079c0d582cf0bfa1f220eac12d0142136463b84d71f6605b403b800700a6075461582670e1a0c1c62e833d058e0ddc05886df0dc21b8c3f187d10f7a1c7437987130e9e0cb41fa437781a2034c1bb8bf2860f30ac182869d113a031c07483068e9b0d74626470d887e04b235ec0b90555075605084d918ee3ecc0b680770e1a075435e470d81a6032c61e8f47171d1b6e60c8c3d0d9b07fc4cc43f584ce001c60c86cd18ba0cf419d82c707e91b3660c81a704ce2d4c0b680770ce60c1434e8219043e0cc42e685b70bd51af602980811ef208a460c8027034206cc1358c05016207ec01889a687eb014c71981ff189a0d3461e41d5817e028426c8c771f6605b403b800700a63de41148c19004606840d9826b180a02c40fd86e10fa21c4c0f082c702520cf472e82cd18b9028633e8de903aa028403b805318e61af422186cd04b209d413f828104f6310c60e8c631862034c0d381ff02d60fd41fc8f3487eb110c02983f48d9b1fcc35ec1d518f51a5e1a68c54865b0b9c3eb8e5c83ab07541408e2d03aa13640b680a100ee19f46f4832c8a6b034c0658b88865b09ec13f827504b203140298c2b187a306406981ff034e17c42b981e30b061c4c28487d10e3e)) (q (ReplayFast.packedGroup 6 0x1f5e03b805301621b7c3f186fb00b204d208fc44d023e002c614411f823e265c22680f704be002c4d68c0d0fae0ef403b805301621b7c3f1876b089a048402c85f70be202dc4cd801188c20044729499782d605846438a848bb7104c230411f81ee306c6168c5f04d2020413d8229044a05ac0d0822b132d03de0908059000e19f461f80f7023e3124396843f0462308c2dc8972846309e40e3411f81ee0c5c0908c3f0bb6110c72f40f78242016403b8053187205ac07b8c4904da02c436f86e10dc61f8c3e887bd0df61c743b586f30f2a1cb408f8a470462308a08fcc39189205ac02c8c0f023e2e2c62140f7824230fc2218579024230fc2218c3902d62d3c02c807700a619f433982cf181e02c436f86e10fc61f4437d86f30e5a002c08f8c2314a603dc6214bed860a0b3452f472d8cfa1cb2196c1ff06592d4664284a5025a2f1a4ccc07700a602c436f87e30df601640008132932f01dc02980b10dc21f44389805903fe38bc0f082c70d69047e257811e9173069c4de47d780ee30340ff8f3113311d1661c8e7718911c3e4cb8263181d048602c80070cfa048452382710e8a10d471f85f71f661f5c0ef84390e1e03a406388c10bda22e23ebcfb300b2001c33e8b510bc51c3e33e8c7b18de1c3c28e4745824209c4003874502d6319c7428c5515091d160908271148e01dc095800700a61a1c3428bed1d0a0cec19e833f058e0b9c60085f706722ff413380b10dc21f4437987d701d21d140634bfd97d22ff45da4c0180ee014c7518e3b04ce02c437087d10de610fc3ebc0530fae2f025f6c12104e2291c02c8077000e014c73c85f7180202c437087d10de6275c5f68e2d1cf9275e62f81df01d20c1c4eb80c69c5b19f47164e7d8cfa30d46148c2d0d3a03a446080c69cf3112c2268ea31c760c7c2f18e778cfa0c1434e8ac29c77113421f8c809c5b0c1456188910d3a031c0748c8098a7113c2218c7a93af275c62e4bed84e2291c02c80070cfa178c1fa8b51860a22442f543f580a60fd22f1c67d186232246f483050bc631ca542c16b02da318a090c12100b22a14793833904e6001c19d834d0cfa314c6f480e9189a031c04088b90b72309a542c12104e6001c19d834d1d31228e003827306760d347428bec86eb3aa4058431b84c638ca090c67d0636048421a8f271ce5048618d8c5f00ee014c0908c63190e11040b08f27039a02c437084af0fa22ef4379837482430c6c62f80e916a2305c02c8077000e014c33e867302da228c79381cd03be02c436f87e30e3a1dac6f48c5d13ae031c1378c29034e04824ebc67d01023cdc45c48a386360c7e21f8c5e86370164003867d0c5e188c0b5831b086a0c7c28e8f270a3e37a425782f31cb21ad44518ef9059a2a12451c67d1902275c6d986ef17f21f84357431f8cfa0c7c7d988a319110c7e21a8f26863705ac03b80530636112c79381cd01621b843e886f303560c6c225816b00ee014c00380591e4e073405886dd0fc21c1433e851d0a3e14143178623025a269c6d984af05e62ebc35a8192863705ac03b80531c5a3c9c0e680b10dc61ef43ca80590cfa37a418d8e3b060a2afc18f8ac29c77001c71d8e7198f630c40748b809c7705ac02c8b8a863705ac03b805301621b7c3f186fb00b20c6c09ac305026938b60b5805900ee014c33e844d039a02c436e87e10d9210fc63d8c1b19021a745618305185a28cc6358c0681ef2afc07acac3026e16cc2dd869b01ee03d43e44c098fc61daa5c0c08104de031a206c08308192d4e06d80c69333014c05886dd0fc21b2403080030b0506a660681af170902865c681af1851016600380a10352016406480d101a6032c6438b4716a609cc742807d17ea1a8e22080c680b3028402c86a31c7609f478d80088d47016433e80a1000e302428e81a902561a1c3428c550d4603a45aa874580fa0562351c6850d0212742a340598cfa02840038c090a3a147c282812b1ce2176c7168e77170239e46d98de9095e3b7475b874500b224746e08e5901e21a8c4d982c70dde0cdc3f0833f0d5f1c140c940598bb601dc02980b10dba1b843f087d10d921c14379805904f21abc0ff899900ba3abc5da46af86ea2eda02cc00700b20cec19f86af03262d1a73cc0770cfa306c61f89a703fe37a40b48c6f0872266474e8c2c9cef38b405080070c5e188c139833b067a0d3425782ee9c5b39c42ed81a90cfa38b4739cde91e5939c660481a903be385c71d4e5f9c2e077a71dc0a10352302433e80070a3a147c64384af02c22ef407889b31c6f1bbc3f08e809c5b073405081a900ee014c2578bbd01e205a473a4c878cfa317c6d98bee98cf04ac0b08edd17de0b9c19e4c558cfa36cc7428c5e986f19f4617c0830821302622580a095972b2c2f28acc97e32fcc7a18bbe970309841358c0e83530284003867d0c5e188c18b81a90192034406980cb168e2cd41828b5300fa112c5aa8eeb170236cc5f98be7095e3c9c1798baf17f22e761668b978b72298a5c0c44b062e1414317862318de3b3c4d38c1b05e60b347938a630b7232025aac271018d2d4e33e8b911b662e025a3c67d17d636cc61f4b358cfa2b246d98be9035e2e02564cb91035e30b23b6cc35035e2e5236dc6fb0e3a1b6a0d4c67d1bd206a21c8c6cb0fc61d841c8470f810619f4208837b081a) (ReplayFast.packedGroup 6 0x4822dbc00f0d6d0c1e18f800f1146016445c8a4707f6031418f8a4711820ecc33e80bf000e04f401180eb086a18bc3118f6d058e0bb42db830703522f0461680791d5516de05c80c5001e03cc6dc82ab067e26642db85b917e116de2db8bc693332ed47a18be89183003c079800717ba2f8c1838c569173003c4518059018a02fc18f80070cfa073445c83b3027a008c07582291bd21d1421f81a8917310fc5ee48a3818a02fc00780f3000e19f422085b1088e2f74637813d0b72008c1148c2c8e8b10d400780f300a61d1403c80b10dc21f44379876d0b7230643c3c511177d1db60298bc70a2230823a2c435018a02fc02980af181a2ed403d82cd01623ab4788472b82de2f1c5df858f8b722ed2288c2cd02310cb65fc814117290c7e13a8231889a17da0d5c2691819048603f813d01f6048406341a9801e03440658bf5172205045ee412181b603940ae40a1801e001c33e8bd7185201fc05040af801e001c33e8bdb18560286759813c80b305bc0b98bc307662f7a007c0070cfa016400780c901a602840578535187e01f4725837701ee0ce40048c0f087e08c461185b9139a016c101812115e503de1408f0c815f028400780d11145028600780d301a2016407b80a1015e2d1c3a28c42815f016407b80af000e06a4138831f13ad06a60508059001e034c06580f7035619f40578b8d03be305c7258c5d0b72273405080f703be016400780d3019606ac5c68e4b18ba16e433e805b04062bcc1e98c64815f02bc050c059001e034c06580f70356034433e80a10a6a2d1c61c8c49184601f46218f790d3a303c4e8800f01a6016433e805b0406048457a40a180b2003c06580f701a219f43b68b35014206a452389c1186106a600780cb0352034459a80f70eda001c02c80d30356032433e832d1ce21a7446080c704de274400780590cfa016c1018af507a630ca196c059001e034c06580f7087e06ae33e8c3f18be32045648305157e16e4288412187a6311a07bc12108863c9c00780d3000e03dc0578c388243003c06580d3187e317c56480af860a016433e8932801f0164090800f015e0cb419c800905923be40ff81aa865b02bc00784351c2d071e61e8437188502be007812100b21a1c33e8681038e02bc7d982c9065a163c1828abf158617b46448db306d62fe4372c3411531163e00780af0cfa39ca057c00f015e0a7e13f8b6e815f1cac37281c7001e02b405780530b1e3e6c60b8c6303fe12bc5de80f113661bbc37a87e10f7a1b2438a805d1d7200cc2b9829e8b1f1cac09080590d0e19f431786230d02163c3c347d7895e0bca3c3c7870cfa01640e383050dca30740ff89b68f0f003c3728ef303fe071c18280590cfa26da3b5c22f13d51cae0e3800f086a016433e862f0c46317c2bc8305183637a46378437134e3b3c16682f314bd1b9600784350af2048461c8c3f001e0164343867d0c5e188c340872d086e310c2c7cdb3095e0dac17981e58d6a07920e3c00f02420164343867d0c5e188c34081c71f660b2419683f508721e1c0408f7915c636cc1b5891d1bd212bc1798c5d0aef0d040f243f58d0e19f434081df186a32240408f791b6630841b58bf903fe0d044df432d801e19f464084390a210b266e08c48838f003c09a8c29135a10dc2bb8c30826b10d400540f7987e308c13d81c6801f048402c80f7001e04d419c8009065a06ae33e89d10bbe2732008cc2d04f2004209ac00f0502001c19e80f7026a096c0d587f3058e01dc60d82e7178203c40b48eaa835703dc09a825b000e003c140833d058e01dc02981ff1c661c5c3cc86e5016205b462985f6826b03dc00782811e160046003833d058e0cec19f8053185a02047bc8e3d0452306c11581a103fe0974749400f81ee048402c807700a619f44cb8011148e149405886df0fc61bec3b581ab059204d40ef8de918ba100c0078132826b265c09a42c98356265c03b805301ee04840088a470a4a02c437187bd0f2a1b843e886f3185230d402c83f51716178a0d5c99700ee014c07b81210022291c29280b10dbe1f8c37d81ab0592047e08f8c5e8593016409ac077026906ae5238c2d023f110c2bc4011932e03dc02c807700a619f408f81cd01621b7c37087e30fa21bec3b58713002206ac62f8c1703be37a40ff8c5d1d72100c2b98373053f36d462d41ab80b2073433e8305157e3bac0d58efb184106ae4cb807700b20c1409b80eb0cfa2b0c003805303fe38cc75c82c70bca04a42c74011932e01dc029811f039a02c437187bd0f2a1b7c3f1876b0dba1f8436480f702420164003867d0356317c18f8c17185237a40e381ff18ba02dc0088db518b600cc1b9806107fa0ef41e0841318c2117c24e851f0a1a318a008c0b10dbe1f8c3b5862b0c4615cc2c8858307a600420d5c99700ee014c08f81cd01621b8c3de87950dc21f443798059053e30840d587d6853f265c03b8053023e073407b80590cfa07fc39582c9053e15cc45c85e513a122e607b81ff00ee014c05886dd0fc21b244cc8db500c231b41e08b508593047c07b812100b2001c343867d0d020a0c61a8e790592178c34e88c1018e039c1b58a6d17d11cae33e8c2d19023b3414fc08101621b743f0872b06ea160c16381a10d6a089c115829e8faf2e2c60e411f932e048403b844d023e3e5c3eb88b9182d))) (q (q (ReplayFast.packedGroup 6 0x10d403c8e7f0162071c5d741e780160294003827d067a0b740078bd4814b002c3178623014a03e41d98535039b1e9c7c8834d05dd03e606980d10016003c4108bc8814b002c003867d0c5e188c052825906760cf419f82c701f201fc1d9813d1daa0bbc01180eb069a08a4387899881f3002c00382590676003c5e6825d15262f42052c0a50016003c07980f90bc20ce207cc0a5086a385c00540a5814a002c07c8279039a01e403d8c2a839b003c07980a10016029407c827905020cc419c805301621b743f086c90d6e16e43668c1881f319f403f8007027a03ac01183b30016014c19d833d1daa08a419f82c7133201e405886dd0dc21f843e887050de6063408c8bae814b02840058317001e2f445ed8bcd014a10d421c8e5e814b07fc0078bdb00f6002c003805301623a7437085b7179e1f4414087131b460cf2050c00b001e001c317862304e60cec19e834d1e960bba005c00f000e014c33e830700162f5c7a8807f076604f429a8023004a03ac07c8c5d0822031421a8449087a111c05082290bde318c03c8171014a02c207cc00f00163d445eb867d00fe001c09e80eb00460c1c29a80f300f603e460b8a47185214942dc81df04fe0a7c0e681710d2e318a0e6c0530162071e02986e10fa21bcc197811881f3003c0058f5101f205c40b18c8718c503e6183800b1872003c7a88bd70cfa01fc003813d01f62e8c29a8ed70d921f8437780eb1365002e33e8de90015029602986e10fa21bcc08d8bc0805711242bc400b801e03cc005802b148e16dc1d9872b001600ac52385b70cfa01fc003813d01d60c1c29a83b3001e03cc19883fb00a61a1c34080f907da2efc6158079014a02c47d985ed18de31cc6d9836b123a0d044a440f9801600ac52385b70cfa01fc003813d01d60c1c29a83b3001e03cc19883fb00a61a1c340807b01f202c421b843907f232246408db306d62fe41a0894281f3003c0798a470da102965fd86e08057002c183800f0cfa073401583b3038e0c1c00581cd005614d41d980a509ae1cb2052c00b039a0c1c015807f076614d433e8007027a008c07580a50c5e188c179800f01e603e410781e7059210dc21c83f907ea32020f3cf29045601ec33e807f000e04f407585350766014c05886dd0dc21f843e886d30d921bcc3b6832d03ce3e4c0438b8500ba090c78a41e780f6014c05886e10fa21c4c36e87e10da608ac00780f303fe38bc2ee86b50b06079c1fb800303460b340458bb104862df2196c053176e144460740f98cfa01fc003813d01f603ac01283b3114626b4196402b801e2f8c2db8bd117b62f3403d8439005605bc02c84af175900ae0ff80d3001e03cc02980b10dba1f84364802b175a0b342ee8374805707fc069800f005603e476b8b9880570204007805318d601745e5802b006606cc014837917b11b9e1a0818c8da31b843e886f31366163e2c78bc6866330f461185b91891029606282290e89002e2268579089a0c1c007867d00160ecc05281c782de05cc0b28059175e36cc4d340a5860e1134005807f0766001c29a867d027a03ec2fb827b01d60b3c02981c7014a30345d98c1900f2046c37786f50fc21ef436486e3066202c2052c44d014a17c22bac98f131a0c744cf40a5889a19f400381c7060e002c03f83b30a6a04f407d85f704f603ac16780530ae602940ff86e71d7201e40d3871713361e6436886f70f0e0cc6317862305e60c1c00780f30d0e19f434083f90aea07946d9836a814b0c1c7268bb7014a080c5c141c7860e113400585350bee09ec1678053038e303c6068f93183a01e42f88ef30b0202c460f86dd041639ea0e3c307089a002c03f83b3000e14d433e813d0bee09ec07582cf038e07fc37385f10e2a0cc45df4715834e01e4029857313363ae421b871717861e641668a04838f0c1c61e8e4d176e071c03d8eaa8dcf0cc45da400b859e003c5e88bdb179a034c0ff800b095e2eb40b783308017003c0058bcf034e01ec5e880d300b22f7c0fb89bc89ab13543e444d79832135c5df453581a2034c73285348d6f19f403f8007027a03ec6118b9f1dae3032292cf970a4a308a2bac1a918362e9c76b8c3e863f110c5ee4307801e03cc003867d063e0c1c5eb81df00fe04f401285750b723174208843d18bd15d618380a104de30a2183c31f000e0c1c2ba8a4704e2048446045758cfa37a418f81cd060e003c079800700a619f435b807f076604f4090802501d603ec13788b9135a26fc2dc8c19177e2e940d3849d059a00bc638811d0dde1bd43f087bd0dce1c5408781e9090215cc2ba8c6907760f3463a49bf876630ac5da816f114526b60298bc7175630d4610816f059a00bc0d3849d0eda321437786f50fc21ef43738715021e07a471984810ae6080c63683bb079a322a45cc26f0cfa01fc003813d01d60ecc00780f300a6016419688a3135a30645df81a7059a046437a87bd0e2a17740f448a38cfa01fc003813d01d60ecc00780f300a601ec21c85b9181a2ed416681190dea1ef437180b101a2032c5f48141170d0cb600780590cfa01fc003813d01d60ecc0298c3519121db403c8fb30dea1ef4371832d01611ade00780f3000e014c5f18bcd17b616dc03d8439010228cc0d7826f0bd62f2c5bf8059034607ec06585dd0b050cb606880cb0659048634386850cfa) (ReplayFast.packedGroup 6 0x5ec3178623035a0bcc19780b503ce04640d5c3d5035606a6343868502b104660f380b50c56188c109803f060e16446168305023218ac31185910d061a146108bc719160b34530832d085a165c1e78a58831318bc31181ad05e60cbc00480c1017618ac0c481a9035e08a40138231025e0c7c2c88db0825f001c33e8b6516ba2dec6db8b77059a04ba118c62b0c4601c418f8591046106a60d48305053e0fd20d4cc35181a2ed416681a8835b0cbc00480b502ee06140d68ecb07b10fd633e8a6314be0fb62dc8bc487b3001c343868516f636dc5bb8e7716ce0dde0d78158835b00240c2832f018202ec03881ad185a31ec1bac4d91cee3202197cba90011084e3428683085e30b41828213065b19f45318a5f07ee296a173c305172d079e0038b67060a079a0d6c1ad04510026004808104de0c0c173807084631a0c342842f1782320411882cd183508c611885dd1db10c7e0708019060f0f64035430381d20c0621f80c685cf0024040826f0452006407080c7076201aa118c67d15062a3c1fb8a76842f0c0c34c87c8838f03a435141ad81c2027600c8066801f3b0c04540098012003c4cb8120801f003c5eb81ad00b1003e0d68a8480133a7c003800f013a04840e38009022f2db407080f9800e045c5b640098c5e188c1798009060a03e460c8bbf18ee015c0d380f1059a299c53185e91f5a07a207cc3050c5e188c17980090cfa085c07c8231157e163c2dc82cd184108c618281e7042e19f4118851d093a0b9c6108bb30db6015407887e30de2046a173c0e1060a1a143408057059a2f1c2c78e5917761b6c53787e3153a1b7c1ae80b10a8e2ebc1ea80cd00d600fc5be40f9889603e214fc2310bc6079473b835d18b108c626c8e5d059a307210bc30510ea298c2c780f11f19084e60d82cd1781079e0038b6516ba2e745bd41c7813a04843178623001e0bcc00480070cfa2d9c6148c2b181a2ed461a80e1059a10e40d4812d185a36cc1ea8be9019a2e1c0d5c03f00d506a633e8c311c1604be34e8a86813b3d5c04e8bdc815f1a6c18084d4813b3d5c13a862f0c46003c17986850cfa1a04341809d089a02bc2f5851d00fa127421785470316321c33e830510ee22744488897111e0c841fb874d111502be7ab82750c5e188c17986850d06028407080c700fa10bc62f867d060a21dc4488897111e39741fb82cd18310286317862305e6001c33e8b6516ba2db46db8bec813b3d5c13a862f0c460bcc00386850cfa1a0c5b38c29185630345da80e1059a1134063807d110621f421783f710f5003e3428681001e028409080f501c212bc04e80af094a067c765853c813b003c050812101ea0384004809d022f3b2c62f409d895e048474f81a9022e30645f98ae300ae3ecc73b8c6f025e0f54058809d019a2e3a08bc305095e045c33e84390b72224c55f84d90db62fdc3f186df016203345c989a707aa02720d4c0e11d963202057c62f0c4602ba090c5e7058504662dc8aca81f310fc6378c7b09b239e207ac0070cfa2db45b88b7b060a16e455f84af1b6d02be1ae82eb015e04a2079cebf1b9102be00b8dc881573d5c03840a58e3a1bec26c80070cfa19cc5b28b6d168a069c18280f5043d02867ab8bdd1e4e3d5c0078c5f18de314c182867d09b224ca038c00716e5004637187bd0f2a00442578c30802330ac61a843900222f3a007cc2b001e01c45e7409d807e36f2038c4af18621364730402b808a01c2008c8791851003e7ab8c2c801700fc7354009801209941318c16801306ac6144007800e002c008800f04fa0cec19e833f058e0b9c004802b1d0a3b740528447024100ae004800f0056002a004c00b001e001c13e833d05ba0cec52386870d020274050836f02823a2c00480a31cc63b6a004c00f001602840048007013a01fc13e833b0d021a1c19e82dd06de0664063844f05ce00445db81711885028604e800b001e001c13e833d05ce0b1c19d833f148e3a1409080af014a113c19c409d8016003c003827d067a0b9c52380111d4a1a5c2db400f8cfa37a400580070cfa027403f813d00463a4433e809d00fe001c09e801700460ecc050800b001e03cc0558339066202bc0a08e8b0146074c76d40af8022003c0798e390b723752055c00b000e0ecc140833b067a3b5419f82c71e36029633e807f000e04f407583b3002202947a1817117ed02965d78167178502760508011013a02ac005800f000e014c5e68bd103fe02940408e3d04f208a4115833b067a068472840a5801e002c2db8281063e17da015c02b00110046775800b001e03cc003867d014a291c13e833b067a0cfc16382e7002206a41bb80f900fe04f429a80eb1d0a3d5c4cc85b90671004600580a5000e09f419e82e705ba0cec52386870d0202bc08c807f038e00241b7819901ee30fc12d8010838f19f408c807f000e04f4075800b10a20cf4163833b067e003c07986870d0a3a144cc815d04ce085c1098339126623c47ab80991e4a24c208cc2310b6d02be00580a5000e09f419e82dd0676014c343867d0d02079c03f813d01d6071c1b78199018e10d408c80b100f201ec05741198016001c13e833d058e014c37087d10de60464005800704fa0cf416e800f1e99071e33e807f000e04f40758023001609f419e82e7058e0cec19f8a4700a63a1409089990172)) (q (ReplayFast.packedGroup 6 0x2840088b65181a03d614f828f03cd02860ca812c80230024052812d00d204d421c862f0c46004405082f3046204ba050c12d0872004406c807d014a002414180c7014203d4147829e8143001c5b3843f053d004602b8009025a01a405282cf02d601dc05081e7170e033c00880b0826b001c343867d0d062dec61a8f751912057c26c824f181608b44f54069800e2da46118069053d04b60528009059e1a1c31786230d020dac09a812d183230f463b8bf300ae0d0406a819118e606141798bbf1e760b342ef8a72825b04d406080bb0d021a1c004836b014a18bc31182130a0a0614179812d044a086412182c917ce2d2c5f58bf9175e2f9416681f91362085a164c22b0c5e188c17981e509b60b3c0b580770ce60b241a080d51e760fe417385b50b5e0c7c5a68bb30596085a18fcf3b00ae38bc2ef81f914e60b345d842e79842302c02b81f91c5d0b26317862305e6079426d8c0f169e3124726821714de369416485df14cd0b2618e809914f5085e0f284db0ce6085c79d412d8c5e188c17986810d0e0dac16782c9025a2f9c5f48bf9175e0b34173412d83ca05ac03b834101aa3cec1fc858f00aa02c437187bd0e9e0c7c2dc812d18190c7e0b58c21186a0b3419142c98662294c7bf42138012029418f8c490426310a0d4c67d15320fb454e413580120294167816b00ee001c33e813516e2306461e8c7717e6015c1a080d50592064463981a9010a0fd428e83770e161ef43718dc501610fd621a83fa8323001c5b88bf302d601dc34386851f6602c436e87e10e0a3afc0ac819101ae14846378dcf18e10b2661e8bf3068231dc340868706d630ac1828a9d0bbe2a8209ac009014a04d4164831f03520fd4003800b16c1085e2da85af14ae085c53943f5859e05ac03b867d068203541fa8c211df2104428e83770e161ef437180b100aa12bc5d944118882306a1fac0d5068205ac03b867d00ae0fd421c80b10dba1f8438283fb06ee14721fdc0570102031422082250456090c71781f9180d0fd602b80d5068205ac33e85b10a3a0ddc38487d10de61e4c078851086ef147c0c8431f8d021a1c004836b014a06a400580070cfa2dec5b08db716ee0d0434e8ade85930b3c6078beb059231241098c4307ea2e24066812d095e2eda10cc0810d0e1a0c7448224842719f426c89c0826b1a04343800906d602941418135063e06b40d4807d01ae112c06341ad800e2dec5b38b610b720c1455441358c5e188c1988a5318922b3454e869d14de1f5c62140a5826a029413d8de6826b1a0c3438009014a020413d8225045206cc12b813501b2086209ac009014a09ec6f386830d0e020413d8225045206cc12b822b026a0b3c0b58077035a084c06b8219889a031a109c00716ca2d847748f0900ae0d0471741ad800e2da406b80c7088630fa052cba90149028600481ad03ce02840348212835b1a1c34182530c5e188c17980070cfa2d9c6118c0d18622ed426c82cd035a2782052c009059e05ac03b8007014a2dc460c8c2b00ae069c1828377046230ac61e86870cfa1a0c1298b8f045e033c4f5821913de1c743f186df01621424789437798560c140038b71187a1a1c342867d0d020dac5f9834101f2035c01f8297089e147408c8e550a8d0be62cb8df6852f19f454c8aa1000e2dc4342868118e6141c54d81190a8103e66158c3d0d0e1a0c17c40a5801219f407c83771b660fec03481e704620292147c03f01ce3952052c3050cfa36cc00482cf02d601dc0038b65014236dc5bb8057034e10dc05287e30dbe1c443a580b1051e079454c82c7052e38ca147c30502d601dc33e833f06460b1c09480eb026e1bfc3de872104320a3c4db41e7860a0024167816b00ee1a1c33e868304a610440f3822f019e27ac42489ed09b20fe460e80b1034e3df2208c0070cfa36dc3b58b5880d30c14073867d1b66001c34386830c5a2da462184d91122057c1278bff13d608cc5c4803f013605240348daf1ba238545d08c3b1882120455a43fb800e03cc5b3437781f2110c00482cf02d601dc343867d0d020dac1bb8c0d181e2f9c182834101aa221c54e8a9907f213640588c1d0dba14743f0851f0d5d0dde340868700120dac167831f03520ddc18283fb0016001c33e8b611dd20d0454e8a9907f204b42578b5c87f700240d483f5800e002c5b44377800e002c5b3432f8dc602c218fc6810d0e00241b58307001606a2183c0070cfa2d9c5b48b611b6e0c1437240f99836002403880f9046219f434386850d06094c2178c2d060a30fc5c8822f13da27ac1fb89e8853f084c118c03f1b91084e343867d0d06094c616830503ce30fc63d822f09b227aa0f3c6870d06094c33e8b89172613644f581ad9db6057e0218dc881f3002403882cf0d0a19f434081a901ae00fc07c844f0a3a151c08cc4c500d103e602b816b00ee30b418281a702321b7c3f1871d043208ac07c4119987e2fd463d80d51f3d03e601f80d700fa1a14341809b1d820f3c2164009800e188c3168009017603040af80f917ae2f6c5af8bcd00f6015c1348ba902422f8c51981af044a08a421c8bcb16fe08ac00c80370232003c0668bdd14d62f242828177031337442584119800e2d7c20a8bd91b5e2f7207cc119001202d407c41198232001c7828b70823300243438685031205ec1bb80090312) (q (ReplayFast.packedGroup 6 0x16ec0578b76822f01945b640f380ca2dc2052c009076618bc31182f30d021a1c02c836b05ed019603280a51dbd019607d8f611c49016602c8009076601fc33e862f0c4601940ba813d00463db4176835d0b49019603281168157095406d82aa80cb03cc02c8271148e00240038b7116ce02ac5bd807100ca2ddc34e85b91311019603f8181038d0166004807f0cfa01640ba813d0046183c33e800900fe01640ba813d002e03941d9862f0c460bcc003806500ce2db2032c67d00fe05d409e801701ca050409582d507660194090c067023d027604e81e480d301a45dd411f800e2daa032c0e506ba019c0f280070d0a1a0c5b28b7116ba2d9c16683f70b7201945bd8f57085d016602c8117800e03cc5b640f9984e16e462c405980120ecc317862305e60164079cded014b010434386851ec502761fb806480d30b3460a406580d229a202cc12b05aa0ecc03f80070cfa2d945b88b6116ba015c134807b02ca0b340558b7b087216e45b38f29146606bc137822904562d8c5ac8023019a00dc0078e2507ee0604543869d16ed00260048a4700b201940904059813a016400380f316d9027604e805901be388204ec0590012291c03280070cfa2dec04e812e814305dc06340598012001c02c80a116da047c07c80e31d82077c61c800716da0fac05240f998be0286340868700b20dac0048a47000e02845b88c3d17e630ac07c8341060a00fc06b8aa1153a0a5c34b85df18ed028600480590d021a1c1b580a1022e038c0d5411780120164340868706d6028452381171d7e04b403386850cfa1a0405a80b90a3a151c262806c825b30b41ba830518862fdc1a081a8822f019400440a1948e001c5b483070d2e06b202cc0a10012001c02c8b6c814302840038b7100b20022050c009148e3a7c050805902d6291c2f7800716f62d9c5b084390b720c1444986db0fc61b7c05880c9019a2d640038a4716ce0c142dc8271159616243158683055209142b540a1814200241388f1a8143001c0508116823702c437187bd0f2a1432050c009014201641ec40a180123d5c02c807080cb11342bc40598d0e00440708271148e1a0c1548e4904a900460218dec8013004403280090cfa3d02004c06500222f6c03d800917ae2f34167805917a2001c5af86870d06057c09a8bcb179e093c0fc822d0ae901665eb805917a2015c5ef81f7000e2d7c19f815f179607e4109800b16fd01960088bcd00ae2f6c03d800917ae0b3c5e882c30d0e1a041b58bc902ca0d0406a80a1023604845f1808108722f740328e2f0456177411381a10b05046e5eb8bcd058618bc311811b07f21f5c2bb411b81aa05945ee806502350286004801117ae2f341678bd1179203540b28bdf03ee001c5af8bdd00ca046c0908be3010202842ff8be08237015c22185f70be209ec2b9840e80cb001c5af80e303f208045e5885317c10046004801118ba01940c58c87182e318c26c8c39000e2db40af8c0303f204d461c8c030d0e19f43418c29049e08b44ca40658022002462e807717de05840328f2d023630e45f780d5182e015c12e80b10dbe1f8c38e81df000e2db462f80e307d604b40358c29002a0282096c25d000e2db40d385b9043608b41178c031cda2e3208dc1df187202962ff8c648143038c343868307d6214c0358019007e095c1134065989630e45f78c1704ba001c5b680650142038c1ea80a501ea300c0d1844f02c2015c2f88573095e078c5de871701e21e6437b811a81eb010c03540a5800e2db40fc806b0086300a050c44f0d021a1c1b5872f0d0a19f431786230d0214742a384c709420bcc17e406597de0584340868706d601dc631843709b2317c03284431872035402b825d01621b843e887131852028412e805705323cca050cc29000e2db40718c3904ba015c343867d0d062a6456e821513e238bc127820110a6319204ecdb300e101a6196831d14f5004609680110cfa36cc0798070802304b40528009000e00445b88c7718e61a7409a800716e2057c0504011813a04b40528009000e0644034801101ea2ddc09ac0df0102057c09a806681eb10e4167816b0c5e188c26c869d03ca0bcc0bb80f300ee001c07a80d9033e052428f8b5b0a1e03bc3cd81330ea61c0a07ac67d117e086478780b70162067c371851f0f7a1e542874011801202940968069013a0644097801101ea30c2008c009014a04b404e81910c5e188c26c8e7703ca3034008817705e504be0038b671b6e39dc5bb4069825e01a20c8c2cf02d6001c317862316f631246108c8901be015c7d984d903ca057c16382f3181605dc0d181f9033e078428f87170f321e5c286409d825a029400482cf02d601dc003833f013a2dc460c8c3d18e6057c02b8fb3180a07e410989c28143301461e86870d0630ac127830505a10276004812d014a001c33e80a10322079c5b28c1d09b21a7445f800b0139079e0c8812f00ae027411880071b6e2ddc34e867d13a23c1c784409d887204bc04082cf02d601dc3438683043202dc0f3815f04ae02741134213846e033c71741e7800e36dc5bb8f0f01621b8c3de879517150646097833f059e05ac03b800716f632240af8fb30322002c5ca41919816033c11b82e6825f02040038b6901be057c0978135803200fc32f8226825f001c0338b6881430024096800700d2) (ReplayFast.packedGroup 6 0x175c34a478b86461b14304478781ba026a3c1c2b109aa0af23bfc40f06591dde279846f09251dd62368f3e8ebf17243af477388de125a3b7c31d06191db632b82ec892b11b424a476b8742126229ec6ab0a791da619183fb0b491d9e318856b0ad201441be83ac8ecb11b42494761874a15ba3afc5df0b5d1d760ce83688ea70f643b84751874237ca3a7c55300511d3628384e08e97173c20d47498226125a37cc5530df11d16237828e8e8311d4161473f897e150239cc19b032e031a39bc29504751cbe1fd83228e5b0cc43088e008e571f941598ef1061d1ca67b4865a8e430acc18742238366088a38fcf550f691c767b48e008e2f11ac271471584f23caa389c07b087213aa388c01703a51c3e2068c2f06f6370a045c0cf082a00e4045400f819e105401c800e8e1713f40ae45198a3211d414745458bb210c229fc5450d1614fa381c0e10dff01146dd46fb82fa04a237cc55100511bd623a84f10a260a3a379c2a9018a1182377c3e900dd1bae05a82a88dcb03a415443858a021a521c1c385070618da371c37f07591b860a786e106b70d8c1ad86948dc3053429682ab055a031404c84628dbf10fc1dd46dd822a14040ac462188da1242123c2470c411b6e01f82450136140c0ab831305591b5607482aa8da314bc0cf435986b21a52366c05f0d73274c04446b784ea0a9235ac2671d791ac627f86948d5f0c140b58130838f09cc0c381c68d47061c34f46a1898211b470a40f7830603da34fc2811b991a6e27686d68d3300b402e469785660c221f2c3e500d91a4e36483e304a1092e21f845e8493092c124869486a30d4417f45f98b0217e233fc3790759029e053810c8ce713ac74046618902043a32fc2810bf1197677e8f8b026517062e0871e8c4310ac04d460f8306399a128c16901e23bf2126c2510d2209322f7ce5b05a917b606e8429013517ae74a8efc8bcf0cc426d834486ff0dfc1be86368bc7389c2ba45e1865a128429145c581ce117a2e1c40b0659170677082e685e3195c17940af81de02ba174c2e90c520bc2007c075001d160e02b85828b7f19d4768458587021612057c265015d16f603c87ce880701ec20145bb8cea366a0eac07503a9029e33d80a68b6f19ec78b4007800e36da2dac04d03a5167633a859c8b6719d4704406180a6018202ec05300b9018e029806280bf014c02f45b18cee17122d7c6770b81169633b85c28b1f19dc2df45798cee16f2270c67909c1137633c84dc826301dc098408b80ea022a10dc079043504ce03b8132810f01d404343ff80f60ffa0f4c05703d1047602a811c87fb01ec1fe408980ea0222160c63d05810afe31e82be858b18f416244878c76121a242c63b09090af631e82bc8aef18e432e45758cea1a7a184c67b0611138e33c84e289bf19e426f430f8cf60c3a186c67b06190c2e33d830a8a6b18e433044838c76120a292c6750d41087603c821c8a231f643d6450f8fb21cfa194c7e9065113be3f4877289db1f4437544eb8fc22e6a274c7e10ed1136e3af875c89af1d7c3a444d58ebe1ce2250c7a50f4510463d2878a881f1e943bf440b8f4a1dda1fdc7c70f6d0fe63e387ae87eb1f1c3ba43ed8f8e1d9a1ecc7f50f610dde3fa87a886eb1d4c3b2436d8f7a1e0a1b2c7bd0e150c1e3f1830686831f8c3b043318fe219fa196c7ef0cfd0ca63f3867e86471fb433f431f8fd619fa18dc7cd0c41004e35c8012860f1ac4009415581a2014c0aa42e780ae0c6a16ac0f100aa393a168c63d1e5d06f632781bc859f02046fc42cb81ce36fa04dc07d01350b26041840a8453020411442238102088a112c0810449089e0408226858719f4275429f8cfa13b214bc67d09dd0a3e33e84e880cb0fc403242838102183a118c0071dfd087e0218dbc8433038c4294217808a371a109c00716f507de0038b7683cf001c5ba41e5800e2dc20f1c00716d107860038b6683bf001c5b241cd800e2d8a0d7c00716c106b60038b5c8357001c5ad41a9800e2d620d0c00716bd06460038b6c8313001c5bc4155945a01720a9c1771ccd04f639b81378f8e1ca209ac4a5092104be215852c825b175434a411782aa1a4c0a940f98992374a057c07902d60c14057813081e701dc09b80af815e087a058c51d08ea13ba057c7410dfd02963cc875080d30db4346836480cb0024317862300ca0ecc0e6406580ca00240058068813b1d4c3b740698d0e1a14742815880cb047c0048273069a0ca419d40598fc21be2004c0a5189a00240528c4a801300241d980a500ca05d4095862f0c460bb416a8059148e19f403f813d004607bc13f80f880b30024095862f0c460ecc05282ed05aa1a0402c868706ce0194057867d00fe05d409e801702821a14341862d00d202742178db30311019600480a500ca047a01bc075019e08dc01b8086814b0164004807f000e19f40528175027a005c6e48b7116da02be03d813f02820ecc003867d16d22d747878b5916b6097c02a816f006a02bc04386d50fc61b7c0588b73086e36cc5bb40af800e08ac1178f2916cd02960048007022e002400380f300b2029452386810d0e0dac00480650766001c5b48ee916ba2d840b78341015e2d6c076800707662d7402a8f66815f001c5b38b69168a1a1c33e86730d06051407d8b5904a638941178f3d13e206044fa89e70b66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37641dd4701889a0eea2dec5891b3108d606180b9033d000e077813280030c14117800302620004006823480071c0474b87230db216f40018086846b096c11a488188ee0e2431b487f89ca37aa43bc26303d121be1d5804d0add219e18a81590e1603ec711485b8e72150a42bc3fb0f11212e23688438cae18da41dc6ab1bc120e6020806c8a8713f42a1481588ea1e54147461582f21f8a19cc5c90a0e205430e86150af2391c2ba428186720a042f948158a0e17243ac8814906b190432d48318a9e220a40ac50709b9170e2e18418901b17742a5857890130c542ec809904a517d61ca83a300510aa61b382850c05083631e89b681e7053c07980bf004208341cd85ab0775083632780f3855202f440680f30622053c05f807d0102175c2fa825304aa0a140e2820c8e33348c69885b91a75083605e801f03de08344638885107e232c0ee85dd1a75083644085770faa1f6c3cf871905a2216c433820d10610aa60a78593055220241cd88151067231c2cc883e90130aa440488158b42165441c480985522024327883e9013164c2d18599118e229c2fbc6a901f10aa6406814f017e02f405d82a90c9a0cf4404888511a20c942fb88ca901302fc05e85a11066210c192883b0bef17dc2ef8d6c8553203433d80f3062201f404082a90c7216842eb883b04aa20c42e481c5136d0aa60a785930736203433d80f3062201f40408885056a175c465825510de17240e2863d05512016326839b8d5219b2154c31f1bfa0af2079c39b100a22640a788770c8a23c415483171386191431c884b112e020403f87d50fa61cec19486790c3619dc6128bb917a60b4c13181a702d203c407942a98736053c43b884b11e202f4059801f106a0a440f782a919c234941668d588737202415a839b029e218c0418081100a215c43f89b3117a222c45888151195222e4658857135a13fc445899b062604b243fc39b100a215c40488b5119621fc46848838b5215a243fc63b056a2196192888a900b0c4c354814f017a02ec059833d05520d9a250c4c70cdd0e6e0a7880507361282408cd970a491286423887f0942211c04180811022140c27b88ab116e230c40ac21507ee354a18dc31b081e120a408c3130fbb01f400e801500fe04540ad44a1856a211c189807d00fe14040ad810b10ca3d243988ef111860854184832511890e6e40284a10a3e18e433d807d00fe0c4c280815b02160e6c19884d51e92201a1cdc501017e02cc041807d0b8e174c4088431073610ba250c883102a12dc0c587dd094214a24e8c503085d220e18986dc8fbb18e433d87dd065a3654441439b873611924e6c07d0102175c12944cb899612424e1c85d1069270615882be908f0c4c03e807f108d225e2e688969123072c158889105791dd627c8774937f18e419285ba910319143218880936f1cd416848af8faa1e7c168489189aa1f7c42e414f829e0bea435c64510c318e44304863817a02ec041833d001121867b4885d8b4215da423c4fd033a0562408c5cd115d053e47880bd0166020c03e80150102007c354806703de0c4c36e835d069e0674004880910222174418814f03a6211c448886b042a26dc34a850309ee218443183f7199a08dc6a649b7817e02cc04085d508c60a446a74891810226da0a7c34f06ba0c4c04085d7029d204604183130dba0d3c004835d0d5201f403f88110a0226cc34a815b0216171c158863d057e13546fe88910cf20cc24dbc9b7137e0c1467e8c9303fe34324dfcd0719ba0b3467b48918b8e18f4448867b063d204603e801d002a020403f811502b61a3c28184f704a620641588811057a20040e58804902318f426a8679102220142e98330937b0fdc26e448588d612124d9c08300fe13cc4d946dd80fa007400a807f0dba045a4dbc07d010201fc6638ce9045e33aa4d9c46f052d26c6155824c935b18f4437499b8d52266a4d3c3230d8a18024cfc3fb0e8d1f163e283229337221419288d09333094c05e80b30555265e2a78636932b1cbc2c7498f86461b14302498d8cf60ca2445c67b1115228e26a88a291071734441493388ca10ba498c08300fe247623a829691e3007405d81288cdf193c33748c1817a02cc15448bf8d8a0c8a3bfc77f090522e633c832891471f7c2bb489d84ee06e40f8489384e23662447c04b0135222e2e682150fca3bc41844887837e070431b487d80f610dc275487b841634e243cc0db0482026a43ac6470a49214e0728179018d212621f84608dd31ba43e94821875e00a23fdc2951b551fd638f858e8fe3180c3f7c6c50fb508d611782348f9b03bc3e647ed809a045211ac0871f0e08d23f5c5b907fd1fa60b480f102611f9e250832c8cc300ec33047e3810209e406347e184fa07ba3ecc48109791a961e0848100be1a9408747d78856118a3e8c1051c451f3e02a8e748f9b05a42f586fd02611f2602880288f8f069411982348f7b155432a86368f6f096c0d2822d04351e5622287948eb310443fd878907f6177c2bc86130ae90ab606d809a854f0ab405b82a6849337f43ac414b86d2052c34a414f849e094c0af814f028209240d081e1060a06423d8c503013205723d7c27306791eb61b787a9838e151a3d3c6a90d291e9627c84908f47177c292479b892218c42b4479988de12423cbc63b06451e561c083ba8f27) (ReplayFast.packedGroup 6 0x160a5dcc0d9176f012c0ad4bb58bea15a25d9c2950c050a4e1d1856c850f0a4c143832e9763177459b45758bbe19242ba4baf888e0b22520c677065128fe2ef8295171128f62a7856c941728f42b749ff93fe174c2e58a0a93ff2c1c2e689fe947b1a3c06c4a39947228f452083f7147d03660ab815b01b2026a5d6c46b1b392eae2ef86009707006401383ac964319e433b8b2c895312a431b47a18a0e19043d08e008e5b19dc5c1471d8e5a135415e861b0c2e1c723fac7f50aed2c7633c8677163914963248524812f140c2ea801b012e0ea45a64aef964212ec5774a578b92295a56bc29104710b4e158864505a52b465688ad697530a341a14ad189762b425d3c97d12a612d44b64ba5974a12dc25d894a974b253425c8966926701f404180b3017e24ca548c6410c8a190c5484ba38a9617742c749c38bbe270a537c63914dd2e8605980bb033e1b725cfc55303852e760cf8158973718f46eb4b9982ae056c06c819e972f19e433b8b308e5b1f7c3964b4d969a10c25cac37b05912e4e2ef88c686730fdc19c4b7d8b922df24e1c9c31069284e2e485d1142528862e48a208ce3169c3384a038b92280a5c8c5d113c52e3e0cc836a8ffb1ff42924b8d83960af25c5c5530a9e1c8a5c4c7f10e852e1e2808b7788da2dda56fc5d515bd2e160db81d2970719d433c8b3296ff072c5b24b5f8c8a2d7a5b4c67916d128862e88a2096fb17445114b7b8ba223fa5bcc37b0811280e2e785d114052dde26184908aaf19542ab863696eb18e438e4b739a6607fc65a47298c721ca2310c4b30c41119e2338e0096e313cc2378051009a125a3c1c63d0f052dbe1908daa96db18f419446c38d8615da5b5c5031c252d9e26a8b6696d311ac3bf4b678c2e0af21bbc3770fa51d3e2b8856b07521d3a4cbc657132d1dfe31d877e917b22f46ca4b6585620af23c1c78306612d8e142824e96c3384432d4b5f8c7a1c725aec381088a0b2245ec2b111792d6e2a78b598ca618da090c35d02412d4621e8464969f19d42944b4d985e10f42194749804a30ba1d3c4ff074e1d223d3c3110f4d2d2e4658570968f008c0128229018a30ba57ac0c101862bd25a2c0250036045259ac5a30c010b0615882c095fb0e744624afb8d4e1a52533c3d90f7d1da632483210a491836073815889c71da4305860d0b4a215c27147698fca1da43c28a6695ef0e241bd8568838307040d9856a95eb08a40138c2e947f28f451f8a40914f16544538a9995321fe2579c4b709722bda571c59f0cb52b7e1ce883095bb039c2324a8f8cea2a3a521c7d50aed28fe51f8a4293370ca418f87d51bfa266c2bb435f8b4e0d7a565c7b30f821802453c647114d28fe19c8a3e959317945914ab588f218da3bcc46b0e2e1de42414aa98546095a390c7211c060b422f4c5dd164916c62a585e90b6116762ef859c873f115c1cf843295430ea454dc1d10add2a667aa874290eb179443a4a9382ea031a30fc61f061d2a3e19487d50e851da633b8768950f19d419487d510692a1633a8a838c822182397c75f0b921cba53bc2990f1529ce2a58914855709bc155471f8e3e1d7a395c67b0e5529be7b4853494ab19d433b8a5490cf13f4433400184be000236dc0db0db527be06a89ee94db037c0374a6b81a2063a34fc07d0d3d0c1e02b83068673177c19c47d781ba1f5a3acc5c90eb1214e139885294d300d404344038872100a2ddc6390b75132e27c84ca89cb060427249eb806a27aa462c503118920362e4880c8fcf0c842d946fb82021bea123c0dd048d075606581d48aff15fc3f344a18d4e1282533c61d09c521a62608620904701dc03c87208837113c13d80c6847708ec20d8822908b042c1624543833a150a20dc5c7108a19dc31e807b00ea0c8c1fa841a908b18f42e3807b00f2175445686770e5e1d7c459482f83160a141b7423b8476175c4228291105d08ee43485d7108a171c03d807500f208ec39383d90ebe21c2531c27103e929860d881f294bf18243f7853494b7113c52cc1870a3921de0d3887694af17445054a5394a62bf42ee8afe94a717942ef8afa8d3f035c34f4a33807e0fac7154a2d88de0b0a380c557005116062c08700859f06e416744e5888e13922f9c1011c8917c62f880c50be51f9e312862b0c6206ec13881f08b0711ac24141a38346160a096c503025914de1ac82fe8a531f9c29445338a6614da502c163140914de29b8694940b03543e749f582c627c60768efc93df08dc04349d38a02274a2f5c0ed0bd50c1e03c81a7060d27ae066808893d313b437e469b806a033434d49e78ad22786318849693af134427f89d388da125a4e1c7ef0c010d7e2a7856886b30d7c1ac42bf8aee384415f46e98dd21d0a2c1c1f90b051e9623687a49383228c4e04401880207824dbc06503c926b60fd8d169337185c15f48d18a9e15aa44cc8991949232e2d6854f0add1396272851c918f19042ba48c58bb2026421948c3863a381245ec7d50f3e0af234dc0890d36043a45bc0330722017a45ac3410d9522c632882f5073519b6327866c868f0a641a348ab83f207ec656466f8d5219ba291c6470a451e76327839a8a47148c3ce8d97114f17942ba47fd8686136c3fe489983f232ba3d8c3150f61225e27b8694911707fc0fd8d0a8b0709742c14885822a220e28084908e47)) (q (ReplayFast.packedGroup 6 0x3b4c4f54ccd9da602220b7c16f13e1331e25b897899731954179430f85660854187457b8c9615ea166cd3919ca0b346b547f58a9617742ca87f4996f083c5b14caf8cf636aa1c2c3150709324e64987648cf319e418f4cad8bae15aa64bc4ff074a124244cccad1132325a656ccad03fe07ec6894cad9a06081469546678d0e1a0c12781cc86a3199c1a84ca98d1e1a440ac4c2d807e30b21bdcc0306f60022652c77509f212fc649c04f09213246322885c9917113c70b4c898c7618f44874c878baa15c21c8c501092d01860198373082a0e44065806089c719dc2714c8589fe1262640c63b065131ee00d806a8fdf1fbc3044c778ba21e2a63ac5d710750b960fa81f105ca06ea639c02d010d31c6189815898df1b3c1b684bc98db00b402f4c6b816a030c2304b95887a2e52185c2b5061516fe33a85be98d31b1c2a346ef81c61bba633c5d70ad128a6353854683df153c51441b9837209dc0f74baf81d2395229dc2750d7a14ea2bfc57f112615ba1c4c389052e0b0c2b6837b175d2c7e3538b1e871318c4161829707122eba632c6350c5212c2631c8fd096e23e2099c50d02663a343c849bf8bca16544df42a9862e1f041544c498f460c5c6244a8f8c722a3a60cc5df18320dac1428b8895972b2c2bc4c6180a22a9a62fc6a7099e19aa4e4c5c90b9e272201ec373007a004a62ec1bb03e520b6040807d049a20b262dc02f01de03440998c2900bd31660b889f098af03bc0b081328d9b0f0420a86cc8d4b14840b38a6a86af00bc352434b86ae0d2c34a4c5598aa1d5a516c4f31459170e2e785c298ab0c9c629c2b30615313625b84668fdf1fbc2bb4c49850a0d9a623c5d713c215ba621c5a1052217445c449ef806a27ba58fc64f163d151604c85448a871aac2a14aa18bb22a823b0c5d50ec11a7e0c3869e94d3033453441a989e206a2421c4f71085308e2eb8c22988319d4566479989e61e620a5c31302951b8606e86e0987f0a8c15080c6963f131c3354041808201aa579c04f07592bb65798aed09762c7a58cc5c90b9e2c6261ec25704aa0a841144c3b8a0e16ca554c09115512e7603f807d173930e603e8083086130d603f8083052d30ce0928e1a986304941774c2d81ae026a067c551073215a2000c0cf0001146627b8518903b15c42b585510759203e40e84bb101d30ae742800898533a343654ae589ee2b92385c313033a1c2a5f9c187067514665f982970a320604063447388de11cc7114c2580da047a611c553039e15aa0e0c1c1045105d60ba8e22984305740ac80fb0fd9307e15c8e2295cb24c4600802886330c645724c1d9a3a33040fd8d488473085411c41a98a261d02051c1e3014606a2566c67b0cee2b32561c6790cf62b0a238c39908e2125a60dc20f0d2d2ad63298ab495c305e4570819e97db1a340ae4b9d816602ec5ce4aa781062a9a200c67d17d907360f18009080207325f6ca0d0e65210e09d8bec844b09bc112473388ea210a14fc6950e660562058c0b1053d306618b85ba982f01442b440a39c7a028c11781e0978f18cc0da8bc6981f05fc711471180461c4255bc15902ba01fc60280fb10a2013c0048aa786f600a2552caa5154e12e455b4aa5896e2a92543c639150d3036204855106f615ba605c2790451100671e8400980f16e410d4c05804e008c33e8e231cd2030c601cc3700112b3e13e81f0952b112c1dd4319959e0c6454a4c0189ee11f409d8c01175e0a5a600c4f717e60b0c164813b1bb104e609c82c294e31954506863694cb29945384bff81da058c3e74ad983961c82445cad91922222c67d4aa589762a925ccc1cb05a12b8605b80b5067528665708d7493ef27e425b89f6941b0adc5cc45ed809617b24fdc9fb143212d45064bfd81860eea5fac47517e52b6656c8bfc97330ae40144b3d8882117a594cd5f197207fc69f427f84fe07c2580cd571b020c146784af985fe047a54fcbf5173129c654f832514e12bbe09d829695c335e434e8d6695b308140fc8c9c94b732dc6ae81ff1a71147632b8479057218da249c5011b2600a4088849285e32c0457c8aee830b296c28e818505e12b5604c89d095a7195c31a82ea8e5718f43954ad195a22b5456c84b515c12b4656884b9096e2b4a580cb01165212d459e4af9897212dc57c4bfd9a4a222c6544bfb809e0452532c321063a29925fcc4fd15f52fde07e80ff0c6d2fae5f58d25040632a25fac17b02ad1516281854497e713dc14748af915e1d0a5ddc50717752fc6048815897df1ce4063809110cd2fb623e82c297d708041058c9c9533173c43048c79532231a5f4c2fb00d12f9e2ef8df697cb23e425c88f497c725ac25c89508b23194c2c84be18bbe240a5efc6750cee2c9a5eec321068520d62ef87f1106921d61908e2710e92f6e28084928e03194c31b85558aaa1c025ecc5df0b1d2f5e23b855516b120462ef85751c8e163a3dfc8110f7d2ec62ef8bb097ab04ac0ab4b9b89861d922dfc63d0b7e185c5cd475b8eb60d0a5e9c1dd1a892f4606f815c979f152c32585dd0af707742bd485790ae15e25e6c4b1089614725e5c15702b22f260238114978f15a402881d28eb71b143ad4bc58b420a6452f45f78b5617da5e1c2910c052f061c588ca977f177c5c44bbd8f0a04ac5d647c5852a1f124c7c295131d2eee1c684b51c0e) (ReplayFast.packedGroup 6 0x13cc3b943858bae0e1240ac5131029389e2ee89169c430c5404c85d904ad2fe618a85d717f1386e27c88329c2f123c5fd4ca38b9217743004bf1840a328a5dbc19917e1279e0278bb69357190c32289aa8f370ad41598a2689ff17541d284ff13cd041e08380d8899b16ac1d084cd0cd61a24345879a9c2b18942b647518c4a189c26687509c272fdc2458dc48363154c0d8856a952701fc5494e118d561502706ce23022d382e1d685d511a1126627c84989c13364c24b4393890200ec1c94e078cfa18dc23dc47d08f600a226ec54b0bba13723fac6430fe9086e0d38263043530a662b8c2900b938161678e3d05d5112622482c89c0711f4084441b8102106a700c0b5018611926ffca951b9527e625c84b713f1363623a84b09ac336342ff8d60967f045c0ae84f7181d017601780d100b9146e59f851a969b02642ec8b4c992f325c318876098ab04ac62a4df99216244c25a890e9bef130c6ca499b8c72266a126c887049937b62d488d09bcf153c6a84c5598aa0d126f0c3e313e932062e48c809937145c64d4dd98b4e2c7a6ebc5df0b92269a5dacc23176933f61e98cfc823701dc26c843702351a6606586989bab1a742f04dd38bca36e26e8c6331abd268631d863d13412c1e2e48b069b9f18cc15c8bb49b9b15bc6e3c3cd0ad535ae2e4891684d309a41328d229a1b18a431786351a9931ce0b08c72976717445d94c5b82c2316a67bc0331ad52e3e1898b8e97b317245ec42398b9a08e2670c16319ed1b460bd86d09717008c5c54aa986262aa2000c16b000121ee0ff887a8b8b0f442e2444381d2110a652c6ab19c11ade07486b681473a2c051433b8d520cea636c0cb18d91d16279874487d30fa46864c3d88da3292600c17d1c691136226867d1bd2385c0044b539c4a03ec343868500fe0094601885302ba09cc5a947838cea1e0a18dc63b0635146623a8518889f0c4461e4185889e061238ec63d0e3920462e48810931f17444c74b8b802e300255bc687156d1cce33e87328aaf15445c5439f856e155a047c08f073d171621f85c49b8b01347064c73819a063a2f7c22f18e50d5621e85ee82ff05fc3f1434986920d5434a4dc384f6088a216c4fb0baa115413ec39d085907d613e81f49b8317944d34dbf83e2224c2a9856a90d314044344dbb8bca1efa6dcc5cf0c0107b60f681c298bf16ac62f475d85ea1d723d6c6ab09fa0c4c3d6875c8fe31fc42bb4db789fa37fa26fc46b090a137c5eac10b17a936ce2a7876090630e2c4184ce189fa33826d8c64d0b4e19aa5a1c5d1063d2d062d388b095af174456b48358b9220d259fc5df0bca2cfa28dcb410bba2d0a202c4f50baa10141cb84308887110c23241398a3604e23dfc7bf0c011aee03c86ba8b8b14e42e24daf81ca067a6d5cceb07052f3e2cc8bce83b3013c0ec4d5f85da0bbc13e8d5e9b4f130c70745298b9e14a213fc1bb04fd36963228da38c723daa43ac67510e936760b1818e82ab058c0aa4821991e049441047eb88721faa45ac20900c622d41c9450d886e14842864d6b87821a947818d5286af03bc1ab4d5582b2011c0ab4d05809a3dc24cfc21517450c262c7899f061133462578bf4999f010c0364cc98df215b2653c63d1b5507f60fe8d4b1a4207ec66241fd83fa329c1048d048527153c2d48292998f0c540ab43059ad635541828cee8eb71d6c3014233998e25a2116c23319a233241168cce9b3711546e1475d8d560c4c3ae4d998bb211826cac46d192d2e8e2e48ba29aa3175c2b747358e6a2dfa32ec0f10cb92b562ec8ad49a2718cc31282ea9a1310945bc423786260daa119c2371aa208cc6894237846e08bc6844bed8d162fb23f5c3730fd535b6212888e9a7f06c469f4d5f837607c26aec04500cd353e1f58d4e87cb01141f24d2b86f234aa43ec16710f909d607482749ab330bc16484f5058509d613a8f0c9aa7034402f4c0784ce301a6a7c0e300dd353644382288bdf108423043ff86e60ffa0f4c5ef03d134fe1bf87c8972b10845ca47e985aa3e2c3f44d2b879a16025d4cba904922e325d3cba5174d259e25d896694cb128c24d86368633299418c4cf781a20632631cc631201326e0938c8f8cae12c209cc4f70271323617f876c97d7108c5ae4a5b97d6296a0fec1fd0406326244cc899193633dc6468899193633dc6474d0d81c60102685c64f098619aa64dc899040e08240fe8c9a991b08046464d0781c200aa681c0e100dd32be18e8cae96b311b45ac4cfd879215a267cc4f7123930e623183ee90af175442b414f829e1684400485789fe0e9461c414f829e209a419c3a110d113761fb85cb10ae13720a7c593002a008400f801d029e1c8c07c88330d522e720a7c8330166005405d814f0b26067c03e807f022e00745ce8dd3098604525cec68b0d1a2e72454c07d01021a243468254829f164c458814f100920ce2c98b1f106520fe2ec8da6906720cc1da88a90b4620fa3fdc5d10ff533de101820b041233e219dc0bd01760cea499c5d512660e7461c40b1817e02ec041807f0c9e317c335868b01610a5e27882968e9f17543a74c438bbe310a675c027004a0aea674c5d50ad1278627f83a513c21d825c0c2551702095a54dc5d707562a6a5bac553039e1d825b2c6770b922dd2451c64511462d92637cc6f00bd33860ce854099bb))) (q (q (ReplayFast.packedGroup 6 0x2dee2e48b7a8c1b117465d40918122183206cc0d90556012405a44e78daa139c56a49b1936229ba116c0810459324637c8e06845b053c03e822c936338bc11941c3838618da416c08100fa02cc05e89b0845b08b444c882c8387070c6c94c69808a37246344bb792ea0fdc4b04ac792f625e41bb8926958b174469e4ab9872e232a06ccd0501b108de531823694fb2b141bb8ac6855b01241564a5d95722aec1bb8a5c937711ac3e549b994de29f46d147ab87ee20343d58bce86ef32441bb8bce936b26ec4dc8bb7136930766a48d1d183a07e47a28d629a7b0a443f849938ba2173c4c94b4d8a062d32581c2ab16062ee23e2c5d10f89099613282631a7931467178a8f13092d465438729164f190c4c24a7d8c86191453e4b0588ba3142581c04b01691e8658287a116052b264c385df131515066bb854088632d4421840b58556026c05a8e228bd317a42ef8ac8912f19f444b45e98bd22c9a2f1c6750bc53ace2e88a0e9c9f19f47274eaf952a31926ddc6471b75146628d8280880f04e420385189d5b1a2c1b18c709b1f1a1433e868300120dec6c74d41952a0eec6a084b097e32fc46a14e67833a06bc1d98e3903c63c7c63f43b382c2058c0d083b3035936160748d7788821182680c49d16ba1d1265fcd891aee355a65dc67f197e34041e283bf197532fe6808d85078232fa6c1c34f001135060618e669a531244347856e994332844744d11887e1192680cd83197a0f0c6c54407880e031a650c8e511be238c19c88ec992b13e441d4bf199420f046a048ab97e222ac64a81ff1a212fc66948bf11a01363e219840c9aef16e46c746f381d21bca3dfc5df0f7d35866b08d8a900b169c4024d6f818a3bb2567cacf05dd345e68b8cb503f634ca3d7cd77196a0f0c6b746eb86de0da43d782730dd53aa633e84f70f253a9e37c8e5a8ee70eac0898772964b215c1d28b249d0b1dd43d286f50352144c5ca8e849513190c3208a889d4b190448d4ea39c4231ac1378d4c968f04ec01441b39c4220244628ad5036631844218b4694f3173c53c4ea18ba2368a74fc081133301f44cc4e09871a2bfa4f0c9e1074a2dd40e88e089d3b020403e82549d371acc64e4e938cb216b2381c6b30e06095a5eec5ad1845232e2ea88cb190d24a6192859c8bfb3a4c4948e931cc619144a285770fa61f7c6cb84db13121da45ee85fd151d3a4e7318e930b923a66547892c9d27398c33b85c91b493a4648784b712253a3e19b8c4a9d0718e4520c5c9148137fe2a78b589b7f159c46240e59c4203946354db78d5a0e125e8c06f0d6620e45e84ce98226044437c4aa7918a2a9c56a4bb78bba36e242dc0c110b51b3606586cc9717153c6ff4af386222eda2f7c0cb0bdd1fd62e487f48b3717242cd474f94121d3a245c6ab1b6d03fe24580fe8ea316ac3a846d181ce1b42565c02517152ade3428ab69413154467449fb8d0e1a0c141c257050609524c6c63d1319265633b8994916b014c7414031806222d24fcc5c915951b3601c86cc826705b4099427184e236fa286c1670a1902c633e80b0807b01ec01e459b8b362a3a106c67b041927de4fd89f713f212ec5044941928212e449e437f8c6e0dfc2458af29d1712e44b74e7b8cfa24c473d4e89988229ba624c5df0f821fdc62486029d0f067427e870b01f631c2083c68f0d0618dc5fb81069d0b04fc29f4e818a0220ca156c2450559397e2a183db19492cde2d088d4964b18c472f86f8937b11ac4de4a89964a12dc59b4a7d951212dc53e4497874a125a358c5d90d6139fe17d84bf0f5939f6025870a9cf711d4380477f842a1dfc30e89949cf30e642494e778cf619dc4f64e75983e0bca739c3150f2533a61cb8ce883e322740f84b078b9e2c1a738c049009a0572664c11102263322736c479186539161cc8e4489ff0e9467444978a02164c2ea84ff190e044424b4e6b8e66154c5724dfb89fa1aac6fd4e6596ba1bd250ec5c90ba2287258bc5c90b9e2c5a731c5a11cca398a3d4c3690f521502732c3b51cc903fe07f8bfa9ccb167c46e4bb58bae2ed2731c59511cd07c60f88271049d398613886e49c8b153c1d58e44892f164c067814f0ad218c43158625092d028e05180089cbf04441c84e5d824a0bca619c6571865396e506884a836318cc0d84e59829e164c2b8856b07561be2176c63305d9394e66788250ae106c631281b085db2f1c2b541b185de06c41764dff8aa237fa0d8c1b1159d3946443824e9c9f13c434a4017802e026a726cd55013631c209cc4750271392e0ca83689c932d740044e478cfa11bc31b40a3936e028a722cd9314e138fe18a82549c7712e448544979b8a125a2a6c187018d092616882490a99380e09d8e02874f0e9c08880289c5319d471447ef850a1fba516c5df1b711e9625f87a48b670264281815886170c946cb8ef10b661414185812b145938e6355819d046d1eb60ce88470f5a32922bec887044d0e0e1c1857c9c6b334c6b884151add0aae155815a9c67388c6384bb3842a17745d18a67176531ae18a8e32815702ac1274295852a1fc23d5c7b30f55216e0618c6b10b50d0e1a1820f050a20223d3c5d90f4d38ce2ec809904a938be3218da295ff19dc33a8afe855705d40ae40e581ca0aaa15fc2b102160afa716c6ab06263b1a715c5cf14bd09f62ea827c8ee7) (ReplayFast.packedGroup 6 0x5e00b83ec83f700241a6811e83cf19641e38adb0bae2d2c5c1844f012a0eb41be800107ee0a8c0158def0abe13440f387bd00fa11741508407194232f468d81fb1ae60b646a1455f8bae0c4c27e819d1bf632ec55b8d09001239a45e54489833a13f41898e4c8617175c18882550102153c6a8865515360e64506844f148e391c60689b7110e122418543c78002398c1e3854f06262b6c2eb824f1552095c6a889cd012a1acc33f8399141a0b3c16bc45d00e2212a167c501192a067471c8377181607646028cc6837f20941d583990caa153c5068e4716f2073472281bf03d9070e28083130caa153c716819d108e38e416b833505ba38f472383ed185a0b3c34181c3132e11cc6aa42cf8d561a5465d8c0d039907b615b81ec844f0edc01441bf8caa38f416782270afa06fc2558cb8878f000432c83c706262b6c2eb824f04ae02542af456d948e32b46118c0b1a25157e04081ff0732283452385ad195a308c3128aaf18163972277c68307320eac2af8e5a85c30c4c28086ab1c5a211c71c82d705c20b7471e85ad083a13bc2b6863119920e42277c6830756157c0e144a98b5a32b2241ca031d1110762b5862b0d290fe66068008878f0f1c731865909a211742d68d8a87ef16b45a5804b103906c60d8856a87db067427e8e871c650f1e1e383dd0e5a171c7318b5087bb13c440a43c7878e3a4c2b843c7800237bc18984fd1c5a067471c8bcb05ae0b845fd8e691cfa1b8a185c34906b20baa169c65709521db215fc2fb023d00060008e6314be3a620fcc5c916bd000662080010c8a398c4e48da283772a6c73c40018c8a398c51e80010bfa0f1c0dd830b03f2175c5548c0d0aee1f4c39d82d3070a22a40ff83a114fe1914396886083f312cc2808645140607e415f876a83f3191431c885d0faa3d543cf8b7f03f212ec47a430b837617f41898001147a1914731865b0faa1f4c2778d970e760f742eb8aa9181a0b4c3968385115207fc1d0830b0fde218439686450b9230ec58d8a7916190c2e51e80010bfa0f1c0dd8e6307ba175c60686450cb61f4c39d8aa905a60fdc2eb85fd070a22a40ff83a1062619641278a47139507fe2808d5119d2311a0ddc001147a191473181bb09660afc3bb41bb800226cc3b98acb0df211bc33e83c70bfa0c4c51e86451cc6196432d87d50fb61f4c27783ed0d8a0f742eb8d51195a0e2c1d0839908ba16b401487ef07f22a8c1858aeb03fe161c0dd43f9988219142e48c3b06162c6a1fbc2851c562c54556892916250f765018b611cee21aa1e3c5fd0002196473f41f98cf22842000ca3d0562191437585d70b6e17f46068aa903f221743ea87d30e760b4c6fd80011aa215242a783c70c8a18e425b8b2113761872000c5b70c8a0f1c0fc84b709720e2c2db85fd0dd6175c51e8c0d1552191442e87d30e760b4c6fd87d50f661cf42778e630cb20f746f68aed05e229fc5788ae707ee177c2dd8b89083a2eb4000875e87bb17f437585d7147a16dc6068aa90c8a21743e9873b05a637ec0fc84b7158d0dde27e86ab1bf632942458c69088211841ee818883f31bac0fc8d510a9e152473186450cb61f6c1fc87d50f6616dc2eb83150e5a0ddc583857b0bd2083c5b187f086ef398c322865b0faa18e451e82b10dd607e46a885490f96153c2db846b09062c341bb8b0a8c3b2cb41bb8b2a878f2c1c58e886083f30e2c2db85fd0dd6175c51e8c0d1552398c322865b0fa61cec1698dfb0e5a0f1c4688c230be207cc30e8b070bd21fc469081f91a951876322865b0fb60fe43ea877b0b06120c5858bcf1619120e3228a98878f398c32d87d509de175c2fe8aa9062a1bfc2418b070c3a37b41e387a11611187632c85ad0be217a41f087f11986081468f44838716398c32d87d50f661dec2eb83150906160c30e883b161a2c4441a8cb717b120ee3968a9885a718ac0048d51195a0c5c37f82d3023e3c244c081e28b6f1bac2eb8315147a1914731863909ee3aa42bb87d51eaa1e7c193883b0bfa310444889c114ba3d240858cc7025616dc18f85c919fd29765528ded14fa12dc52e4aaf8bae154c37c8095089d2a8e5588ab306ee177c59a8aaf1bda2a8a4e0ca3d1cc61bac27b83151d52175c2fe8891188219142bb87d5064e27040858cc70256318c2db886116ca33fe2e78b1a98c7310461dc86116ca2d7e2e78ab091230c541b18257049e002c523836306c2222a41dc4f70cfa175c41d85fc8dd728f432288910dd6196451e8c63140639dc5af46eb8bfa067435583130cb20bec3754bc18742107a242cbad17aa121253cc3251875186630c8a6e94bf172453c4a3d922e1724731864514aa368a4e5c2fb1395107e2d48a3c81c3038412b43c78cb2107a0ffc3c714be08140ff8cfe8fdf19642e7841f8fde095c12780850d6606e420f8bc111312d863228b6116fd2c8e2eb825695d32a3c4764adb9406398c7444a8794aa29ba53fc5c90b9e2ba425d8b12941f17242e7895e93ff18e41948a870cee2c6a4e5c8251115163e24189ff150e283a0f5c4b712fd02ae44e81eb015515ee2f48b070b1e29fc591857b1395283e56d8d91141d1fd64c287f513113726262848a93cb0ddc4f24d778b5a20e40c4837e9ac73a2c4aa4d3d91d2234c473899f11b115b62d6856c99771aac7274b918b922e42161c4f10585)) (q (ReplayFast.packedGroup 6 0x161e2f882128b07152c4fc457d8bae0a0a2bdc5cf086515b6611802903a21d3a2afc5d703a20eac5a545478bae154c0e7856e89df18c454d8d92895319f427a87a6880f195c20341ff874a07fa250c4bf0f4a38640df4493897e3652244c5971ba5120e32d87db0d8a328a239c46f0cfa2dc45c2445b8ba222fc5e142f98bca0be2229c55b038510ce2cb83e0853f140c2ea829e88630ccc720440d88621172203c2b918610fde344869106dd0f9e280811313ce0e4219ac313066a392a1f0c6751b810f1e040807d04a50e7e071843286ef026418a85030f620ddc0ac41eb83d625ba1cac7491c450df62138429156e37ea1bbc0fb17f50d761f083e711890d667a48bd518a50cf67ae85f302ad0c2e0c0885a802f122400b8e2285df12ec53742eb9b4a2a02170c4d31bd50b3e33a831e854338ec4874293897e3a12119c0251cd907ee3a884cc82db19f46f48c2b0012112c52c86810d0a061c24e85470d0e09cc5f9834d0f52053c31784af0c460cf41778015175e06241e984a10b1216b20a5c63b0efd048e2e785e08237172460c40ff82da046a04dc2b71b9d00c61e180308097057407d8c0e80570c4c44b40018cb2000401580950136012c2a78a9b1aa20e642eb882d141a37b46568dff062a1c0c57c404b812a153c04d8d510bae37b418a8b830506012c33f40b5862a3aa204dc09501362f040158e630002025404d8a0315b612cc05a872d054e11b40a5880f0eea042c547899b10e502d633e89b308de1e641cf8e44813702541da802b1cc6280c1508a03013614d43ea87db0ef61b1430c858e8157173c5034095805603fc05a8123062a02541d08ba103fd025609183150bae00ac000865903f6354441680ab0c6618942a982ff05260bac0928c0b0df2025412a41fb805602d417080ff1cc619642f8823305fe0f340fd42958cae049423c8bcc824702d474080ff059d041e1cc83ab1366283456586f91c8d02d607f802b0cb21ab405a81230cb2000407f80b50a02398c56d84b30c42203c3b2865707560e640888106824714042eb83150b5a107205ac65901fe00ac73186ad016a0c5475482950a6a1f543bd8122852b19641788a7f151d048e39685d714de2c5c321812307162d2a091cb070b062d942e78b0c816b280c6208a6f0cb227dc56880b515120a5207fc4fd01fe20cc32c800101fe398c3d28775187a0e64088812305af007c39141238732195c083ca0d0df235da07fc4fd0056000432c82d702460c543ee85d7020e0e8c1e680fe8247398c5018c4118a1041e6a8855305fe041a07fccad0df232b431285d705fe0a4c055856d1a26048c07f40ab815607c216bce6318820b5c5f18d630b920b663208da285af398c32c84830bae2d2c2eb8e65062a13f46f78bfb07ee0aaa150cbe31282358c51f8be485270bfc15041ed8c5615ba083c31503e2195c1508d130306302c07fc755049d026e5378611013502d62f484b914a5026e32d87d50e5227fc7048bde80570004015809b0a9e107c2d482931bda32b43478683072a0e8432a854f06261f745388a0d01fe041c5dc8e7b0169026e0158e810135070e3188ce90721026e0158e6305ae0b6404d8285069a0d642eb87ad1bf618ac0e1409b85ae000416c8333062e175c55483130056398c12b824f0136002c107889d03820f841bb830b046607b42dd87f48617398c29a88ab0faa1f6c19386c5136a1a5c48b859d13490b6616b85d706160b641428e6306b30b84544823303da283c3f842e19cc63104170430b862637ec65d83f885c3283c53742d980560b5c2eb8313049e273444e80010bae0b646e38d5085b3195c3198e5d155d0b5e00082d7066a0ccc0158e63140631044d8884708a6372216bc2d7050a00ac0008e6314060b642418a89046607b43f842d9933a195c7328dc908b639842448c011ce90b5e71c82cf9882398c50189b08137175c188809b049d0a86318862b1ba108962bb8743164d07ee6bf81ed8bca17744c441e79cc631045078c50838735441f08cac813735442a98c0a805700ac25980010cb2026c18981c303ce175c5a58ba707560e64150807d0482124c01182d883cf00ac259809b0cb2070c0008e63044a2e94280880f0c42195c3b283ab0732044450684930df207b46bb41c38916361465241bf88da0e6461981b187560e64753409b805612cc0008e6301360c4c0d885d7049e095c040809503fe0e642498a0d0aa61acc16b85d70626093c04081ff15520b3a0d8c501005612cc00086590362203c31086570eca0eac1cc8111141a1be47538e470d06303441281cc8363070c170414b8a9e06fc694409b8056398c32c8ba7096638e465283170a0a1ba46b1402b86260f1c0008e630cb2079c280809b0bae0a8c5a5802b07560e640a58c0d054201f41208a0d05b204940d881fb1bfd06c62d6818906b206c216ccaaf005232b40f685ac8543175c5a582a300560a8412a830b0b5a07020a5c5d716960e641d5867d159626cc2378aaf14e212a204dc1e7078e000438682d9081a052c06d888f0136044c4e9414b933a1c341ae814b180211cc60f8b53132e195c6af414b933a1c34460850106263ab4638815b03320d4c615814b16aa2b4c17484ef02690d76280831306ba31c40ae81111c450b6646082d908de0e642808d0109210b663b98a0d1cd5) (q (ReplayFast.packedGroup 6 0x1122030c0e3193a037466580e91a62022c1e983c914b60184697408b9a621b2c769800f1a76038c64e80dd199603a469288dd10f634ac0458d2e81d7160452d88dc806f1b2c76989ef14d217bc67d822b1b86348a007c0371a6a003c064c49d1a6d022e148808a801f03a4692826101c6327402980dd199600b403a80e719e6032421d81671cde13ac7698705116a003c66b8a69051a0632007c0e719e6059c06e8ccb00ea038c64e843b019203a46928261006e34d407e8d2f00a604ec0598c15009a129466f849b094628140db80eb00520e04698800f0456289201bc0c901d2038c06e8ccb01ce33cc07e8d2f193a00b41e08d53006e1b2c7698d25016e17bc0438d230456088a0a9cbf71b8900de3658ed31a4a00dc67d413b80ea3274016888b116903f60748d2504c2038c64e80dd199600b403a80e719e6032405c80b3182a0f241bc8ddf01fa1274252849b1a6e337c21d8167116a281444580eb036e1f2207ec3c901d2349413080e3193a0374665802d00ea039c6798c1501fa12bc66f813b087234c42108dad0a26117209dc16306f2032405988b5140a222c07585f30f9103f60718c9d01ce33cc69a80e91a4a098402980dd199601d40648d370a4210ec0b3867281f711ec577802881cb151c61185ab1705030e0e781d11921009e0fe853b113100961d981ae80370c5404c80c500361ec42d980fb004a20fc05a829f181e301406080c31b1e08a4277402580361ec418a85b301f601fc0628099004a009c340801b0f620c542d980fb00fe026407286bd072e10142a2888115ea1f42072c01b0f620c542d980fb018a38840728e2104de0c5400d85b3004e1a0406284e71a99009e340801b0f620c542d980fb00fe189c31486251542009c3a78d510cc60e7438085ac81cb3e9c7114027804e006c3d883150b6603ec03f80990d7a0e5c202854515ea388a013c01b0f620c542d980fb00fe031404c802598d6202435e8fa7080a388a00dc0990a060c5407280fd004e009400d8397080a2a9c2a28539070e221415540fd81ca026418a85d701fa11442968f4f180503f604c85d713a20394281842f01fa111c06285bb036503f60cd8197062a175c38788970a62210c35e8b8081cb031411a813b0a06026418a80e50d5a20fc05a8da915c230dc04b8d8f06f6009450485b705560d7444240e5818a08d409d80e5141203f209dcad501ce1a5a07ec503126604ec0628235185e30dc07e40e5818a16ac56e8dbf01c904ee06286bd01c903f606280990a060c5409d847d1086056c368817b01fa193c4628daf0c6e158471040c58132140c18a8153018a07040e881cf0ace1514462843d03fe06740ca823f02b607ac0128387110a0d7456e41eb862a140c04c8153038207440e780c50ace1514462843d03fe065461f88090332031c11f815b021609ec13c819d031615740e285930bae00a45a68c3701fa0444015884309522fdc55a83610a0a0b4c31f849f04ee0b0416681eb1af90b362a283f10b06260a160c2c1130e119c0f5c8c703d50b0659c88c7167509de28d85e90aee31343ea8bb10f3e245c1608a8a847f0e542028b4683ff070406285670a8a054c18a87b10b6603ec1c086bc8383054c28180991c4207fc0e0831501320ddc2a3857c83830c542eb835b0c5a188c315862f13f63014108802317f6056a062c1530132175c61180c5089d054e04180b3017e211c34b40c594120c542b680c50f6203ec2d940c58a06175c0ca80c510120d6c61f8445185503160af819903160264504856d1d0e140c18a85d7041e08fc0e080c504f209dc13d8c03025a1e9c1b08a5b0d2e30bc1d3813b1086056c282840702a60b3457e8ba709a23582166c421081a15a456f8549059a27544ec8811135d0b364d58e630c3a119c16689a88d2f2b542a2839d08c90d0e35a810b1e921cc43cf8ef10eae0d0c34b46b58a06026418a87b102b6062c62a466783962b5a20bc67516dd0a1e0688672842315bc341863683931b6420b843700f60334534832f031a072410882871b411536220854c821318c4319810884d701e435a413389b204ca109ce7103a5015e00d8755023e11343b2801b0eaa19f402b8de9136d015e00d87550eca077c109826b00ae009c0f18eeb0012079419b8c0b069e10e40f08667035e3ba40d385b9144a0ecc11586ba8ecb006c3aa80270fc200241f882308eab1acc03580b901c6387c6c747518cb22ae4000467189fa3082326c64d0ce11d262e88bc28e7b0cc45b38da28e77071446547238ec213fc0e28593115d186626386188e0719345a446ff88da130c32786eb970e2f6c1cc8d4086130c94184413d851a04f2374c291027916862d08ac48dc7398c54742398b92398c5df413d839608e409e8b988d7b07440e780288407262c192893884032ca4100820b0406349a100ccab0402327a34ac5a7195910be03e8083085d0b6673182d88d230a641244665898a32921d3c099080a11bc4f08b75074d196e355859c8c03172430046459202085449c46219cc615da30ec8e1096e239230cc51309e238422f9c4ad094e06da2f0cbf70fd916ee06286bc81bf01bc6a780df1451038600580e100dd16de11a8adc8b531a2433285708b3b17546cf4095812a165e1d28c868b1f224c12944ef8daa2022265c54709de132a2c4c3170011) (ReplayFast.packedGroup 6 0x34cc01b80ad001b014c00640378072335c0738ccb019a021c696826d02ca34dc0278d3100f600dc64e80531d7a17ac05c4037877a001401b40e7800a039c697400d96ae354a002c0871a5a09b40b280c91a6a013c698807b0072335c1c58481006632740068005014e332c0a88d33092a0f5445240a7882a1a6a006c04f1a6201ec0648d35010e34b40b2826d0066327401c8cd7001a054466580cd082a3374737400d809e34c403d80c91a6a021c696816504da00cc64e838b001a033406a8d331996349401f8a33048e0f5410f85708113013c698837300720e4c66b400d809e34c403d816504da00cc64e83730072335c240803b1d7a39bc38984ed0ec63b24382838f08261054665803f185a08ac07e86611a4a003443c8c071a4500ce02983c101a22d5c0194087819234d469b804f1a6200e466b800f030e34cc22087e31a46021c697803b09020dcc0448c9d00a60f0406880330d921b2c78084e906820e3c20a8ccb00fa1a8c69d826b080605840b184d319da300466f40898072335c0648d35010e34bc2408d37009e34c400780891a761a7c3518ccb00fe105434d809d81de33b2044c039010e34dc0c3800f1a6611043f1818b0112071c03f807d022d02260278d311a4616e4697800f1a4a02241f5821919f61edc392809d0bb61faa044cd250bfe34e2043cd33015a34dc0c3800f1a6611043f18d23019234d40278d3100f600e466b80d1010e022c69d84af04ce2ffc66f408781a200e466b802f1a6e061c0078d3308821f8c6918d530d963b4c0448ccb010e17bc1158d2504e61b92044c6cb1cae1b2438d8f0101a200e466b802f00a6061c00784410fc6348c18b804f1a6201f42f686a30a9a071c1158d3b0e3209646928c0704d608743db800d02c2029a027c195019202246798167032e332c01c8cd71a6610f40668195001e0f44252804719be1bc40278ed30a3e03fc22f4151877a1aca044c195001e02246658d33087a108c29c84628113065404486ef1a65022664e80cb1a6600e466b81511a5e00ec0ca85c5093a104c69b817b0111065e5f58d32832b34cc0ca8beb199506561f8819501c734cc1ea80e2832b32740658d311a6634d464e800f087a0654231803919ae00bc20984230842332c69783c1032d066e240894a832b3274007819507920d520cac51f1a6a00e466b802f1a5e0f042408c6e82f71b5c74a80478072335c252804682a32e54699410f80ea00e466b800f01da05c43e789f104b21bc45498ed313d633ca086ccdf0027058c01c8cd701da0154066803500f6003c6088c1313ea013c3788e951bb6147c7698e570e1227ac087810d0826105423f8d2f008a0f7c1d68b3d06e234dc0e48012828f27d466f40ff8072335c209842313d6332a07ec0d50dcd011e62c8cde8007136400140338066354a01ccd3301fe34bc01c8ccb029233cc0a28ced02c2054407e851f001e30540238c9d006603440c787091e02017c1de83c11a6a10fc230842b0a65011e01c8ccb008e003c72a40ff8072332c073c00f1a6610a40ca40ad8d8e327201ccd3301fe33b40a380e719e602b464e80391a5e03f40078c1502f634d42998427032905ee007817b032b0f24424417b805a032c60a8413084e022429586d91a6e0d9435240ff81ce33cc0568c9d005a032c01c8d2f010a03f427e851f001e04ac63981590e121c1c3468f011da631b404483bd082634cc0ec854081cf02b464e80391a5e03f409f8ced035234cc06580530a3e14bc6d68d371a6203fc26c8259103210fc39c40ad9a6600e43638d2e807300e406580cd01ce327201cc0fd015a34d40bd8cdf00720fa469940398072147c0078c9d1a6614e46798d9d0e121c1c7808ed31e3a022469c841302ff10fc7ad417b815a04ee2528d34815b003c056813b007203f41e081970d9a104c69881a91bd504ee3608c9c815b04fc679813b19be00e407e851f015a104c04486d906ca063c0b381b2815b04fc679807f007203f428f800f02f6022436986d909d20d940c780ad02ce059469b8d2d089621fc0bf86a31a621c641ff417b882a34cc0bd8d30827700e409d86d9011234cc20984151a6237ac269817b19da05a432e417b887e003c43f813f1a6e33cc67b815308c104ee07e851f1bb60d941288d9d19da04fc67940fd82f60ef469981951a5e03f409d84130846332c01c8153032f31b406586b8827734cc09d80fd832e03f469a4197801e065c36081950336332c64e8d2f029233cc67b81b3895e34da0cdc00f0d8206540bd8c9d1a5e34c41b983bd0196105445b40c784b2031a0cbc0fd032e34d207ec0fd1a65065e699817b07aa337c6988c9d032a34bc019817b077a1b346658149028a33cc67686931aa5065669983c902f7003c6888d3282a70f5464e413b801e10f423140fd801e0f4468840e79c6233ca071c00f00dd02e62578cde80c30f5c251849b0705003e0078d32809f38dc4fa4037904a34ba007c00f1a7603a469280e3193a037466580370d3221ec05c80b70bf100de0078d3b01c632740738cf301ba332c0748d25017202dc0598c1500c20ef40458d35006e335c0278d2f078617e469c404f891e36d41bc8d2b009e16342c58e0b0936054a045c3c1078a34bc6958d3880c3022c03040eb8b9e269a045c00f1a76038c074838101d60e040078d3b08ae))))) (q (q (q (ReplayFast.packedGroup 6 0x129c006802f0762133458f803300621fb400d8acb1bca1b0461c403181f21aa42648de3001a00cc344864f0d021a341d784a7005e15a431985f3095e2c7c3458031179a30d470180c2806703e4340800d0be6074a018c0bb03020424014402f8746158431b8bc705ee004e74f8a0c801b03e43448b1f0ae20e8c1e680f90d021a24354849d1bc612b425384af076a0de42258b9d001a0e741d0802f000a3734009802905ee18cc14a8a5905e60304172402f8ac21782009c00515c9003e46987fb11b500361e680f90d522e74346868b0d021a2424e84ad094e12bc1bc8a9f030213945e680fb036e00162a98dcc8007000c0028d2f079234ca002c00d1a6a000c1de803919ae038c64e802f000a33cc0278d31182a0dcc2408d33087e0f4c69c803119f6003c3658c6d00c6332c52d814d0dc20ab409787d6801f00e466b800d1a6a12040718c9d009e34c41b98003005e0ef40028cf30682395c1c784151996050404e8660801b000c1e88d328007038c64e800519e6003c0018d2f001a0f040098d34801b0014679800f001a004e699843f03ad00360018d2f0072335c69a84950335000e699800f087e118460a800f087e013c69880031a5634ec21c800519e600e466b8413084e003466f84af1a6e119428f852d0026050c676401381de04ca006c00f007a332c009800d1a6d004e0718c9d019600e466b802f02e227c466686f08007038c64e800519e6013c698803919ae003c69c8d33087e00dc66f803d1996032c00983c51a6a12742e28d37082610dc0b88047021e1bc46768e8d0005004e01c8cd701da34e40a780e3193a31b436483e31dfa0474128816f02e20b1c6768d2d1a6e071c0098032807b10a442440379b6a10fc69c814f0072335c0718c9d005e0014679804f1a6201ec0078177095e021c0508d3704b210dc01b8d2d02e600f413a8d2514b6034c45a403d8a9e164201bc43f1a72053c071800519e6013c00780f70c2a214c38c803394b62712009c00f00fe1a8c02787150e31003600282cb19e50016699803307a200cc0068d2f000a013c698803919ae004c665841502f627aa009c0330026013c6988005086e059c03d84a5008e337c6ed8055006e0cba01dc42b1b321e1a01bc0d11d3500ce69a800d1a5e013c698803919ae001401d8ced007e01ec21b8167002600cc64e8037011600f201fc04f1a6201ec0068d2f000a10dc0b380130066054a01ec00d1a5e001469a803919ae1204290803d0f0200fc1de84bc807f34d40278d31000a0034697843706e6003c286879118120ff421f85da807b013c69880050f1e143201dc0ef09b219844f48c568027027c006801319be00f464e803b094a327469780050072335c69a852109020f044a68499129500ee01c8cd7001a34bc01d8005077a017c367836d07a234d429087d8807b0f540098cdf000a1414027803919ae00f40778ced17ea300201ec01319be00fc692821f19f602a404f800d1a5e00140b3804f1a6201146918267034a34ec01e844306ca147c0c740458026337c01f8d2504b202040228d3b04da34b40c18302808b013c6988005086e09d4221817d0a3e04cc676403f801e097c12d82611a5a348c69d808101ed004e0278d310072335c4fa803f193a004c3ff8cca807f376c3678e950e12027c12c803919ae0034697803b000a059c007805f00ba0ef421f84650a3e01140c9400d800a059c01c8cd700b2337c4fa8e951bb61c24367800d04b2027c0c6833f0d8e327401f805c801b001402c8cdf0072335c076800d077a013c698843702ce01ec3e78a0501a234946838c9c80b31b1c64e805919da01fc0be80890275022e2698c008113014c0278d31000a10dc0b3807b001e148421f80c7050d021e1e2813a80b33274068803919ae014c0278d31000a10dc0b3807b09b230a462b8e9700b20cbc3828259031a011619f803f85121b54692400d807e33b403f800d02fa02b40278d31000a00e466b800f00a600bc068805f0d9221f412c8300801b00e466b8cdf001a327401780d100be3784364400d801a34d41ed804f1a62003c022810d199610a408c845c807f00140278d310072335c26c8c5b0159003600281670072335c29080ad005e354c7818a6a800b013c698803919ae34dc0648005087234cc69d800d007e32740178d530d920f8c2578146807f34dc0648d3307aa1b1c69784af006f00e466b8d350902013c6988cdf01da1acc0538cca801b34d400783bd011632743638d2f077e34e463d8580800b34cc0028d3b019234d4006808b193a34dc0278d3102a2332c257810c801b001469d80871a5a05940648d351a6e013c698807b0072335c007803f193a00bc0688d53001a1b2c367825f04d23b4c1b28d25083600dc0c08ccb19da090469983570bda34ba01fc0051a76021c69680c91a6a34dc0278d310072335c007803f01720224134841b030233b40778d330d8e34bc1b9866107260dd437640b99a6e015405c403f9a6e062c01c80cd01aa34cc6658d2500fa00fc13a8a33048e060436d86c70ae102260028d3b010e34b40648d3502ca013c698807b09d61c1475e87630ce603f428f8d251a66110c1ef80891a5d00de0b2803919ae34cc53480fd031a08ac692833f0d6d00160438d2d02ca013c698807b0072335c13680051a5e039c6658035019a) (ReplayFast.packedGroup 6 0x17c28280b9051d017e47280a111c2237c33a800f096618ec091400f91da2394024800511ba028447084b50c9e18ec071854f0b4e19ac34486a900be394c073800f00361832007c8db0cea234c0078dd5131d039e2e785d111be006c46940e391ba239c29185050a0e238c23a8795051e13d42bd88de8143012440081fb11ba039c476864f098611b46fb88df08ba173c63c80a101c5039e07388ec81ef07ec5c380d10dfd039e02481fb11ba37dc46f84b30b9e11b43278801010e028431e80e38866239a024c8eb0092038c2598d950002398c0e288ed11d6021c45788d881c723ac024808701ce071407188df0b9e1c72071c8eb0092021c07b87d50f3e038a07bce630a69039e00085971b66325c26085ac81c721141d28c850982275a024c8eb0c3a012446f8001038a173c475871d010d012647688eb0c3a012446e8adf11ce398c07140498b3e012447440e38c82120c47440e1870a175c3f68bfb0add00e6324803881bf0e842654091862a024206ec54f0d2903661c08445186e161206ac5c91891034e33b814a81a30e840df40cd9cce38b2064c5d10e6d031e2e487be8187340c5c7806e817f2e6c3458d0a817b18e439e40b987e2170a058ce630e8502b615887690fce1e0c6f8843b02ce068a019c5c910d500c601980b1149e02e451880ad13ba245c49a8b41144e1e6c0188a50806702b44ee89a3122e292c2cc8935133e1ecc01940b993ba268c48b80b9149616645d989348173268c0588a4f0172168c0028a348173245c4ee80ad134602c452785a7067e0a9c1488677188a116a056c0ad122d02c64ee89170b9a1b8c52840ad8bbe2942054c5d10659029e359806f104a0e7a04fc2ff159d027631e808681371d84000408f931217744c240898d6637746384087810e027448c80890136023a044c09d0112246204ec09f1226021c04e891a813f193c04384c308da246c403809f121a173c0fd890b0142245432382f90a0a141c25889110f2a3342050c5a70c9a153c3358df30d021aa41d5839914e20bda04fcdf7010d022e14c8cae810f022c04382a11bf2246404f80a8810f001446a8087121a173c48d867515062462045c087121a029c48585cf1912246c04584331229022e0508087014e022c46a8c89123619d402185d7122e23bc2ef845a815302a46ec89148153021c48685cf19120f8448d40a7800a022a050c08b013f027c2d188d48117246459b891b12321904043890d0b9e19d4394408981122352043c08b000a021a045c087011612cc644891b1bf213ec58f86a70b26169c48a88d501be179405085870b39028648d8675062a116c477409f921600162d58004811717540438917003623bc48382151236177c2e4890f191219d40a5838b132a0d7c53940878826243c48d867512321904043890b01162b8c3ea8c81122d02760fd88071bee2c7c48685930b4e173c48a89071b760c942508904811f398c52a890d1226173c31c808f134d026e48685cf1c36242c48d859f151d023e48685cf011e242c2cf84bb150d023e1da8e271229022e2598d950541022600d88ef1236310c48b4087921a021c56f89150c860224241891681132b7c48a8643010e15dc3ef84db09661a8474884fb08aa246c45385050a7a14fc46a890903160d1a043c59f0b2a242c56f891480cf2edc4c3406389f21cfa02fcc170ad50176192892a80b302f405f85fa80ab174c18f403190ca182c01840518e2a094a027c4ff074a215c0e1403b81ba00ea026c45916d501262e489c2808f07740014045999e0382021c35f03de014433f403f87960d7a01ec63d0e6900e614683210ff900de2e485d1142d00ce3e087488063173410a82b5061100be44c827f005e00c466282051a4100c61058207193100be6b28cb10412345200ac5d71c7d003618a8b22800b132407c868b0c9e00340028d8d0e821bec00680f90d16001423a828f0c9e13246c6874102fa040405883af07622c7c34086890d52378c16d87330aa61be42fa82c90b52023c6e28049033e2fb2002c00d01f21a34344864f0d5213246f18005062e00542588c651b9611e42b5856900660e8c17b882b05e5005601884ab01f21a3434086890d52193c2648de305c6049416d86370aa600bc0408015016602f44cc8067054a074c116402f8aa613246f180f9001a1a3434585f5006e16a2002c4c901f21a246f4800d0d1a1a2c340864f099a1aa4002802f066e0cec01b8cfd0bc2147413e803301b100be002800d01f21a3434586810d121aa43278b1f099200c45ce809b006e15a428e8d3f005d00de3188dcb0aa620846008d04806303e435484c905ee378a017c0050062003407c868d0d121aa432784c9079e1584017820109620a9c23c80328063003407c868d0d161a2435484c91bc62c7c00280370ad218c46e58553180234140184037800a071432784cd134203e435484c90e5a1a240068b1f0d1a1a2c1c5839d0ac200bc258846908f200cc581899302160c7c6fe877d058a121c51c40339d3e2ed2017c3af01f21a3434086890d52193c2648de3095600ba002c00d01f21a2435484c91bc62c7c2b880051b9a0e8c318803185ee2e74410400d801a129c1d7864f0992378c07c868d0d021a24354802f00620134021804907de1b445f640318992378c32780f90d521a24340868d075e)) (q (ReplayFast.packedGroup 6 0x3a74068401380422e1c01086330bae00d42b485ad1536004c15c862f062a1b741db8ea6806b21a4010c2b90c5e008403e81b08043004c2368021097e326c14988668043008415c82b70c5e0c542eb81b107420a0c0a78567006a3a7c6d3880f104d00860098315091e12340ae4013802618cc54d4013802618bc1c24013862a1a2401087a50d560de400940218d120c540108a0d078e0d8c5d040218d1611c4077868b0d1218bc010835b06960c540a48253148e0ba423683790269008615b802101de1a2415c831501f602dc0a4808f0182049c0bc8d0d05d2089c2c740b78d1611c2047c19f1b5e02dc04740fb8d160adc344831501f503be15c82b7062a0d845d080ef005103ee141814908e103be01082b90c5e06c4345836116ee0bfa061c0690d59027e5d080288047049415c80230cae027c646408f9a1a094a046cb190036288202bc1b914c6093a022c7ed00361c4201dc049011a01142fb8e0f0d52193c33586ff00ae0c4c01d8979011e253c4b4895d130a2eec4b8408f8272225c23a808e807726142fb86a900ae021c0ce8ca50916145430c850508c22c5c07d80e9171e00ec18b810b0b7d015e2fb8056811b1aa46d840458bee15cc707864f0dfe011402b808d168a350202bc3130d5204b4281867d00ad02362b986a90c9e19ac1898e0f011a04e444b808f8aca158c2ac8211159604a46758eae811b15cc07d80ff1c1e15cc32780fb18ba1bfc047808d171612c431b8ceb15290236354866b1c1e1bec0468116811f19bc70785730c9e03ec62e86a90cd61bfc1a780c3011d01162fb80451c1e15cc33786a90c9e19ac37f83130c5a18c423c8475025a03bc1a7819d02ea030c07e808f03e6298400c8b83141503f62b9864f0cd6045400c81f3011d03be2b9847717fa1aa432783130c5a04b423a84790c6a18c470786ff01de17841bf8bc90ade388c65440ef9c1e1aa42b980fd08ee2ff432783130c5a04b423a84790dfe03bc07fc03b194903f60fa82368077145401d40ef8cd63834046c00b011d00ee18984fd09162bec3858461011a00ea022c5730d52193c33580b51c1e1bfc00d80e503e60c4c2eb804501de023a07dc68500ad03be7078847194a14545fc8517187e0332047c02708ba023c0ee8923124224944938bbb1259023e013857317e234ac6a385e5011d015e3378e0f00ae0c4c6f48009069e0cf470e40cb815e011a059c6751c520ca415440af83ea298c1b340a985220a644f940838cf602a2040c9ad196901ce1f28839092901661688934806b35ec163807f0102020c6788d57006a339c17182df1a92360458081a702d601cc66d80ef015e04c465f86fd1dc201642b9887680e735ec01a8ce705b602046ab82e305be099403f8b0100fa335400e8c83058e01cc3f6850108da212c2b0849080e7352468e8c1d0b821f1a01ac0811aae01fc6788d7b058e0b5407886f11d1a00d466d807305ba1abc6c0407380fe33c416a86f70d7e1bc47698ec902d203c40418d8900fa33540408d57016601cc00f8d4904c60b9c60e85b50d8208ac660821b019607541f98eaa806b0b1c03f8cf105aa1bdc35f86f101e2020c6c4807d19aa02046ab8d7b006a1fa46c58b0105ba3524183887706e615cc6da8d86813b24dc04e893b0cea375c02480f90b46001401340f9927624e406a893681c7185c31040d59d0619047318a4281730bd408f4027804e254201cc1cb041900be31e8ca7041a0cc414281c509ae306c12740278092009c47a80b9005e247c06a893d0072255206ac0d50b26009c07c88f481ab00bc48f80b90092009c47a87490f821e7c5bf8086805f02e401780e30092009c47a8593116224f4043813d125d00be024802711ea0a440718aff005e253c2d38b41127a0a9c62287c4805f009c47a80490e921f043d9899f125d009e2e480e3004e1aa41888087005e0bd44588b410b2624bc4aa894f0c8e263406a402f805e02e62ef8954805f00bc05c8954805f247c043804901c61fdc3fc879f0a222f3c4a7802f01b902e648f80b9125d009e0138593009224f414c85c901c62bfc2d3894f0bba180c3e08b6d010d009e024893d0532172407180fb129e16642ee86030f821f0c3cf87b30a2220345e783f1123e1944043875b062e175c7298009004e00be0e282d1125d009e2eb8cad004e18c4138802e81f724f44aa808701c603740e280490532092449740f98b9a01240718aff1162021c01e891e81c7254c57f80e312a9039e64b800081c7172416c40d3853208e205cc3250a4902b6245819d0bda31c2050c67506521fdc3ab831f0a1e0c8420b8345053a02b202fc4fd1ce5012600788010092386c25f8d9511be23b42e7805f11d62c7c2c985a711ce36ec46c83250942235a02fc00f0f4a0e6447684bf1b2a237c61e8e1b00da23743ba88010002167c2b385610e8606243ed8e130d8a194c24488e6809301244758e6301ce2ba2024c8e10c76039c0078b1f0b4e239c2c9805e801f0124050800f0b4e164c470863b01ce239c02fc3e111d9003e474805f0036234c07385d5001e12cc05088e10c76012433b88d906460fec69e835f071602e202fc8df0b9e003c25980a111c2012400288dd071a017c2eb88e911a6236405cceb101a5017e46f80a111c2012400288dd071a239431d876711da19d45dd88e309ee) (ReplayFast.packedGroup 6 0x2582028c5cf010e18f404540298c760cc2010c021005218840108641105100d63ea8639117100a63ea8029006a1f540148916806b1f541938823112900a6193802910e2208c44d4029804201ec03c871f01610086010802900a200d440140518052213c444807700f2017201ac03500a2202a02ec85f0e42072c41b4051863a01dc03c830d0e8e04dc03a80c8806b00a442c889b00ee01e44388ad9108100a600d803500ee01ec03a80790e961dc47788029112a22843b788cc805301ec03a874b0ee20f6477885cf00ee01e401485a50c3e226a01ac07700f601e444f88b3115a1d7c3dd84d70ede2232010c021006a0106263803a806b232401a80210d5601dc03d8079016a023427188ba806b2154464883d10da173403a8079039600d4393823c806b01ec03c83d90ebe233a010c021006a233c010881b006a22ec03b807b0e9a141c464807b0eb100d601d8817006a130c4094035847600ec259807700f601e438b87790f120e2c1fd8035122e21c42d8835f103d00d603d80770e2e1e3426b88231015008601086a9047600aa014c07b00ea01e43a587530ebd0086436863d119e19d403d80790e5e232200fc4c300750056417878a801b3a04009831508da140400683e7002a00845ed8391006a007c014800d0a020c54010815b01323a042368bdb07ce0e4401a81570eea005400980410bae153c22e811f06b62d641a58065020601446b382031255014600082430ace398c66c830519de1f346724041802a0172014c01500260bec014800d0a020c540108e8108da2f6c1f38391006a055c00a80130bae16b408f8c2306b607cc52d8048805311b40108391001a140418a8e8117b60f9c01a80150026007e17e811f003d008602883151d021404006846d07ce010400a801300420bf42fe8337063232cc6b48027130e262c49583c500d50086236805111060e64009805100e200342808af3188211b40108111002a0c541f3802900fa37144438ea30bae308c0008e59049e05fc04682fb050a313c3c5407d8ca611b418a800d07ce0444009805100e200a4740801517b901c623680bb1366211c47880f30ca62f32034cbe70bbe184c4fc405180260144034833680d71924063405180a201a62eb8021091e044400980690a9e2d642a382ba80d3003418a846d07ce044400980f30df2004c079848f0042044400a846d062a00341f38e810026151c2b4802905762f5c2d6406580260c54236865316b20aec0da8e5080a3123c25f8e810a0200342368021002a004c17e85fd0632359c048824b087e128c24e8dab1ab21512020cddd00d6035c0ac4021802a00342808e81002611b401084bf091e010417e85fd06323a3a020caf3011219f46f48545049601c2010c8630cfa188c6f480091c3e183c19b8d6f008212c40d681a102da1a8c52c816903c631fc3d640159d02004c23684c300760054340862f066e342c06c8008802b2e1c2808b9b08da193c2618379022200ec73986a7173a371406e80f6801b1404236807f001a044c0888145027e00543278b87156e0de473980291b8a1a240104015801a0514088811300fe3a04009846d00ba0194329855500a236f408f8b59057606d4443801480a30c54009800d028a04fc02e806500a217f419b80690632312a034c07f001a044c08885550ca60514009846d16b20aec0da824c80a301a41fb805080cb0034740883900ca01f4740808f004d01f63d2805d001a04fc0a281110a023a0400983151c02117403e8e2510121ac438a80c2811f3a0403285ad00ba1eba03ec0e908ba17642064065801a123c00986fb00fe3a045c58bdd0375017600982fa801b11b41c88399001900d610b806b01ae0572006ce81006a11b41c88bdb0a022e6c009807f062a006c02e800d0d7a15840828bd105f6047c532400d8bae0c54006824f02821c545f4405d88da0e442808b9b0eea3a0400983150546357417d811f08ba175c1ad834902ba091407c80011ace01744c54035802617f42808b9b05fa0cdc18c8c4b003f14045cd87751b6d007600f801d013d00864438e3e802700d4740807d0bae0c5474e8013024a06c40104013862a175c009803510963a0403e80650aa611b45ad86571716023c246879303e20d44179408f9d0201f42eb802180422d2a03ec013006a212c0328021062a15842eb8501038614dc1e340659d02195c009846d006a2d6c6af8125109600842af8556806b18ac3428a9b106630940328035097e1a14419862b15360084009808f00120b7416f82c700da079403e81ad0146077c4db807b10a205240f181a1004a3ba412e80f11d5631fc21a865e811f01943428833003619f42eb8021081216b457b4065806a12fc34288330c562a6c00d867d0042004c2b9806d1bd6047c163800903ca0b7c16e8065035a077c0f1825d00fa293442885470342302c0f481a703c101f608f800905ba077c0f2806503c6097416f81ad00f619f416381ab01da0bfc1a780251dd23aac63f8437030a07da01ac685106618ac54d801b0cfa175c009831508da12441cc8b79001200d403e82df05ba0ee4647816d14b2061c1e38bef037608840e78b9e806b002401a807d823e287c035402189862e1c1d2839907420084340867d037a36c45bc803580120b7c70e40218bae2e1c2618013062a11b44258b5b0ac2))) (q (q (ReplayFast.packedGroup 6 0xc4c00a802708ba021c2d180210cd231f403488fb0bae010c02b8bd312e1008605b86a906260054056870312e1007e02080b6802f02dc01d84c7018e02dc354803b0626005c00f8503025a006c2ea80970c56029c08f86690ad21074022871103a60aac60280931ada360c5e5401f955619ec0638027016e00ec00b8a3b08ba005453a89c70b4601a450085d701ca010c0f98b0b008e07743348d44802f007c05b4015816e031c010802906261aa409682f5066a005c22e8b05010e18f400a85731162164c4bb8dd70161005e18986a9025a38b41f68bf9002d005605b80c7004200a4458859305ea1aa419a803b09660c4c09685a71616291455e85cf0c7a19ec00a8b2b1c5a1d741f68bf9086100a605c899100d9005e06d80168043250c007c08712ee00a447d800f004100a6115802900362562014c8fb082625cc006895912ee172c33b863d0052062c2f38321015500a633b89650b9600a426b84d500ce0272055c00f1249019e18a831d00ce02aa017c31d005d00862e880211249003e05d88fb001e02dc5fc84fd0ca2317c18a8bd1003625dc06181f9063a2c7c0c885a70502179458b40c3809202dc00784c7016e25dc33a86510d4e18f4335859314ed003e05d88fb12ee031c013801b0cea18f44ac800f0b9e030a058c5f1165e02c46bc40c7800a02da05dc9770092072c348809c816f02dc4bb8e630e863d5405d863914260b3a05dc0b712ee006c00081c51cc6021c45780b712ee398c3a187db0d8a006c06380bb1619031e05b89771cc61d0c3ed86c5145a2afa061c5a314ed02de5608b31139e29245cb80b7161e25dc2ef8070816f006c50a8b31158202dc52440c19bd210b205dc5df0c0102de37489ce8163179459940ad8ae6032a055c31d06b1008631e88750041013e2d6804e80bf006c35580b500be38e41568074814b0c4c09640a38972259a050c5d10b9227b204fcb7b1d1102560e28329012335ac16881f8811f01245b98d5a811b00dc25b8a5680970c4c0258c7080b30164043408b9ad622f45c84015802a14a2044c09508a6026a01ac03500a901e603c832a8073174401c407b86ca01ea042c79f1e92042c28183270626196c385819d084a16241ac408380aa1f54731863906522a3c5614055810a015473185350966124c07381c5010a004c73187430106277c055807c8107188475286210c2218e40418b4280ab02140098e630a6a12cc3a180551436039c2e881c500fa00c202ace630a6a12ec04480850026398c29a84b30c4218443a186391b2a039c1da8aeb038a27f402a8a368113398c11240858c42190c7318743130a398c29a8743076a358a03cc0a500f1015602a80839bfa3d5407182bc80ff071403ec0bd0c22186c77240218042028203dc021065d01e60108f5280e3173c31e807080af298402b40758bae006c1fc40698c7a168c1488c7680cf1a3c017405d94da0172032c001012e2c9404d405d80160c446818ccf07ee095a028c05d12c2261c2e58677010e18f419483230f820fd41fd898b15922eac302859300a20fc42e1874b0ebe15e41c5822f0a92319c4804051930e19dc031897d00ba25842e580870c7a0ca43fb898b1592014403287450a0a048c2ba85e3096624ac31f81070f310196031897d00ba25844c389750672262a02ec987010e006c02e405180d2261c0318645013a24042e6808700a2251c189806507e225b433b863d01060c8c395840f08220fec0958ba31306019c281891d12ea136403a818b09be0ed45d34075810e018c4c380691202173404e864512fa1cac032863d0cee0fc409580670a0624744ba84d90a4d019e043898700d224042e6809d0c8a1cac095806507e233e40334069930e19dc0348ac9010e18f4024809d00e308344c689a70f82081c3024069930e172c00d896080cb01a4032801b0092261c2e4820f12c201c44c18ac90b5e01d43dc85a30816254c20c85d7106101d62e485af14ce36e2038c54b0bba16644fc406980a2251c0328069038a261c2e4831112da19dc2eb8255010a006c4b0874b07ea1e5a034c065130e006c4b085cb010e083407c4063930e01d44b085cb00e201444a386ab09fa067403180b51596262c480807908de01ec14b82c307120fc4282859300d101ee0438901130e04ac04e8645061e1d1c09b866711d501e60438051128e0c4c4c385cb0cee25b45e580290256135c187809c80c701d44b08071130e01444a3808712ea019c031896d00f201ec4c1841f1bce009c4808049071a0a440e58d0f0de6346203dc46b033a13f4189880d09ba1ed43dc85050efa104465284b3090901e64ba806312da01d40338051128e067427e831312c2261c03c8e5f0a0a26f43ac898a80f30e2c6f7841917962ef43b8406380ea019c0288947033a13f418989610d56261c3d2838b16f20e8420c87710f0a0f64031880d0256260c0ab80890a9e044470b81e501c202b203bc19d09fa1aac638830b07d9018e03a806712ea01444a386ab09c214140314075930e01444a38071003624042e6819d06261aac09685d5112e18ac4ba87610ade25b41c5837d16d212cc245407180ea37f40384075838a01ae035808680e3021c4c385c90c7a0b3c4c5406b85a20272032c987010e0176480809d0dd223aa028c98b01f223ac18e808705662ea448080510686) (ReplayFast.packedGroup 6 0x1bc057808f06a6127450c40118f3a0002004c0010bee000c0cc819d1a21000e00083130d520dbc0088009002a0ab400c845d0005006618980130ce1000e00083130d520dbc0088015055a002410f833f000632d467a8cd3005a05546718001094a00ea001c00106261aa41b78011002a0ab4004821f06d209cc01d8013067e32d467a8053003219b46108567001e127425282e10b7a20146ba8ce31c6a35c4001895d02ce10dc67081db00f50056000800900220c4c3548013002a00a422e801d0cda007c5c1856301ba07c400180810091007e000801500521aa4004831306de0074008800108ba1aa4336804901ba175c2bf8d16803b0054004805c802b0004354831306d20dbc00880091c86004c01d80151bde076459f40158002005400f880506261aa41b780090e1a0da47218013003a15bc347815d168a0eea00ec00100760c4c354836f0e1a18cc0304015800238541cd4011800217dc00086a90626140c00e812c801700043548010801317dc0004007800217dc000862b0d0622c4311839b0ad2000400a86870d0a00ec412849d04620fc40038009180a26041a7800b0426073200ecbd1023d004e000801d03f6193c261801308da1baa00ec64f098600ec6d885a70a9e0edc34486810d1a1a9c05f886f0ad215ac00e8e12802700045c38001098600840fd80730b4e08cc009803b054e0eac1cc85670f2a073416b8ea680430004261803b0cae004c2368b1f0cd61a24340868b0d1a0bb40678b77192600744cb80d0803f1a0c0f6401980b6009a00bc5a3004d003e27b800e802b19f4007400d87162da2000c051001a000400b854f0136071400a8c410026195402a87d50f3e18e42398059001e008c1da8df5004d005e0008025001e0054000802b038a196400b86a1009d005e02a87d50f3e3d5431c80910cf100560008e81003d00060438001002a006401085d7002e071473185c900f900862eb8017038a398c48b807d1146006c52f40179bda005a00cc001002a003401083b5002e245c0e28e63003201f2010c677002a003473185c901aa0ed432c82f114dd0056000800d1cc6310400a8021143a26e2010c01b03cd00560f380010092006c5488021002a288c4f189bf13d900866208a911cc63a8200ac0210b362792000cc4100020052011cb7d0651005602a87d50c722dec1944001988201543ea879f0c72006c04a8000801b008c249800d00662df401180490c7200543ea879f0652186c33b8a23171a295200ace6300aa08942bb853515be184400a40338036008e7328001038a0034024872d004600cc2e7803510d628aa01ac5cf006900ce53d8033163500d673180bc804701543ea800d0c72008c5208b1a8047173c04140218bba1682006c049004200d40118027005200040e28e630082011c48b8045115e12e40068aba808f00040e287430fb61b140698a2d145e22bc54b4045800207147318917115e2f1454e40418002071473187430faa1e7c0484023806a00a42fe8021000219641da85d7062a00a474f8023075e1af201ac0210092280c54240219cc61d0c3ed86c50092008414885d10c110086020801b0042398c3a187d50092196401a86ab0626067408d89ed122e22bc042873a806b003c73187430fa6365c2fe8045172627cc01a88c30141011602285fd058e003c73187430faa142c284804701a608e42e4884d13b60a6c145898d00f1011e022869d1cc61d0c3ed86c50152181a022ce630e861f4c6cb86410f4602a436189f28083006c06080218cfa17540108dfb0bf9008601084550baa0e746cd8513035213140a0853e804313c432c80210ea2232c1d480410ab624c420040418baa23441ee40218baa13c433e8659014e37ec17f8711038a175433e8e630e861f6c36287d50f3e11d432b86f5036e3184010855d0e660abc15e8d6b1756245a012c041004a1a8400f865708e600aa012c6a1004901062798833004a000451289b315962dc4279867d10663a9c00f402b80ca00046d989b301110096009801e8033023404540118056003a005c0110d060c4c00c82570016009200cc68300222aa418980450506010400c8120808b0264005811f069a3922020c6850d060a0c60281588023009400886850cfa1a04189815f06d6002c0254025823e006c5ae8009069e0d3401281e3089a31fa014c4fd0d5606744238c75003602d4014807700be1acc0d783b30082091471681e3019a31fc1998c8b0fe6150a020c02909fa211c00d86ab016a01dc3598c750c5632b4020803b0cd2047a020c01b0002018a014c6ab016a006c27e8c750bae01040148ded0002146403a4029908e037c27e8c75033a00a400582451c5a38e40ce81af0766078c63f8c8b0cc90106267803a806318bc7028c2680530c546104021804e15a43d785510a9e1b7a00fc00d010e007c50180171cc601fa00fc3a50baa005c0e28659004e17f400f8dfb009a03d415f401f90ae0e940e1801b092e007c018893511461c8c546401f803e3104177401f811612ec01b40178002005c04d859710ae114a00bc0010036398c01380170146027a00bc5fd000217546fd819d0c5a188c315862f04220df42a1849d0915005601384b91d660baa007c00f1286005405b803b0986259200ac015002e012200ac0151249005e00b847f003e104c06380b70076)) (q (ReplayFast.packedGroup 4 0x4c00480030022255c17a8923009200ec3348007010e1aa400581c5039623e44b58e7301ba003c3d589688017021c00980090022255c2e780148013310400e85d70022002c00680090716283c00c40098002000c17a89210bae00244ae864b010e0ac4235803b09660c6c2a5895e801b000400e85d7001600ec25985cf001a006600085d70076000c3348087003215c200ec0110092021c00e801f8072027200ec8f7013a0124043807117c223fa00cc1c5002b083404e4011800200ec0018669000e1aa405240098002004c0218001007e00ea001c0110012000433a80030316021c31e803b096614a400a80190b8e002c40285070a46257200cc0010006062c043863d007612cc5a740158002000c0c580870c7a00ec25980c516f62d3a004c00100220024328800303160c4c043863d007612cc354809d0cf614a44b180c51312240c10a8031025900460048003033a24d44bf80011162164c001819d0022179440289788023000c0ce867b010e18f400880eb12b500460008003033a19ec18980870c7a1aa4062803712f623f43f280b3042a0f643098bd88013000400488050be100260008003033a062c043863d007612cc004809d125a25fc33d852912c603145be8903007a0122004c001002200240018199062600ec35485ab100a) (q (ReplayFast.packedGroup 2 0x124000801714ee2dec0018087000a006c5074005862a175c33a802f0139000e0028009010e0274024800b0036000a005c67500e2177c0054005802600142e880090cea3224043833109aa01240e5806a8007000c49f400b80062512004c0031291001600188f2800300140004007802e173c53b40038002) (ReplayFast.packedGroup 1 0x26000c002800919120124566801b12c600040034009810e240c00f8048800b004c33a80031912)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32129 : (runProg 6 (evenMask 217) (s32129,get4 s32129 0) p32129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h64 h76 h78 h84 h90 h93 h99 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s32129 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,Z5260,Z977,Z977⟩,⟨Z1895,(R Z6364 u28 28),Z1895,Z1895⟩,(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4352,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5472 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2151,(R Z6688 u40 40),Z2151,Z2151⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z4782 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1458,(R Z5707 u127 127),Z1458,Z1458⟩,⟨(R u126 (R u78 Z2393 78) 126),Z7497,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3447⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6044,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u99 Z2645 99),Z7792,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4033 u12 12) u76 76) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1050,(R Z5308 u117 117),Z1050,Z1050⟩,⟨Z1951,Z6448,Z1951,Z1951⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z306 7),(R Z4455 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1210,(R (R Z5520 u93 93) u127 127),Z1210,Z1210⟩,⟨(R u107 Z2222 107),(R Z6813 u40 40),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z519 u43 43),(R (R Z4802 u12 12) u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1560,(R Z5773 u127 127),Z1560,Z1560⟩,⟨Z2461,Z7566,Z2461,Z2461⟩,Z3522⟩,⟨⟨Z811,(R (R Z5078 u84 84) u90 90),Z811,Z811⟩,⟨(R u114 Z1752 114),Z6128,(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u56 Z2684 56),Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4187 u84 84) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R (R Z5378 u90 90) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z6520,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z330 71),(R Z4648 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1312 u28 28),(R Z5564 u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2270 107),Z6879,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3331⟩,⟨⟨(R u78 Z680 78),(R (R Z4828 u12 12) u76 76),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1614,(R Z5868 u127 127),Z1614,Z1614⟩,⟨Z2503,(R Z7607 u40 40),Z2503,Z2503⟩,Z3589⟩,⟨⟨(R u65 Z856 65),(R (R Z5123 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,(R Z6216 u40 40),Z1833,Z1833⟩,Z2743,Z3827⟩⟩,⟨⟨⟨Z164,(R Z4272 u90 90),Z164,Z164⟩,⟨(R u7 Z1139 7),(R Z5426 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u120 120),Z6588,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1374,Z5636,Z1374,Z1374⟩,⟨(R Z2319 u46 46),(R Z7238 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3385⟩,⟨⟨(R u7 Z707 7),(R (R Z4857 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1651,Z5972,Z1651,Z1651⟩,⟨(R u114 Z2596 114),(R Z7723 u40 40),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3633⟩,⟨⟨Z938,Z5214,Z938,Z938⟩,⟨Z1858,Z6288,Z1858,Z1858⟩,(R u56 Z2828 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3992 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z986,Z5270,Z986,Z986⟩,⟨Z1919,Z6392,Z1919,Z1919⟩,(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨⟨(R Z269 u14 14),(R Z4371 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1187,Z5489,Z1187,Z1187⟩,⟨Z2167,Z6708,Z2167,Z2167⟩,(R u126 Z3201 126)⟩,⟨⟨Z436,(R (R (R Z4786 u12 12) u76 76) u90 90),Z436,Z436⟩,⟨(R Z1469 u30 30),(R Z5716 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2415,Z7510,Z2415,Z2415⟩,Z3471⟩,⟨⟨Z754,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),Z754,Z754⟩,⟨(R u65 Z1704 65),Z6060,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2649 99),Z7838,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3738⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4047 u12 12) u76 76) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5323 u90 90) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1963,Z6460,Z1963,Z1963⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z312 7),Z4508,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5528 u93 93) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2228 107),(R Z6829 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R Z4809 u12 12) u76 76) u117 117),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1569,(R Z5788 u127 127),Z1569,Z1569⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7584,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3531⟩,⟨⟨(R u1 Z825 1),(R Z5095 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u114 Z1757 114),Z6160,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u114 Z2695 114),Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4197 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,(R Z5395 u90 90),Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z6532,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3031 57)⟩,⟨⟨Z334,(R Z4715 u117 117),Z334,Z334⟩,⟨Z1352,(R (R Z5577 u93 93) u117 117),Z1352,Z1352⟩,⟨(R u107 Z2276 107),Z6957,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3351⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1634,Z5890,Z1634,Z1634⟩,⟨Z2507,Z7628,Z2507,Z2507⟩,Z3596⟩,⟨⟨Z869,(R (R Z5144 u84 84) u117 117),Z869,Z869⟩,⟨(R u99 Z1845 99),Z6236,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u62 (R u56 Z2774 56) 62),Z3833⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4299 u90 90) u117 117),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1146 7),Z5432,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6608,Z2083,Z2083⟩,Z3117⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1388,(R Z5659 u117 117),Z1388,Z1388⟩,⟨Z2342,Z7308,Z2342,Z2342⟩,Z3413⟩,⟨⟨(R u7 Z716 7),(R (R Z4863 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1655,Z5988,Z1655,Z1655⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z7737 u28 28),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3661⟩,⟨⟨Z943,(R Z5224 u93 93),Z943,Z943⟩,⟨Z1862,Z6304,Z1862,Z1862⟩,Z2836,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4008 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1024,Z5285,Z1024,Z1024⟩,⟨(R Z1923 u117 117),(R Z6409 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u78 Z287 78),(R Z4392 u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u56 Z1195 56),(R Z5502 u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2183 u122 122),(R Z6796 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u78 Z473 78),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u126 Z1541 126),(R Z5731 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2427 u43 43),Z7518,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3500⟩,⟨⟨(R Z782 u14 14),(R Z5061 u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1735 u50 50),(R Z6084 u40 40),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2661,Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4128 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1080,(R Z5345 u90 90),Z1080,Z1080⟩,⟨Z1975,Z6484,Z1975,Z1975⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z317 7),Z4548,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R (R Z5538 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2238 107),Z6838,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3319⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4815 u12 12) u76 76) u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1579,(R Z5833 u117 117),Z1579,Z1579⟩,⟨Z2490,(R Z7591 u28 28),Z2490,Z2490⟩,Z3563⟩,⟨⟨(R u65 Z840 65),(R (R Z5101 u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z6180,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,Z2723,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4221,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,(R (R Z5402 u90 90) u127 127),Z1125,Z1125⟩,⟨Z2058,(R (R Z6551 u28 28) u40 40),Z2058,Z2058⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z339 7),(R Z4732 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1360,Z5588,Z1360,Z1360⟩,⟨(R Z2294 u76 76),Z6990,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3357⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1639,Z5918,Z1639,Z1639⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7641,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3611⟩,⟨⟨(R u114 Z909 114),(R (R Z5171 u84 84) u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u99 Z1849 99),Z6252,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u62 (R u56 Z2787 56) 62),Z3854⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4311 u90 90) u127 127),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),Z5441,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6660,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,Z5680,Z1392,Z1392⟩,⟨(R u126 Z2377 126),Z7393,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3424⟩,⟨⟨(R u7 Z723 7),(R (R Z4878 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z6008,Z1659,Z1659⟩,⟨(R (R u114 Z2612 114) u122 122),(R (R Z7754 u28 28) u40 40),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3671⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5239,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1871,Z6320,Z1871,Z1871⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4020 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,Z5296,Z1044,Z1044⟩,⟨(R (R Z1945 u40 40) u46 46),Z6428,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u78 Z293 78),(R Z4416 u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u56 Z1200 56),(R Z5513 u93 93),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2188 u122 122),Z6805,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3229⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4797 u12 12) u76 76) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1554,(R Z5748 u117 117),Z1554,Z1554⟩,⟨(R u107 Z2438 107),(R Z7541 u40 40),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3512⟩,⟨⟨(R u78 Z798 78),(R Z5068 u84 84),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u114 Z1746 114),Z6108,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u56 Z2673 56),Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4172 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),(R Z5363 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1993 7),Z6500,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z322 71),(R Z4636 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5546 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,Z6854,Z2256,Z2256⟩,Z3323⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5848 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2498,(R Z7595 u28 28),Z2498,Z2498⟩,Z3570⟩,⟨⟨(R u65 Z849 65),(R (R Z5110 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z6195 u28 28),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,Z2735,Z3808⟩⟩,⟨⟨⟨Z141,(R Z4251 u127 127),Z141,Z141⟩,⟨Z1129,(R Z5419 u93 93),Z1129,Z1129⟩,⟨Z2071,(R Z6568 u28 28),Z2071,Z2071⟩,Z3071⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1369,Z5615,Z1369,Z1369⟩,⟨Z2310,(R Z7135 u28 28),Z2310,Z2310⟩,Z3376⟩,⟨⟨(R u78 Z702 78),(R (R Z4851 u12 12) u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1643,Z5956,Z1643,Z1643⟩,⟨(R u114 Z2587 114),(R Z7688 u28 28),(R u114 Z2587 114),(R u114 Z2587 114)⟩,Z3616⟩,⟨⟨Z922,(R (R Z5192 u84 84) u127 127),Z922,Z922⟩,⟨(R u99 Z1854 99),Z6264,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u126 Z2818 126),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4319,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5460 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6673 u40 40),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z415 65),(R (R Z4774 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5692 u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2386 126),Z7490,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3441⟩,⟨⟨(R u71 Z739 71),(R (R Z4884 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6024,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2631,(R (R Z7762 u28 28) u40 40),Z2631,Z2631⟩,Z3707⟩,⟨⟨Z971,Z5251,Z971,Z971⟩,⟨Z1885,Z6348,Z1885,Z1885⟩,(R (R Z2876 u120 120) u127 127),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3983 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R Z5264 u117 117),Z980,Z980⟩,⟨Z1897,Z6368,Z1897,Z1897⟩,(R (R u56 Z2900 56) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4356 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1177,Z5483,Z1177,Z1177⟩,⟨(R Z2157 u46 46),Z6696,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,Z5709,Z1459,Z1459⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7499,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3449⟩,⟨⟨(R u71 Z748 71),(R (R Z4896 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6048,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2646,(R Z7808 u40 40),Z2646,Z2646⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4035 u12 12) u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),(R (R Z5309 u117 117) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1954,Z6452,Z1954,Z1954⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z308 7),(R Z4467 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1222,(R Z5521 u93 93),Z1222,Z1222⟩,⟨(R u107 (R u99 Z2223 99) 107),Z6814,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z531,(R (R Z4803 u12 12) u76 76),Z531,Z531⟩,⟨Z1564,(R Z5779 u117 117),Z1564,Z1564⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7568 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3524⟩,⟨⟨(R u1 Z814 1),(R (R Z5081 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1754 114),Z6136,(R u114 Z1754 114),(R u114 Z1754 114)⟩,(R u56 Z2685 56),Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4188 u84 84) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z5381 u90 90) u127 127),Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z6524,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z331 71),(R Z4660 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1313 u30 30),(R (R Z5565 u93 93) u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u107 Z2271 107),Z6880,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3333⟩,⟨⟨(R u78 Z681 78),(R (R Z4830 u12 12) u76 76),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5871 u117 117) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2504,(R Z7623 u40 40),Z2504,Z2504⟩,Z3591⟩,⟨⟨Z859,(R (R Z5126 u84 84) u127 127),Z859,Z859⟩,⟨Z1834,Z6224,Z1834,Z1834⟩,Z2744,Z3828⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4284 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1141 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),Z6592,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3102⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1375,(R (R Z5649 u117 117) u127 127),Z1375,Z1375⟩,⟨(R Z2320 u46 46),(R (R Z7252 u28 28) u40 40),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3386⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1652,Z5976,Z1652,Z1652⟩,⟨(R u114 Z2598 114),Z7728,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3635⟩,⟨⟨Z940,(R Z5218 u117 117),Z940,Z940⟩,⟨Z1859,Z6292,Z1859,Z1859⟩,(R u56 Z2829 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z3995 u12 12) u76 76) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z989,(R Z5273 u117 117),Z989,Z989⟩,⟨(R Z1920 u117 117),Z6400,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z2935 57)⟩,⟨⟨Z270,(R Z4372 u93 93),Z270,Z270⟩,⟨(R u56 Z1189 56),(R Z5490 u117 117),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2171,Z6712,Z2171,Z2171⟩,(R u126 Z3202 126)⟩,⟨⟨Z440,(R (R (R Z4787 u12 12) u76 76) u90 90),Z440,Z440⟩,⟨(R Z1470 u30 30),Z5727,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2417,(R Z7512 u28 28),Z2417,Z2417⟩,Z3472⟩,⟨⟨Z758,(R (R (R Z4903 u12 12) u76 76) u127 127),Z758,Z758⟩,⟨Z1712,(R Z6064 u28 28),Z1712,Z1712⟩,⟨(R u99 Z2651 99),(R Z7844 u40 40),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3739⟩⟩,⟨⟨⟨Z35,(R Z4123 u84 84),Z35,Z35⟩,⟨Z1076,(R (R Z5326 u90 90) u127 127),Z1076,Z1076⟩,⟨Z1966,Z6472,Z1966,Z1966⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z314 7),Z4528,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5534 u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6830,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,(R u126 Z3306 126)⟩,⟨⟨Z599,(R (R Z4811 u12 12) u76 76),Z599,Z599⟩,⟨Z1574,Z5818,Z1574,Z1574⟩,⟨Z2482,Z7586,Z2482,Z2482⟩,Z3545⟩,⟨⟨(R u1 Z827 1),(R Z5097 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u114 Z1758 114),Z6168,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u114 Z2706 114),Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4200 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,(R Z5398 u90 90),Z1121,Z1121⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6536 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z335 7),(R Z4716 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1353,(R (R Z5580 u93 93) u127 127),Z1353,Z1353⟩,⟨Z2279,(R Z6961 u28 28),Z2279,Z2279⟩,Z3352⟩,⟨⟨(R u78 Z691 78),(R (R Z4839 u12 12) u76 76),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1635,Z5894,Z1635,Z1635⟩,⟨(R u57 Z2518 57),Z7632,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3608⟩,⟨⟨Z875,(R (R Z5153 u84 84) u117 117),Z875,Z875⟩,⟨(R u99 Z1846 99),Z6240,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u62 Z2780 62),Z3835⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4300 u90 90) u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1148 7),Z5435,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z6612 u40 40),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3118 u122 122)⟩,⟨⟨Z387,(R (R (R Z4766 u12 12) u76 76) u84 84),Z387,Z387⟩,⟨Z1389,(R Z5662 u127 127),Z1389,Z1389⟩,⟨Z2344,Z7309,Z2344,Z2344⟩,Z3415⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1656,(R Z5992 u28 28),Z1656,Z1656⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z7739 u28 28),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3663⟩,⟨⟨Z954,(R Z5227 u93 93),Z954,Z954⟩,⟨Z1863,Z6308,Z1863,Z1863⟩,Z2837,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4011 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1027,(R Z5288 u117 117),Z1027,Z1027⟩,⟨Z1924,(R Z6411 u28 28),Z1924,Z1924⟩,(R u57 Z2939 57)⟩,⟨⟨(R u78 Z288 78),(R (R Z4405 u93 93) u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1196,(R (R Z5505 u117 117) u127 127),Z1196,Z1196⟩,⟨(R Z2185 u122 122),Z6797,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u78 Z484 78),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5734 u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2428 107),Z7520,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3501⟩,⟨⟨(R Z783 u12 12),(R Z5062 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1736 u50 50),Z6092,(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2666,Z3753⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4132 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R (R Z5348 u90 90) u117 117),Z1082,Z1082⟩,⟨Z1976,Z6488,Z1976,Z1976⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z318 71),(R Z4551 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R (R Z5541 u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,(R Z6839 u28 28),Z2242,Z2242⟩,Z3320⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4818 u12 12) u76 76) u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1584,(R (R Z5834 u117 117) u127 127),Z1584,Z1584⟩,⟨Z2491,(R (R Z7592 u28 28) u40 40),Z2491,Z2491⟩,Z3564⟩,⟨⟨(R u65 Z843 65),(R (R Z5102 u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1797 99),Z6184,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2729,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,(R (R Z5413 u90 90) u117 117),Z1126,Z1126⟩,⟨Z2061,(R (R Z6552 u28 28) u40 40),Z2061,Z2061⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z5591,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,(R (R Z6996 u28 28) u40 40),Z2295,Z2295⟩,Z3372⟩,⟨⟨(R u78 Z699 78),(R (R Z4847 u12 12) u76 76),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1640,Z5930,Z1640,Z1640⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7646 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3613⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5183 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u99 Z1850 99),(R Z6255 u28 28),(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u62 Z2792 62),Z3858⟩⟩,⟨⟨⟨Z194,(R (R Z4312 u90 90) u127 127),Z194,Z194⟩,⟨(R u71 Z1163 71),(R Z5442 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6664,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3124⟩,⟨⟨(R u1 Z402 1),(R (R Z4771 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1393,(R Z5683 u117 117),Z1393,Z1393⟩,⟨(R u126 Z2380 126),(R Z7413 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3425⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z6012 u40 40),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R (R Z7759 u28 28) u40 40),Z2613,Z2613⟩,Z3672⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5243 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1874,Z6328,Z1874,Z1874⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4023 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R Z5297 u127 127),Z1046,Z1046⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6432 u40 40),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u57 Z2944 57)⟩,⟨⟨Z296,(R (R Z4419 u93 93) u127 127),Z296,Z296⟩,⟨(R u56 Z1201 56),(R Z5514 u93 93),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z6807,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,Z3230⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1555,(R (R Z5749 u117 117) u127 127),Z1555,Z1555⟩,⟨(R u107 Z2440 107),(R Z7557 u40 40),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3517⟩,⟨⟨(R u78 Z799 78),(R (R Z5069 u84 84) u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1749,Z6112,Z1749,Z1749⟩,Z2675,Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4176 u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1100 u30 30),(R Z5365 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1997 7),Z6504,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z324 71),Z4643,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5547 u93 93) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2259,(R Z6858 u40 40),Z2259,Z2259⟩,Z3324⟩,⟨⟨(R u78 Z632 78),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5849 u117 117) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2500,(R Z7596 u28 28),Z2500,Z2500⟩,Z3572⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6196 u28 28),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z2738,Z3809⟩⟩,⟨⟨⟨Z160,(R Z4256 u90 90),Z160,Z160⟩,⟨(R u7 Z1132 7),(R Z5420 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,Z6572,Z2074,Z2074⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1370,(R Z5616 u127 127),Z1370,Z1370⟩,⟨Z2313,Z7168,Z2313,Z2313⟩,Z3378⟩,⟨⟨(R u78 Z703 78),(R (R Z4852 u12 12) u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1646,Z5960,Z1646,Z1646⟩,⟨(R u114 Z2589 114),(R (R Z7692 u28 28) u40 40),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3617⟩,⟨⟨Z924,(R Z5195 u90 90),Z924,Z924⟩,⟨Z1855,Z6272,Z1855,Z1855⟩,Z2825,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4328,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5463 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R Z6680 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u65 Z418 65),(R (R Z4776 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5698 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2388 126),(R Z7491 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3443⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z6028,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z7764 u28 28),Z2635,Z2635⟩,Z3708⟩,⟨⟨Z973,Z5256,Z973,Z973⟩,⟨Z1888,Z6352,Z1888,Z1888⟩,(R (R Z2877 u117 117) u127 127),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3984 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z982,Z5266,Z982,Z982⟩,⟨Z1902,Z6380,Z1902,Z1902⟩,(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨⟨Z247,Z4364,Z247,Z247⟩,⟨Z1182,(R Z5484 u117 117),Z1182,Z1182⟩,⟨(R Z2159 u46 46),Z6700,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z5710,Z1461,Z1461⟩,⟨Z2401,Z7500,Z2401,Z2401⟩,Z3469⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6052,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2647 99),(R Z7810 u40 40),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4036 u12 12) u76 76) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5312 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1957,(R Z6455 u28 28),Z1957,Z1957⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z309 7),Z4473,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1229 u84 84),(R Z5522 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6816,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u107 Z535 107),(R (R Z4805 u12 12) u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1566,(R Z5782 u127 127),Z1566,Z1566⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7578 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3525⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 Z1755 114),Z6148,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2686,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4191 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R Z5392 u90 90),Z1114,Z1114⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6525,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z332 71),(R Z4672 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5567 u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2273 107),Z6883,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3335⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5874,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2505,(R Z7625 u40 40),Z2505,Z2505⟩,Z3593⟩,⟨⟨Z864,(R (R Z5134 u84 84) u117 117),Z864,Z864⟩,⟨Z1838,Z6228,Z1838,Z1838⟩,Z2745,Z3829⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4288 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5429 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u120 120),Z6596,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3115⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1376,(R Z5652 u127 127),Z1376,Z1376⟩,⟨Z2336,(R Z7255 u28 28),Z2336,Z2336⟩,Z3388⟩,⟨⟨(R u7 Z713 7),(R (R Z4860 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1653,Z5980,Z1653,Z1653⟩,⟨(R u114 Z2599 114),Z7732,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3641⟩,⟨⟨Z941,(R Z5221 u127 127),Z941,Z941⟩,⟨Z1860,Z6296,Z1860,Z1860⟩,(R u56 Z2830 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3996 u12 12) u76 76) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z992 u28 28),Z5275,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1921 u117 117),Z6404,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u78 Z284 78),(R Z4379 u93 93),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1193,(R Z5493 u127 127),Z1193,Z1193⟩,⟨Z2173,Z6793,Z2173,Z2173⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R Z1471 u30 30),(R Z5728 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2423 u43 43),Z7513,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3488⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z5059 u84 84) u93 93),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1723,Z6068,Z1723,Z1723⟩,⟨(R u99 Z2656 99),(R Z7845 u40 40),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4124 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1077,Z1077⟩,⟨Z1971,(R Z6476 u40 40),Z1971,Z1971⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z315 7),(R Z4539 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5535 u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6835,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z615,(R (R (R Z4812 u12 12) u76 76) u127 127),Z615,Z615⟩,⟨Z1577,(R Z5819 u117 117),Z1577,Z1577⟩,⟨Z2488,(R Z7588 u28 28),Z2488,Z2488⟩,Z3546⟩,⟨⟨(R u1 Z828 1),(R (R Z5098 u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1760,Z6172,Z1760,Z1760⟩,(R (R Z2717 u84 84) u120 120),Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4201,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,(R (R Z5399 u90 90) u117 117),Z1123,Z1123⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6548 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z4719 u117 117) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1358,Z1358⟩,⟨Z2282,Z6976,Z2282,Z2282⟩,Z3353⟩,⟨⟨(R u78 Z692 78),(R (R Z4842 u12 12) u76 76),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1637,Z5902,Z1637,Z1637⟩,⟨(R Z2530 u50 50),Z7637,(R Z2530 u50 50),(R Z2530 u50 50)⟩,Z3609⟩,⟨⟨(R Z887 u50 50),(R (R Z5168 u84 84) u117 117),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u99 Z1847 99),Z6244,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u62 Z2781 62),Z3840⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4307 u90 90),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z5436,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6628,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R Z5668 u117 117),Z1390,Z1390⟩,⟨Z2345,(R Z7322 u28 28),Z2345,Z2345⟩,Z3420⟩,⟨⟨(R u7 Z720 7),(R (R Z4866 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1657,Z5996,Z1657,Z1657⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7740 u28 28),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3666⟩,⟨⟨Z958,(R (R Z5231 u93 93) u117 117),Z958,Z958⟩,⟨Z1864,(R Z6312 u28 28),Z1864,Z1864⟩,Z2839,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4012 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z5290,Z1032,Z1032⟩,⟨Z1931,(R Z6412 u28 28),Z1931,Z1931⟩,(R u57 Z2940 57)⟩,⟨⟨(R u78 Z290 78),(R (R Z4407 u93 93) u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u56 Z1197 56),(R Z5508 u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2186 u122 122),Z6802,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4794 u12 12) u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5737 u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u107 Z2432 107),Z7521,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3503⟩,⟨⟨(R u78 Z787 78),(R Z5065 u84 84),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u114 Z1741 114),Z6100,(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R u56 Z2671 56),Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4136 u84 84) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1083,(R Z5356 u90 90),Z1083,Z1083⟩,⟨Z1977,Z6492,Z1977,Z1977⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z320 71),Z4584,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R Z5543 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,(R (R Z6843 u28 28) u40 40),Z2253,Z2253⟩,Z3321⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4819 u12 12) u76 76) u93 93),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1585,(R Z5843 u117 117),Z1585,Z1585⟩,⟨Z2495,(R Z7593 u28 28),Z2495,Z2495⟩,Z3566⟩,⟨⟨(R u65 Z845 65),(R (R Z5104 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6188,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,Z2731,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4247,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1127,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1127,Z1127⟩,⟨Z2067,(R Z6560 u28 28),Z2067,Z2067⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),Z5596,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2306,Z7032,Z2306,Z2306⟩,Z3373⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1641,Z5942,Z1641,Z1641⟩,⟨(R u121 Z2547 121),(R Z7650 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3614⟩,⟨⟨Z917,(R (R Z5188 u84 84) u117 117),Z917,Z917⟩,⟨(R u99 Z1851 99),(R Z6256 u28 28),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u126 (R u114 Z2815 114) 126),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4313 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),Z5456,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6668,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u1 Z404 1),(R (R Z4772 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1427,(R Z5686 u127 127),Z1427,Z1427⟩,⟨(R u126 Z2382 126),(R (R Z7448 u28 28) u40 40),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3427⟩,⟨⟨(R u71 Z733 71),(R (R Z4881 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1677 1),Z6016,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2620,(R (R Z7760 u28 28) u40 40),Z2620,Z2620⟩,Z3675⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5246 u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1876,(R Z6332 u40 40),Z1876,Z1876⟩,(R (R Z2874 u117 117) u120 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4024 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1047,(R Z5303 u117 117),Z1047,Z1047⟩,⟨(R Z1949 u46 46),Z6440,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z4420 u93 93) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u56 Z1202 56),(R (R Z5517 u93 93) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z6808 u28 28),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,Z3231⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R (R Z4799 u12 12) u76 76) u93 93),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1557,(R Z5764 u117 117),Z1557,Z1557⟩,⟨(R Z2451 u127 127),Z7562,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3519⟩,⟨⟨(R u78 Z800 78),(R Z5071 u84 84),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u114 Z1750 114),Z6120,(R u114 Z1750 114),(R u114 Z1750 114)⟩,Z2676,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4183 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1101 u30 30),(R Z5374 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2007 71),Z6512,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z325 71),Z4644,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5561 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6874 u40 40),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3325⟩,⟨⟨(R Z651 u93 93),(R (R Z4826 u12 12) u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5852 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2501,Z7601,Z2501,Z2501⟩,Z3574⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z6200,Z1818,Z1818⟩,Z2740,Z3823⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4260 u90 90) u93 93),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5421 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u120 120),Z6580,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,(R Z5628 u117 117),Z1372,Z1372⟩,⟨(R Z2316 u46 46),Z7203,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3382⟩,⟨⟨(R u78 Z704 78),(R (R Z4854 u12 12) u76 76),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1649,Z5964,Z1649,Z1649⟩,⟨(R u114 Z2590 114),(R Z7695 u28 28),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3619⟩,⟨⟨Z926,(R Z5201 u90 90),Z926,Z926⟩,⟨Z1856,(R Z6276 u40 40),Z1856,Z1856⟩,(R u56 Z2826 56),Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4340,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),Z5468,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z6683 u40 40),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z4777 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5701 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z7492,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3445⟩,⟨⟨(R u71 Z742 71),(R (R Z4887 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z6036,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2642 99),(R Z7765 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3710⟩,⟨⟨Z974,(R Z5257 u127 127),Z974,Z974⟩,⟨Z1893,Z6356,Z1893,Z1893⟩,(R u56 Z2882 56),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z983,(R Z5267 u127 127),Z983,Z983⟩,⟨Z1908,(R Z6384 u40 40),Z1908,Z1908⟩,(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨⟨(R Z268 u14 14),(R Z4369 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1184,(R Z5487 u127 127),Z1184,Z1184⟩,⟨(R Z2161 u46 46),Z6704,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,(R Z5713 u117 117),Z1464,Z1464⟩,⟨Z2404,Z7503,Z2404,Z2404⟩,Z3470⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z6056,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,Z7813,Z2648,Z2648⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4044 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5320 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1962,(R Z6456 u28 28),Z1962,Z1962⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z311 7),Z4496,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5525 u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6817,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u107 Z538 107),(R (R Z4806 u12 12) u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1568,(R (R Z5785 u117 117) u127 127),Z1568,Z1568⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7579,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3527⟩,⟨⟨(R u1 Z823 1),(R (R Z5088 u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R Z6152 u40 40),Z1756,Z1756⟩,(R u114 Z2694 114),Z3769⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4192 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,(R (R Z5393 u90 90) u117 117),Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z6528,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4704,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1341,(R (R Z5568 u93 93) u117 117),Z1341,Z1341⟩,⟨(R u107 Z2274 107),Z6918,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3341⟩,⟨⟨(R u78 Z684 78),(R (R Z4836 u12 12) u76 76),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5886,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2506,(R Z7626 u40 40),Z2506,Z2506⟩,Z3594⟩,⟨⟨Z866,(R Z5140 u84 84),Z866,Z866⟩,⟨(R Z1844 u40 40),Z6232,(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2772,Z3830⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4296 u90 90),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5430 u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u120 120),Z6600,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3116⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1384,Z5656,Z1384,Z1384⟩,⟨Z2339,Z7288,Z2339,Z2339⟩,Z3412⟩,⟨⟨(R u7 Z714 7),(R (R Z4861 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1654,Z5984,Z1654,Z1654⟩,⟨(R u114 Z2602 114),(R (R Z7736 u28 28) u40 40),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3656⟩,⟨⟨Z942,(R Z5222 u93 93),Z942,Z942⟩,⟨Z1861,Z6300,Z1861,Z1861⟩,(R u56 Z2833 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4004 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5276 u127 127),Z1023,Z1023⟩,⟨(R Z1922 u117 117),Z6408,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z2937 57)⟩,⟨⟨Z286,(R Z4380 u93 93),Z286,Z286⟩,⟨Z1194,(R Z5499 u117 117),Z1194,Z1194⟩,⟨Z2177,Z6795,Z2177,Z2177⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R (R Z4789 u12 12) u76 76) u90 90),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R Z1472 u30 30),Z5730,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2425,Z7514,Z2425,Z2425⟩,Z3498⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5060 u84 84),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1734,Z6080,Z1734,Z1734⟩,⟨(R u99 Z2658 99),Z7851,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4127 u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z5341 u90 90),Z1079,Z1079⟩,⟨Z1974,Z6480,Z1974,Z1974⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z316 7),(R Z4540 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R Z5537 u93 93),Z1235,Z1235⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6837,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3318⟩,⟨⟨Z618,(R (R (R Z4814 u12 12) u76 76) u93 93),Z618,Z618⟩,⟨Z1578,(R Z5828 u117 117),Z1578,Z1578⟩,⟨Z2489,(R Z7589 u28 28),Z2489,Z2489⟩,Z3548⟩,⟨⟨(R u1 Z830 1),(R Z5100 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z6176,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,Z2722,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4203,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R Z5401 u90 90),Z1124,Z1124⟩,⟨(R u71 Z2023 71),(R (R Z6549 u28 28) u40 40),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 Z337 7),(R Z4731 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1359,(R (R Z5586 u93 93) u127 127),Z1359,Z1359⟩,⟨Z2285,Z6980,Z2285,Z2285⟩,Z3355⟩,⟨⟨(R u78 Z693 78),(R (R Z4844 u12 12) u76 76),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1638,Z5910,Z1638,Z1638⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7638 u40 40),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3610⟩,⟨⟨(R u114 Z897 114),(R Z5170 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u99 Z1848 99),Z6248,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u62 (R u56 Z2786 56) 62),Z3841⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4308 u90 90),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R Z5439 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z6656 u40 40),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R Z5671 u127 127),Z1391,Z1391⟩,⟨Z2346,(R Z7360 u28 28),Z2346,Z2346⟩,Z3422⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1658,Z6000,Z1658,Z1658⟩,⟨(R (R u114 Z2611 114) u122 122),(R (R Z7743 u28 28) u40 40),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3670⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5234 u93 93) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1870,Z6316,Z1870,Z1870⟩,Z2842,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4019 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,(R Z5294 u117 117),Z1038,Z1038⟩,⟨Z1934,Z6416,Z1934,Z1934⟩,(R u57 Z2941 57)⟩,⟨⟨(R u78 Z291 78),(R (R Z4408 u93 93) u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1199,(R Z5510 u93 93),Z1199,Z1199⟩,⟨(R Z2187 u122 122),Z6804,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3228⟩,⟨⟨Z493,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z493,Z493⟩,⟨Z1553,(R Z5743 u117 117),Z1553,Z1553⟩,⟨(R u107 Z2434 107),(R (R Z7526 u28 28) u40 40),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3505⟩,⟨⟨(R u78 Z788 78),(R Z5066 u84 84),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u114 Z1744 114),Z6104,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u56 Z2672 56),Z3755⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4139 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5362 u90 90) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z6496 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u71 Z321 71),Z4624,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z5544 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,(R Z6846 u28 28),Z2254,Z2254⟩,Z3322⟩,⟨⟨Z625,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),Z625,Z625⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5846 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2497,(R Z7594 u28 28),Z2497,Z2497⟩,Z3568⟩,⟨⟨(R u65 Z847 65),(R (R Z5107 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6192,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,Z2732,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4248,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,(R Z5418 u93 93),Z1128,Z1128⟩,⟨Z2069,(R Z6564 u28 28),Z2069,Z2069⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1368,Z5610,Z1368,Z1368⟩,⟨Z2308,(R Z7097 u28 28),Z2308,Z2308⟩,Z3375⟩,⟨⟨(R u78 Z701 78),(R (R Z4849 u12 12) u76 76),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1642,Z5950,Z1642,Z1642⟩,⟨(R u121 Z2548 121),Z7683,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615⟩,⟨⟨Z919,(R (R (R Z5189 u84 84) u117 117) u127 127),Z919,Z919⟩,⟨(R u99 Z1852 99),Z6260,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u126 (R u114 Z2816 114) 126),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4316 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),Z5459,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6672,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u1 Z405 1),(R (R Z4773 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5689 u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7489,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3428⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1678 1),Z6020,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2626,(R (R Z7761 u28 28) u40 40),Z2626,Z2626⟩,Z3677⟩,⟨⟨(R Z969 u67 67),Z5248,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1879,Z6340,Z1879,Z1879⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4031 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,Z5305,Z1049,Z1049⟩,⟨(R (R Z1950 u40 40) u46 46),Z6444,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z305 7),Z4427,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1203,(R Z5519 u93 93),Z1203,Z1203⟩,⟨(R u107 Z2221 107),Z6809,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4801 u12 12) u76 76),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1558,(R Z5770 u117 117),Z1558,Z1558⟩,⟨Z2454,Z7563,Z2454,Z2454⟩,Z3521⟩,⟨⟨(R Z809 u76 76),(R (R Z5072 u84 84) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1751,Z6124,Z1751,Z1751⟩,(R u56 Z2683 56),Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4184 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R Z5375 u90 90),Z1103,Z1103⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6516 u40 40),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3018⟩,⟨⟨(R u71 Z326 71),(R Z4645 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5562 u93 93) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2269 107),(R Z6876 u40 40),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3326⟩,⟨⟨(R u78 Z679 78),(R (R Z4827 u12 12) u76 76),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1606,(R Z5864 u117 117),Z1606,Z1606⟩,⟨Z2502,Z7603,Z2502,Z2502⟩,Z3575⟩,⟨⟨(R u65 Z854 65),(R Z5119 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1832,Z6212,Z1832,Z1832⟩,Z2741,Z3826⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4263 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5423 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2078,(R Z6584 u40 40),Z2078,Z2078⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1373,(R Z5631 u127 127),Z1373,Z1373⟩,⟨(R Z2318 u46 46),(R Z7217 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3384⟩,⟨⟨Z705,(R (R (R Z4855 u12 12) u76 76) u117 117),Z705,Z705⟩,⟨Z1650,Z5968,Z1650,Z1650⟩,⟨(R u114 Z2592 114),Z7703,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3620⟩,⟨⟨Z932,(R (R Z5207 u90 90) u127 127),Z932,Z932⟩,⟨Z1857,Z6284,Z1857,Z1857⟩,(R u56 Z2827 56),Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4344,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5469 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z6684 u40 40),Z2136,Z2136⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5704 u117 117) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2391 126),(R Z7496 u40 40),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3446⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z6040,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,(R Z7768 u28 28),Z2643,Z2643⟩,Z3713⟩,⟨⟨Z976,Z5258,Z976,Z976⟩,⟨Z1894,Z6360,Z1894,Z1894⟩,(R u56 Z2885 56),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32129 ok32129)
