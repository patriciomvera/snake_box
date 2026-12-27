import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s37041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 57349) (lf 57349)) (node (lf 1008911880453079184) (lf 136349911810076) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161633475) (lf 123152416636980) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 8781541966586139164680) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 900799099506311300) (lf 3473789) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234467) (lf 13691076684) (lf 11611234467) (lf 11611234467)) (node (lf 1495254455082893324) (lf 1008911878103760960) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7449944113) (lf 6493974571253223391252) (lf 7449944113) (lf 7449944113))) (node (node (lf 10805715085) (lf 85770362912779) (lf 10805715085) (lf 10805715085)) (node (lf 3288670225) (lf 109955995041832) (lf 3288670225) (lf 3288670225)) (node (lf 16577667271) (lf 116556689129556) (lf 16577667271) (lf 16577667271)) (node (lf 1941725) (lf 7305676353091263610912) (lf 1941725) (lf 1941725))) (node (node (lf 1279039888305635348) (lf 1008916274136809479) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104466222497946) (lf 8265042159511796252716) (lf 104466222497946) (lf 104466222497946)) (node (lf 12913153249393756454942) (lf 5903633718300100444168) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473693) (lf 7453376411968333201450) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 109962706092076) (lf 12013887651) (lf 12013887651)) (node (lf 12027628456416746422278) (lf 7822338321638029361206) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755017) (lf 7969660049559096819724) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017446539126980612) (lf 136348502523915) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 136354475212896) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 9150539933640156676168) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 8560054943508725055508) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 864785690750451719) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 954873077803057192) (lf 1466531) (lf 1466531)) (node (lf 53332287332425) (lf 1117015861346893920) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 6494019616045590200356) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 112159246762060) (lf 103914386137229) (lf 103914386137229)) (node (lf 96114251527134608588390430) (lf 9150566939844758159404) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025212121) (lf 6051252706886319079432) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326247) (lf 8781695110963702595632) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3539303) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 16643981364) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 981884782781349942) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261412394) (lf 7969714092754625363980) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 385031) (lf 13422878792) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 7527046286976412385308) (lf 1433647) (lf 1433647)) (node (lf 794697) (lf 8265096220299510841420) (lf 794697) (lf 794697)) (node (lf 8121147447) (lf 7305631311597431685142) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771907383428) (lf 136348502523956) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091751) (lf 119853881704488) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 101165002874900) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 8781623046772594769956) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 119855828156506) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421881) (lf 1116992771199516724) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181459491) (lf 8560027915313891016712) (lf 7181459491) (lf 7181459491)) (node (lf 3506485) (lf 8781560015069509140550) (lf 3506485) (lf 3506485)))) (node (node (node (lf 188423) (lf 3473779) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 126456722931776) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044953874296258696) (lf 8486421113790339317824) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8523735143) (lf 891813890684928012) (lf 8523735143) (lf 8523735143))) (node (node (lf 1433759) (lf 1106026) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 981870487788011548) (lf 12819226795) (lf 12819226795)) (node (lf 1531287650886656082) (lf 1035940072937799756) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 141303956185305) (lf 6272613645666841002010) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 1116992772475125814) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 94565113954348) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 8559919828922833928200) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 7305766428382346068006) (lf 3227925) (lf 3227925))) (node (node (lf 10625612834976808796176) (lf 136347495776267) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602264933595545776) (lf 981896874993221684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 56631493189671) (lf 8560081958509419560968) (lf 56631493189671) (lf 56631493189671)) (lf 3547567)))) (node (node (node (node (lf 548869) (lf 3391829) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 12214255656) (lf 2885984291) (lf 2885984291)) (node (lf 1679555) (lf 1117019159478976564) (lf 1679555) (lf 1679555)) (node (lf 131407143297191) (lf 8781695088973470040072) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 123159530176596) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738445) (lf 105561572851776) (lf 14832738445) (lf 14832738445)) (node (lf 860209) (lf 6125057704176870785044) (lf 860209) (lf 860209))) (node (node (lf 11879587985) (lf 105562176487464) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 126450682724392) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005335) (lf 9150593986731289870426) (lf 14967005335) (lf 14967005335)) (node (lf 69826975227999) (lf 972878685319921696) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 88521223397525) (lf 1117002668079775816) (lf 88521223397525) (lf 88521223397525)) (node (lf 1548461) (lf 7822338316140471222316) (lf 1548461) (lf 1548461)) (node (lf 123710025195727) (lf 6493929528659879837704) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 909828291610361904) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 126455380754476) (lf 29139809902627) (lf 29139809902627)) (node (lf 13490512067) (lf 918834386655871030) (lf 13490512067) (lf 13490512067)) (node (lf 7047028777) (lf 7305586270103599759372) (lf 7047028777) (lf 7047028777))) (node (node (lf 112710479126669) (lf 10470121500) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 15436071014) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 9150566955237920948296) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 8560081965106489327636) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 94565113888779) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461588500) (lf 954875276826345512) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1549291054346960968) (lf 136347898544234) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3318163) (lf 828759099465662500) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939724) (lf 116555346771979) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953575583) (lf 9150593961442522431532) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961569) (lf 7305631303900850290696) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244331) (lf 972886383511928902) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3457387) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 112162400469046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028745) (lf 1008906380545622070) (lf 7047028745) (lf 7047028745)) (node (lf 7315742797) (lf 8560027917512914272268) (lf 7315742797) (lf 7315742797))) (node (node (lf 81605370723245044590002182) (lf 14228185172) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 7527091322972686172188) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 954875279644983372) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 7305658333195195957270) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 9060728884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 123152416636968) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696389844703002650) (lf 5460866824533992112136) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244301) (lf 8781415882289246978086) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 123154362876000) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744825) (lf 981890277923356724) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 828753600028393480) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 8560289168072744091736) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 57727112224777) (lf 112163608428616) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 8265096213702441074752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 7453376395475658784780) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187857) (lf 16643981323) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1035913684658733084) (lf 16040583343) (lf 16040583343)) (node (lf 14564368595) (lf 8265123246295321624660) (lf 14564368595) (lf 14564368595)) (node (lf 1153058410315186392) (lf 7305649328194964455450) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10671595675) (lf 918839882200645643) (lf 10671595675) (lf 10671595675)) (node (lf 16644513974) (lf 7822239236948668891180) (lf 16644513974) (lf 16644513974)) (node (lf 15101305045) (lf 6051198663690790535176) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 8560181054193896308774) (lf 3227927) (lf 3227927))) (node (node (lf 10625756967207516209168) (lf 136348771008632) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9445602263833815416992) (lf 112158642372660) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 108203214782563847118798918) (lf 909828288926007304) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3539285) (lf 548875) (lf 548875)) (node (lf 6644097059) (lf 14227767336) (lf 6644097059) (lf 6644097059)) (node (lf 1745097) (lf 136347898544180) (lf 1745097) (lf 1745097)) (node (lf 8781695141208057757862) (lf 6051198665889813790732) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155211) (lf 3506559) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 14228111444) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 647243) (lf 8265060189303468556360) (lf 647243) (lf 647243)) (node (lf 958547) (lf 7453223277486374420500) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 7113867275) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 900819985864507432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16577716375) (lf 1117012562409242714) (lf 16577716375) (lf 16577716375)) (node (lf 14093884496544902529086) (lf 8560181050895361425440) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86322065875085) (lf 981896878281670732) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 9150503889449974857772) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 7969669054559328321544) (lf 14967070879) (lf 14967070879)) (node (lf 3178789) (lf 1071957878195994672) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3342687) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 12214255668) (lf 11611185315) (lf 11611185315)) (node (lf 15503777987) (lf 8265096208204882935862) (lf 15503777987) (lf 15503777987)) (node (lf 136904835915977) (lf 7305604284502109274124) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7526974222789667537028) (lf 11543085067) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 819740897712603164) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978770998051014) (lf 1008916276150272072) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1728691) (lf 7969885233938512265236) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122323) (lf 105562176487476) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307581975) (lf 1117004865827602472) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 666607519896076296) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 7969786163542802956324) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 1008926172358901850) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 1116987273641803820) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9445746397716005191840) (lf 8560009900915381501960) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457325) (lf 1044946176573243466) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 12214681654) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512009) (lf 100064014712886) (lf 13490512009) (lf 13490512009)) (node (lf 7315497005) (lf 828755799320117260) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433745) (lf 14630469643) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 819740901202378780) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 9150566957436944203852) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 972878684648833046) (lf 16577781943) (lf 16577781943))) (node (node (lf 1252017190627065862) (lf 900819990092513334) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015642742935) (lf 136347495776296) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733373595) (lf 6051162634893771505672) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162383) (lf 8560081975002093977638) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 1117015860944044043) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 918844280247222324) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941737) (lf 8560036922513145774088) (lf 1941737) (lf 1941737)) (lf 3309887))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 954868682575216704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040902830) (lf 6051225691885624573972) (lf 16040902830) (lf 16040902830))) (node (node (lf 139277) (lf 774704907143184412) (lf 139277) (lf 139277)) (node (lf 35737416622121) (lf 864785690750451752) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832803989) (lf 981901275455766612) (lf 14832803989) (lf 14832803989)) (node (lf 1040507) (lf 7305703371390492999706) (lf 1040507) (lf 1040507))) (node (node (lf 14698127515) (lf 1008911876090232843) (lf 14698127515) (lf 14698127515)) (node (lf 12819341467) (lf 7822284272944942678060) (lf 12819341467) (lf 12819341467)) (node (lf 14832803997) (lf 7010429355525432049672) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 8781695105466144456742) (lf 3162395) (lf 3162395))) (node (node (lf 106113677893777) (lf 105563585773596) (lf 106113677893777) (lf 106113677893777)) (node (lf 6644359235) (lf 116555346772020) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643239) (lf 1071957875511640072) (lf 128108608643239) (lf 128108608643239)) (lf 3244363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 16643981352) (lf 15235063971) (lf 15235063971)) (node (lf 1745029) (lf 7822320307239519846454) (lf 1745029) (lf 1745029)) (node (lf 1908841) (lf 828743704692031500) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 100064618266635) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786243596) (lf 136354072559706) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214727) (lf 918844283602698312) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 7305658332095684329492) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 136348770959400) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 981890277923356712) (lf 3691421747) (lf 3691421747)) (node (lf 1108004269683425430) (lf 9150621011627589025888) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 17249018049) (lf 7305658340891777351716) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 1035940073810214988) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956063) (lf 954857686116761644) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018337) (lf 828747002958528520) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 8191246178216592326704) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 14630469684) (lf 30239321546787) (lf 30239321546787)) (node (lf 5973286983) (lf 8265123229802647207990) (lf 5973286983) (lf 5973286983)) (node (lf 61030076801099) (lf 6125039685380314759180) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 253969) (lf 12214919222) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 1035913683047612444) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510190665) (lf 1117002666804592712) (lf 6510190665) (lf 6510190665)) (node (lf 958517) (lf 8781695095570539806740) (lf 958517) (lf 958517))) (node (node (lf 10182836931262867980292) (lf 119852807651339) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512780695877238806) (lf 1117009263874179112) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622493385) (lf 891787500862357512) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 972878685588357156) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 119853881704459) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028256) (lf 981884780365135924) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 6493992579054663139336) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 7453376422963449479230) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 112163071557696) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638143177) (lf 900825487046672448) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 828759097855049740) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 15033171979) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 900805694495195164) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 9150593979034708475980) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583272) (lf 7969885235038023893014) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 100615985488019) (lf 1008906378532012043) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 900814488306352172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867210) (lf 828739306377019400) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 972878685722574886) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843104918) (lf 123154631475296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695665) (lf 109958276907060) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 7305676339897124077576) (lf 1892455) (lf 1892455)) (lf 3440961))) (node (node (node (lf 9740205152082650513412) (lf 3375485) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10994736874783114616842) (lf 116561923440716) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 981897982089117834) (lf 9150566950839874437184) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407076245678) (lf 8559982885914686996500) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288604689) (lf 1008892087498440732) (lf 3288604689) (lf 3288604689)) (node (lf 3288703017) (lf 1008900880973791272) (lf 3288703017) (lf 3288703017)) (node (lf 14564352151) (lf 1008922873220038740) (lf 14564352151) (lf 14564352151)) (node (lf 208915397509228) (lf 7453376403172240179226) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 18143888236565) (lf 1116998269764829248) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819194011) (lf 9150449846254446313516) (lf 12819194011) (lf 12819194011)) (node (lf 69825498701903) (lf 8191020976244990836744) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293467) (lf 8560081977201117233194) (lf 3293467) (lf 3293467))) (node (node (lf 864779649745649808) (lf 119857237147676) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1859779) (lf 1035947767908483124) (lf 1859779) (lf 1859779)) (node (lf 135805324288199) (lf 7453376393276635529224) (lf 135805324288199) (lf 135805324288199)) (lf 3457357))))) (node (node (node (node (node (lf 90117) (lf 3260753) (lf 90117) (lf 90117)) (node (lf 1008911880453062800) (lf 10470015004) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235375299) (lf 1117015860944044084) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 7969903241739952013320) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 109960357789828) (lf 3506557) (lf 109960357789828) (lf 109960357789828)) (node (lf 11745452195) (lf 136353133035596) (lf 11745452195) (lf 11745452195)) (node (lf 14832738507) (lf 1035933474525855808) (lf 14832738507) (lf 14832738507)) (node (lf 909361) (lf 828750302298767380) (lf 909361) (lf 909361))) (node (node (lf 11879456909) (lf 3489988619) (lf 11879456909) (lf 11879456909)) (node (lf 4362477585) (lf 116553870114856) (lf 4362477585) (lf 4362477585)) (node (lf 14564253847) (lf 1117009264277127252) (lf 14564253847) (lf 14564253847)) (node (lf 1941693) (lf 828759099197227040) (lf 1941693) (lf 1941693))) (node (node (lf 1279039888305635340) (lf 1008916274136809483) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 103366039781530) (lf 900814490588217388) (lf 103366039781530) (lf 103366039781530)) (node (lf 105785658228184424664121374) (lf 6051207670890045292552) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490077) (lf 8781541985277836836906) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 116559775957036) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 8043699250522946633782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 8191020978444014092300) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000834017453136398098442) (lf 9060728843) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739125925) (lf 15033417824) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 954873080621727816) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 828759098391920660) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1008900883591462956) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 1008916274136809512) (lf 1466515) (lf 1466515)) (node (lf 66526963769429) (lf 1117019159479009382) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 828755800930730020) (lf 3227907) (lf 3227907))) (node (node (lf 6936696433977169445004) (lf 112158642372619) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11732696719070564040734) (lf 981879285223211052) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 141302345490649) (lf 6125039683181291503624) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457321) (lf 891817192172601406) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3359083) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 1032244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 8486511180285328752694) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288167125515646877738) (lf 6493992581253686394892) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 385055) (lf 13422911560) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 774704904928591900) (lf 3288719403) (lf 3288719403)) (node (lf 6510157841) (lf 8486457149184428113996) (lf 6510157841) (lf 6510157841)) (node (lf 8523800679) (lf 6493992586751244533782) (lf 8523800679) (lf 8523800679))) (node (node (lf 954848892909928580) (lf 136347495333899) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 1117012562409111592) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 101166210785318) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 8781695104366632828964) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 119855223881739) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421873) (lf 100064014286900) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892579) (lf 8781388844198808289288) (lf 1892579) (lf 1892579)) (node (lf 3522869) (lf 8191327255104513048646) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 12885770304) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 918839884214009920) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 972878683977744396) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695903) (lf 868363) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 9150566931048665137180) (lf 16040452267) (lf 16040452267)) (node (lf 12544308436063486623764) (lf 1117004865827848268) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956185273) (lf 7305631313796454940698) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10404098780955983101962) (lf 100064618856502) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12886417590) (lf 1116987273641361452) (lf 12886417590) (lf 12886417590)) (node (lf 14832853205) (lf 5534689829625983565832) (lf 14832853205) (lf 14832853205)) (node (lf 3326229) (lf 7453376409769309945894) (lf 3326229) (lf 3326229))) (node (node (lf 10625756950164884652048) (lf 136348770959466) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9445602264933595545760) (lf 1008918473160097844) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 65428391780423) (lf 8781442887394336833544) (lf 65428391780423) (lf 65428391780423)) (lf 3162439)))) (node (node (node (node (lf 155655) (lf 3424597) (lf 155655) (lf 155655)) (node (lf 3422855203) (lf 12885426216) (lf 3422855203) (lf 3422855203)) (node (lf 1745091) (lf 126452293746740) (lf 1745091) (lf 1745091)) (node (lf 135805189808295) (lf 5534689831825006821388) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 221195) (lf 3408255) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 126458065109076) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906480269) (lf 1116998269160849472) (lf 15906480269) (lf 15906480269)) (node (lf 1657385143260479536) (lf 6493992585651732906004) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 792721505079361672) (lf 112159246352424) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 864788446912544912) (lf 7113965608) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14161600663) (lf 1008926171754922074) (lf 14161600663) (lf 14161600663)) (node (lf 69826975096895) (lf 1044936279357980704) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 88521223397517) (lf 109960223506504) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548445) (lf 8043699245025388494892) (lf 1548445) (lf 1548445)) (node (lf 123710025195679) (lf 828744803935240200) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 972878686393663536) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597575) (lf 3244383) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 11543593004) (lf 29140078338083) (lf 29140078338083)) (node (lf 13893181639) (lf 9150503894947532996662) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 6051225687487578062860) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293049477) (lf 1105960) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 16643981418) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 981894678385999944) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 891813891221798932) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 1116987273641295883) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 981896874993221672) (lf 1499191) (lf 1499191)) (node (lf 1549304248956297288) (lf 630578722474393608) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3326211) (lf 7010555471708161441828) (lf 3326211) (lf 3326211))) (node (node (lf 8117414155484147122316) (lf 1117009264881107028) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691372719) (lf 1008900882987483180) (lf 106115691372719) (lf 106115691372719)) (node (lf 141302345441441) (lf 7453205256490795139080) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309867) (lf 999907981276201030) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3506539) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360931) (lf 116560447045686) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333745161) (lf 1035927976967716918) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742765) (lf 828753600296828940) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187979) (lf 14227767307) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 8043600157037493141532) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 8265123241897275113548) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 828759098526138390) (lf 2040055) (lf 2040055))) (node (node (lf 116558702747780) (lf 8456142859) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015642841255) (lf 1117015860944044072) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696389844702937114) (lf 5534653800828964536328) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260685) (lf 828759099599880230) (lf 3260685) (lf 3260685))) (node (node (lf 14966595743) (lf 123152416636939) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 1008911876090232884) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 7305658325498614562824) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 8781695132953935151192) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 57727649128457) (lf 116561655005256) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410416455883) (lf 8486457142587358347328) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076833839) (lf 7969885229540465754124) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1140957193) (lf 16644137080) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 85770363551772) (lf 1450033) (lf 1450033)) (node (lf 14295916693) (lf 8486484175180238897236) (lf 14295916693) (lf 14295916693)) (node (lf 1153058410315186360) (lf 828753601236353050) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120407194837147) (lf 981890277923356679) (lf 120407194837147) (lf 120407194837147)) (node (lf 136352328261814) (lf 8043600165833586163756) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 6124985639985762959368) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 8781541983078813581350) (lf 3277079) (lf 3277079))) (node (node (lf 106113677910173) (lf 10469310492) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 981901273039798324) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 972878683709308936) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3178841) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 15033172008) (lf 11208532131) (lf 11208532131)) (node (lf 1646725) (lf 8043645207327418089526) (lf 1646725) (lf 1646725)) (node (lf 9076843046387410583718) (lf 6124985642184786214924) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 11068532859376786292772) (lf 123159932829786) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 647239) (lf 8486421118188385828936) (lf 647239) (lf 647239)) (node (lf 1007735) (lf 8560027921910960783380) (lf 1007735) (lf 1007735))) (node (node (lf 1812127763) (lf 9329000488) (lf 1812127763) (lf 1812127763)) (node (lf 105564995960976) (lf 981884780365135912) (lf 105564995960976) (lf 105564995960976)) (node (lf 1108007568621060294) (lf 119855224012890) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 14093884496544902398014) (lf 8560262115688654241824) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 121506572230805) (lf 1008918475777507404) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 918828890439909420) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 8559964864919107715080) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195173) (lf 7305766433879904206896) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 13422362676) (lf 11611185285) (lf 11611185285)) (node (lf 15503843527) (lf 8486457137089800208438) (lf 15503843527) (lf 15503843527)) (node (lf 16712016073) (lf 7453178237092054122508) (lf 16712016073) (lf 16712016073))) (node (node (lf 7527046280383705464964) (lf 11543863340) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 918820090991149084) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231113) (lf 1035937872572366920) (lf 5302231113) (lf 5302231113)) (node (lf 135255098540210) (lf 8560181044298291658772) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 29139004465157) (lf 105557411659787) (lf 29139004465157) (lf 29139004465157)) (node (lf 65425170161703) (lf 1008922871206674472) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272265) (lf 675614718748180488) (lf 15101272265) (lf 15101272265)) (node (lf 3514795) (lf 8560081973902582349860) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 1008926169741606923) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 94566456573996) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 8781370829800298774536) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522861) (lf 1044953873154637912) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 136351656640566) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906183) (lf 1116992771602710582) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941709) (lf 7453250294686092181516) (lf 1941709) (lf 1941709))) (node (node (lf 1695889) (lf 14630871130) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 8043645193033766928412) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 981896877409255500) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 1044936278686892054) (lf 2023607) (lf 2023607))) (node (node (lf 1252030384766599174) (lf 918834384642424843) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 135801968320663) (lf 8456585256) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066955) (lf 6124949611188743929864) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 855785095410728998) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 123153758814215) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171361) (lf 954873077803057204) (lf 106115557171361) (lf 106115557171361)) (node (lf 1908901) (lf 8781397851398063046664) (lf 1908901) (lf 1908901)) (lf 3350935))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58826892337187) (lf 13422641224) (lf 58826892337187) (lf 58826892337187)) (node (lf 927853687049044106) (lf 8265123235300205346880) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 6125012668180596998164) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731785) (lf 85770967089180) (lf 2214731785) (lf 2214731785)) (node (lf 3288719401) (lf 918828887084204072) (lf 3288719401) (lf 3288719401)) (node (lf 990910679573217428) (lf 8486511196778003169364) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1007723) (lf 891813891624452122) (lf 1007723) (lf 1007723))) (node (node (lf 14698111123) (lf 1035933476472012864) (lf 14698111123) (lf 14698111123)) (node (lf 12684976283) (lf 8043645201829859950636) (lf 12684976283) (lf 12684976283)) (node (lf 14832738461) (lf 7305577260705321746440) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 828759099868315690) (lf 3195163) (lf 3195163))) (node (node (lf 123705863938193) (lf 109961632350236) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630403) (lf 1117009263874179124) (lf 1630403) (lf 1630403)) (node (lf 135805726957799) (lf 7305766411889671651336) (lf 135805726957799) (lf 135805726957799)) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 1032232) (lf 11476983971) (lf 11476983971)) (node (lf 954875284611940484) (lf 8043681236124437119030) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 8121032807) (lf 7010429357724455305228) (lf 8121032807) (lf 8121032807))) (node (node (lf 42334217805837) (lf 105562176487435) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 14630764634) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 8043735289215570313288) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 7969741118750436147220) (lf 1007699) (lf 1007699))) (node (node (lf 10403094675) (lf 9060728872) (lf 10403094675) (lf 10403094675)) (node (lf 1499315) (lf 1008911876090232872) (lf 1499315) (lf 1499315)) (node (lf 1108007568620961942) (lf 1035951068054077536) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17248821441) (lf 7969741127546529169444) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638229) (lf 112159246598220) (lf 103914654638229) (lf 103914654638229)) (node (lf 69823216672815) (lf 954857687458938924) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338081) (lf 7305604282303086018568) (lf 6510338081) (lf 6510338081)) (node (lf 3227943) (lf 8560181059691454447664) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3408231) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 15033172020) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028807) (lf 8486484158687564480566) (lf 7047028807) (lf 7047028807)) (node (lf 61030076604459) (lf 6272613637970259607564) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 12885426183) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 85769020833820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 630857) (lf 109959619362888) (lf 630857) (lf 630857)) (node (lf 2023543) (lf 7010456384819777716246) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 123154362794036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091763) (lf 116556688949288) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930389) (lf 666609718516678668) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211529) (lf 1044936279626416164) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 1117012562409111559) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047604256) (lf 1008906378532012084) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181492323) (lf 828752500516749320) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 7969885257028256448574) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1351813) (lf 3359091) (lf 1351813) (lf 1351813)) (node (lf 22542605918217) (lf 116561118134336) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270217) (lf 7822338327135587500096) (lf 14564270217) (lf 14564270217)) (node (lf 7449960551) (lf 7305703363693911605260) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302663) (lf 15033524320) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 8265060165114212745244) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 1008918475173527628) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583256) (lf 8560181045397803286550) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12282159251) (lf 1035927978913873974) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 918828887084269612) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867162) (lf 7305541231908302716936) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326223) (lf 999900283486847014) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 126453166194790) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 1117002666804314164) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 828759097586614280) (lf 61029942616135) (lf 61029942616135)) (lf 3473729))) (node (node (node (lf 9740205152083120300038) (lf 3391869) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 10994736874783047434250) (lf 119860458373196) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1679437) (lf 8486511185782886891584) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 6051252713483388846100) (lf 909421) (lf 909421))) (node (node (lf 270353) (lf 1035913685531148316) (lf 270353) (lf 270353)) (node (lf 4362477613) (lf 94565113888808) (lf 4362477613) (lf 4362477613)) (node (lf 14967054535) (lf 1035944469642133588) (lf 14967054535) (lf 14967054535)) (node (lf 2105581) (lf 7305649331493499338784) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236557) (lf 105562176995392) (lf 18143888236557) (lf 18143888236557)) (node (lf 12013887643) (lf 7527172396562072010796) (lf 12013887643) (lf 12013887643)) (node (lf 69825364451407) (lf 8559955857719852957704) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375389) (lf 972878685991010346) (lf 3375389) (lf 3375389))) (node (node (lf 1008894837821505680) (lf 123155772080156) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624729795) (lf 119853881704500) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 7969885227341442498568) (lf 135805324288167) (lf 135805324288167)) (lf 3490125))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 11543085096) (lf 1335331) (lf 1335331)) (node (lf 1646787) (lf 123153758814260) (lf 1646787) (lf 1646787)) (node (lf 135805726941383) (lf 8560262102494514708488) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 109960827576452) (lf 3539325) (lf 109960827576452) (lf 109960827576452)) (node (lf 783720904639398026) (lf 13691240524) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906480331) (lf 1035933475868033088) (lf 15906480331) (lf 15906480331)) (node (lf 893033) (lf 7969714097152671875092) (lf 893033) (lf 893033))) (node (node (lf 10805715081) (lf 100064618266664) (lf 10805715081) (lf 10805715081)) (node (lf 91880723694654925561987088) (lf 119852807651368) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16577667223) (lf 8486511200076538052698) (lf 16577667223) (lf 16577667223)) (node (lf 1810621) (lf 7305703374689027883040) (lf 1810621) (lf 1810621))) (node (node (lf 1279038238836817932) (lf 1035937874518523976) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104465551409306) (lf 9150485875051465343020) (lf 104465551409306) (lf 104465551409306)) (node (lf 12913288357932668928030) (lf 6124994647185017716744) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522845) (lf 855785096081817648) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 8338730055520019054755) (lf 119858310889516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106405347334) (lf 8265060179407863906358) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121032777) (lf 8559955859918876213260) (lf 8121032777) (lf 8121032777))) (node (node (lf 81000834017453136196747268) (lf 10470088732) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460059277) (lf 15435907174) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 8265123239698251857992) (lf 13893198023) (lf 13893198023)) (node (lf 111830139851395718072385586) (lf 7453277320681902964756) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 1035922481624170540) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703204) (lf 1035937872303685672) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426865737) (lf 126452293779558) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 7969759141945038684196) (lf 3252619) (lf 3252619))) (node (node (lf 8117288054694580748428) (lf 112159515197516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575607) (lf 8486511174787770613804) (lf 12953575607) (lf 12953575607)) (node (lf 123710025179297) (lf 6493974564656153624584) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162411) (lf 1044939579503476798) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3391851) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 105565330604086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 1008906379203444790) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 828752500785184780) (lf 1941613) (lf 1941613))) (node (node (lf 647199) (lf 13691314252) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 819740897712701468) (lf 3288719399) (lf 3288719399)) (node (lf 598033) (lf 954875278302806092) (lf 598033) (lf 598033)) (node (lf 8523800631) (lf 7305649325995941199894) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558702747794) (lf 136348770959412) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802505339063) (lf 119855223881768) (lf 135802505339063) (lf 135802505339063)) (node (lf 50033349713947) (lf 101166210834470) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 828755801064947750) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 1035951068658057312) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 900825483422728244) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859779) (lf 6272640657369000624136) (lf 1859779) (lf 1859779)) (node (lf 3359031) (lf 8560262136579375169606) (lf 3359031) (lf 3359031)))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 136352327729216) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 918839885556187200) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523735119) (lf 1044936278015803404) (lf 8523735119) (lf 8523735119))) (node (node (lf 1695919) (lf 1138794) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 1008892085552283676) (lf 12819226791) (lf 12819226791)) (node (lf 1531287650685304852) (lf 112158642618444) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 141303956054201) (lf 7969714100451206758426) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85232590831888008332066826) (lf 100064014286859) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 94566456131628) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 5682263782215928414216) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 7969885243834116915238) (lf 3162391) (lf 3162391))) (node (node (lf 87046201075363972919820304) (lf 8456585227) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602264933595480224) (lf 112157300195380) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808136231) (lf 855785093397463048) (lf 61029808136231) (lf 61029808136231)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3473749) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 13422362664) (lf 2886000675) (lf 2886000675)) (node (lf 14295867593) (lf 136347495776308) (lf 14295867593) (lf 14295867593)) (node (lf 9076870068535266394310) (lf 5682263784414951669772) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 352267) (lf 3441023) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 14227947604) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464460) (lf 7822338331533634011208) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974965) (lf 828752501322055700) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 123154362794024) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 136347495333928) (lf 105564995961004) (lf 105564995961004)) (node (lf 16577716423) (lf 1035947768177016922) (lf 16577716423) (lf 16577716423)) (node (lf 69826438225983) (lf 7305766425083811184672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 103914654638235) (lf 109959619084299) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559213) (lf 8265060173910305767468) (lf 12953559213) (lf 12953559213)) (node (lf 15101321423) (lf 7305586267904576503816) (lf 15101321423) (lf 15101321423)) (node (lf 3277089) (lf 999900284157935664) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204363) (lf 3277151) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 136350985551916) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486189767) (lf 918834387998048310) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016103) (lf 6125012663782550487052) (lf 16712016103) (lf 16712016103))) (node (node (lf 112711552966797) (lf 327691) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511117) (lf 1032298) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 1008916274808094792) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 1044936278552674324) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1116987274916986924) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 1008918473160097832) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 630578722877046792) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 7305703376888051138596) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615890572) (lf 1117009263874179083) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819292335) (lf 1035922479409578028) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 7969714090555602108424) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375405) (lf 1044943977549987910) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3539307) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 119858981978166) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 1035927978309894198) (lf 14564270279) (lf 14564270279)) (node (lf 893005) (lf 7305658327697637818380) (lf 893005) (lf 893005))) (node (node (lf 1187975) (lf 14228217940) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 8264961085922410414108) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 8486484170782192386124) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 7305703369191469744150) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 9329164340) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 123153758814248) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388194831515674) (lf 5682227753418909384712) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293453) (lf 7305703377987562766374) (lf 3293453) (lf 3293453))) (node (node (lf 10671579287) (lf 1117015860944044039) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 105560230330420) (lf 141300197744817) (lf 141300197744817)) (node (lf 1908963) (lf 7453232278088559411208) (lf 1908963) (lf 1908963)) (lf 3162431))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 10920940892388331929636) (lf 119860189937736) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 120410282221763) (lf 954868681233039424) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324303) (lf 8191264172823892541452) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214731789) (lf 1106046) (lf 2214731789) (lf 2214731789)) (node (lf 26941189365801) (lf 94561490010152) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832836821) (lf 981901274113589332) (lf 14832836821) (lf 14832836821)) (node (lf 1153058410315055288) (lf 7305658335394219212826) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10537361555) (lf 981890281211904064) (lf 10537361555) (lf 10537361555)) (node (lf 16644571321) (lf 8264961094718503436332) (lf 16644571321) (lf 16644571321)) (node (lf 15101304989) (lf 6493920521460625080328) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 8781559997477323096102) (lf 3293463) (lf 3293463))) (node (node (lf 123705863954589) (lf 94568469331996) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033746499) (lf 1008922871206674484) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 999900281473581064) (lf 131407277777123) (lf 131407277777123)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3227993) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 15435874344) (lf 11476967587) (lf 11476967587)) (node (lf 1745101) (lf 8265006136212335362102) (lf 1745101) (lf 1745101)) (node (lf 9076870068535266164902) (lf 6272559594774731063308) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1400971) (lf 1105931) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786292748) (lf 126458467762266) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 778319) (lf 918844282260521032) (lf 778319) (lf 778319)) (node (lf 974947) (lf 6494001592850987663380) (lf 974947) (lf 974947))) (node (node (lf 3422740499) (lf 136348502523944) (lf 3422740499) (lf 3422740499)) (node (lf 105564995944592) (lf 1008906378532012072) (lf 105564995944592) (lf 105564995944592)) (node (lf 999917878626533526) (lf 1117012562812010586) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 14093884496544365527102) (lf 6494001601647080685604) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 103914386186381) (lf 1008918473160097803) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823350956087) (lf 8043735273822407524396) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 5903651732698609958920) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 7453376415266868084784) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 13690830900) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 954863183674900534) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080093896) (lf 7969687071156861091852) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7527046286980976582794) (lf 1105972) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 981870486713860124) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 647241) (lf 9150620998433449492552) (lf 647241) (lf 647241)) (node (lf 991349) (lf 8560199058696801173524) (lf 991349) (lf 991349))) (node (node (lf 46732801187861) (lf 109960223064116) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 1035944469373550632) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950553) (lf 675614719150833672) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 8781442902787499622436) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 1008926172627337306) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 900819985864507444) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564909216) (lf 6125057697579801018376) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244337) (lf 1071975470918910040) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155205) (lf 3441009) (lf 1155205) (lf 1155205)) (node (lf 1035927981531652230) (lf 12214845494) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 7527172407557188288576) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941677) (lf 7969759128750899150860) (lf 1941677) (lf 1941677))) (node (node (lf 1302667) (lf 15033171975) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 864776897476165660) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 8486511192379956658252) (lf 1794259) (lf 1794259)) (node (lf 2039929) (lf 8191210135125922136086) (lf 2039929) (lf 2039929))) (node (node (lf 1252030385236402182) (lf 981884783385329718) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 7010591510958326464662) (lf 136347898544168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 6272523563778688778248) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 891813892429758502) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 123154363039840) (lf 14966579351) (lf 14966579351)) (node (lf 106115557105825) (lf 981894675969933364) (lf 106115557105825) (lf 106115557105825)) (node (lf 1941669) (lf 6494019600652427411464) (lf 1941669) (lf 1941669)) (lf 3375425))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994466657705893576714) (lf 136352864600136) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981897982156300426) (lf 8486484164185122619456) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040706222) (lf 6272586620770541846548) (lf 16040706222) (lf 16040706222))) (node (node (lf 3288473609) (lf 918820090991050763) (lf 3288473609) (lf 3288473609)) (node (lf 4362477615) (lf 954857684640038952) (lf 4362477615) (lf 4362477615)) (node (lf 14967054547) (lf 1008922871877861460) (lf 14967054547) (lf 14967054547)) (node (lf 1007707) (lf 1044936278955327514) (lf 1007707) (lf 1007707))) (node (node (lf 8043492070650799079562) (lf 1035933476740448320) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819259563) (lf 8265006130714777223212) (lf 12819259563) (lf 12819259563)) (node (lf 1826911) (lf 7453151213295266594824) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 7305703380186586021930) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454621) (lf 112160655638556) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663171) (lf 116556688949300) (lf 1663171) (lf 1663171)) (node (lf 131407277777095) (lf 7969849198544423469064) (lf 131407277777095) (lf 131407277777095)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 11543150636) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 8265042165009354391606) (lf 1630279) (lf 1630279)) (node (lf 7047274569) (lf 7305577262904345001996) (lf 7047274569) (lf 7047274569))) (node (node (lf 80999653353768227677749252) (lf 112159246352395) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 126458870415456) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 8265096218100487585864) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 8560036929110215540756) (lf 1007667) (lf 1007667))) (node (node (lf 12013707411) (lf 8456044555) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 1116998268757737512) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568218308758) (lf 1117015860944126048) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 141303889002688) (lf 8560036937906308562980) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 103914654638221) (lf 112157300195339) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732417495893667069982) (lf 8265123224305089069100) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510288929) (lf 7969687068957837836296) (lf 6510288929) (lf 6510288929)) (node (lf 3260711) (lf 8560262124484747264048) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3424615) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 15435874356) (lf 56628003282983) (lf 56628003282983)) (node (lf 4899528713) (lf 981884781439172662) (lf 4899528713) (lf 4899528713)) (node (lf 109412288176133265261609034) (lf 7305631306099873546252) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 647185) (lf 12885426187) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 1116978477548240924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167980561) (lf 1117002667207360584) (lf 5167980561) (lf 5167980561)) (node (lf 8523817079) (lf 7305604289999667413014) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525670547) (lf 9060565044) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 1008926169741606952) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 666609718919331852) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227913) (lf 7969885242734605287460) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 1117012562409111563) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 1035927976698888244) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913024067) (lf 7305649318299359805448) (lf 6913024067) (lf 6913024067)) (node (lf 3424565) (lf 8560181067388035842110) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 119859653066816) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012041) (lf 8043699256020504772672) (lf 15638012041) (lf 15638012041)) (node (lf 8523735147) (lf 7969786150348663422988) (lf 8523735147) (lf 8523735147))) (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 8486421093999130017820) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1035940071595622476) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988130267224) (lf 6051252716781923729434) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12282224791) (lf 1035927979182309430) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 981879282806980652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253801626) (lf 7453115184498247565320) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178773) (lf 1044936279760633894) (lf 3178773) (lf 3178773))) (node (node (lf 35736342749213) (lf 1117019160754192486) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197630113) (lf 109959619084340) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616103) (lf 7305703361494888349704) (lf 61029942616103) (lf 61029942616103)) (lf 3506497))) (node (node (node (lf 79174032212100) (lf 3416479) (lf 79174032212100) (lf 79174032212100)) (node (lf 96218878664867) (lf 123158993305676) (lf 96218878664867) (lf 96218878664867)) (node (lf 7315497035) (lf 1008911876761583680) (lf 7315497035) (lf 7315497035)) (node (lf 7449976881) (lf 6125039689778361270292) (lf 7449976881) (lf 7449976881))) (node (node (lf 401425) (lf 85769020735499) (lf 401425) (lf 401425)) (node (lf 3288702993) (lf 1116987273641295912) (lf 3288702993) (lf 3288702993)) (node (lf 16577716441) (lf 1035944470984310868) (lf 16577716441) (lf 16577716441)) (node (lf 2105565) (lf 828753601639006240) (lf 2105565) (lf 2105565))) (node (node (lf 15944730714125) (lf 105561572507659) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222563498) (lf 7822320301741961707564) (lf 104466222563498) (lf 104466222563498)) (node (lf 69825364451359) (lf 8781316786604770230280) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391773) (lf 1044936280029069354) (lf 3391773) (lf 3391773))) (node (node (lf 1008911880453079196) (lf 126454307012636) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14161600707) (lf 1117012562409111604) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 8191246156226359771144) (lf 128108608413863) (lf 128108608413863)) (lf 3178833))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 426024) (lf 2617548835) (lf 2617548835)) (node (lf 14295867587) (lf 126450951569460) (lf 14295867587) (lf 14295867587)) (node (lf 135805726941351) (lf 8781623031379431981064) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 119860995244116) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 1116998268758081600) (lf 13758980237) (lf 13758980237)) (node (lf 892977) (lf 8560009907512451268628) (lf 892977) (lf 892977))) (node (node (lf 11879456905) (lf 100059182333963) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 123151745187880) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967005383) (lf 1008926170412744794) (lf 14967005383) (lf 14967005383)) (node (lf 140753327849660) (lf 891813892027105312) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 1279039888305586188) (lf 1035937874786959432) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581245) (lf 900814491930394668) (lf 1581245) (lf 1581245)) (node (lf 15101321435) (lf 6272568599774962565128) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 891813893100847152) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 8486421108292781178934) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121032745) (lf 8781316788803793485836) (lf 8121032745) (lf 8121032745))) (node (node (lf 95118293082253) (lf 10469212171) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 136354877866086) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 981894677043822664) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 7969786154746709934100) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 94565113888775) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703188) (lf 109958276907048) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769417) (lf 1117019159881777254) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 8560054952304818077732) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939732) (lf 1008922873824018516) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953575599) (lf 1008900881645305900) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490593) (lf 828750301493461000) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195179) (lf 1071961177267748926) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3441003) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 109963377180726) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286921) (lf 9150593966940080570422) (lf 5973286921) (lf 5973286921)) (node (lf 893035) (lf 7969732107153134878732) (lf 893035) (lf 893035))) (node (node (lf 647215) (lf 13690830859) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 7379517370382741323804) (lf 4228259887) (lf 4228259887)) (node (lf 12396644405983100600336) (lf 9150539935839179931724) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 7986798647) (lf 828753600967917590) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558232961156) (lf 8456142855) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107859607) (lf 1035951066443415592) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844703002698) (lf 972874284790382640) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195149) (lf 7305676356389798494246) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 1035951068926492768) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 918839882200645684) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859747) (lf 6494001586253917896712) (lf 1859747) (lf 1859747)) (node (lf 3408183) (lf 8560289158177139441734) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 12885934144) (lf 57727649128485) (lf 57727649128485)) (node (lf 99739700883462732043010058) (lf 8043735284817523802176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735087) (lf 7453340366678639755276) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842271574581133446) (lf 16644104312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 1035913683316555804) (lf 16040452263) (lf 16040452263)) (node (lf 1531287650886656020) (lf 1117004866230616140) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 136904835801273) (lf 6493992588950267789338) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10404368998033136959498) (lf 900825487650652224) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136352328261814) (lf 7379517379178834346028) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 5903624711100845686792) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 8191246172719034187814) (lf 3211543) (lf 3211543))) (node (node (lf 10625756967207516225552) (lf 136347898544139) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602264933327044768) (lf 1117004865827602484) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 65427854647335) (lf 891813890416492552) (lf 65427854647335) (lf 65427854647335)) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3490133) (lf 286731) (lf 286731)) (node (lf 3422871587) (lf 13690830888) (lf 3422871587) (lf 3422871587)) (node (lf 1679561) (lf 8456585268) (lf 1679561) (lf 1679561)) (node (lf 9076870068535266394278) (lf 5903624713299868942348) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 614411) (lf 3473791) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 136353669906516) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 8043699260418551283784) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 7305649324896429572116) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 126453166161960) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409680) (lf 8456142888) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966907031) (lf 9150621008329054142554) (lf 14966907031) (lf 14966907031)) (node (lf 14093884496544902529118) (lf 7969885240535582031904) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 121506840682651) (lf 981896874993221643) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953559197) (lf 918828889097732140) (lf 12953559197) (lf 12953559197)) (node (lf 14967070927) (lf 7453160220494521352200) (lf 14967070927) (lf 14967070927)) (node (lf 3326241) (lf 1044936280431722544) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 10773096719422698307588) (lf 11543756844) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503794375) (lf 8043735279319965663286) (lf 15503794375) (lf 15503794375)) (node (lf 15638257865) (lf 6272586616372495335436) (lf 15638257865) (lf 15638257865))) (node (node (lf 6346382602072256233604) (lf 1138728) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 16644030584) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 9150593976835685220424) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 1071957876316946452) (lf 1859763) (lf 1859763))) (node (node (lf 29139004465171) (lf 94566456066059) (lf 29139004465171) (lf 29139004465171)) (node (lf 30239992635415) (lf 112157300195368) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368585) (lf 666607519493423112) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 7453277329477995986980) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 116556688949259) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 1035922480751755308) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764448) (lf 8191075019440519381000) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391789) (lf 1071965575314260038) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 123157516910646) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638012103) (lf 1116992771199942710) (lf 15638012103) (lf 15638012103)) (node (lf 892973) (lf 7453232280287582666764) (lf 892973) (lf 892973))) (node (node (lf 1302673) (lf 14630838362) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 8486322014807327686684) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 981896876067078220) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 891813891356016662) (lf 2023655) (lf 2023655))) (node (node (lf 10256632915856606773254) (lf 864791193073483830) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 126450951569448) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 5903588682303826657288) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326221) (lf 7969786164642314584102) (lf 3326221) (lf 3326221))) (node (node (lf 12819095707) (lf 1117015861950873696) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744801) (lf 105561572507700) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859749) (lf 7969741112153366380552) (lf 1859749) (lf 1859749)) (lf 3244351))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331913224) (lf 123158724870216) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 120410416439491) (lf 9150539929242110165056) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040902862) (lf 8781559983183671934988) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288473613) (lf 1032203) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 819749693805658152) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564368533) (lf 9150566961834990714964) (lf 14564368533) (lf 14564368533)) (node (lf 1121531562716496056) (lf 7305676349792728727578) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120407060603027) (lf 1008911878707740736) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819341483) (lf 819749697295401004) (lf 12819341483) (lf 12819341483)) (node (lf 14832804045) (lf 828743704423596040) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 8560262118987189125158) (lf 3326231) (lf 3326231))) (node (node (lf 123708011454623) (lf 100066027552796) (lf 123708011454623) (lf 123708011454623)) (node (lf 5570617411) (lf 1035944469373550644) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643271) (lf 1044936277747367944) (lf 128108608643271) (lf 128108608643271)) (lf 3195211)))) (node (node (node (node (lf 548899) (lf 3277145) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 868392) (lf 12013838499) (lf 12013838499)) (node (lf 1679493) (lf 7527172402059630149686) (lf 1679493) (lf 1679493)) (node (lf 9076870067985174806694) (lf 6493920523659648335884) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 9060024331) (lf 1663115) (lf 1663115)) (node (lf 11068532857727317475340) (lf 14630600794) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 909391) (lf 9150503904843137646664) (lf 909391) (lf 909391)) (node (lf 974931) (lf 828753600833699860) (lf 974931) (lf 974931))) (node (node (lf 5570224147) (lf 136347495235595) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 1035927976698888232) (lf 1466419) (lf 1466419)) (node (lf 1108007568621060246) (lf 1035951066711900256) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 17249018081) (lf 828753601907441700) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230797) (lf 1008918476045942860) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823350956079) (lf 8265096202707324796972) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510338137) (lf 6493947543058389352456) (lf 6510338137) (lf 6510338137)) (node (lf 3162407) (lf 7969885249331675054128) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 14227767348) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 954863185017077814) (lf 1646665) (lf 1646665)) (node (lf 61030211084363) (lf 6051252709085342334988) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 7527046286980775231620) (lf 1138740) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 1008892084880736284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 794703) (lf 1035937873914544200) (lf 794703) (lf 794703)) (node (lf 958549) (lf 8781623037976501747732) (lf 958549) (lf 958549))) (node (node (lf 46732801122309) (lf 116557292929076) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503578662) (lf 116555346772008) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 747672312786239496) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 891813892295540772) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 119853881704455) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028272) (lf 918834384642424884) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214430691488) (lf 6272631650169745866760) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3309873) (lf 1071984267011932264) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 109964048269376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 900825485704495168) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906480301) (lf 8560054939110678544396) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433739) (lf 15033491552) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 7527172387765978988572) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 1008918473831350348) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466164312) (lf 7453376400973216923670) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10256632915856606773254) (lf 1008906381149601846) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 819749693805723692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 6493884492663606050824) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 909828290939273254) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 123153758814219) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 1008916274136809524) (lf 106115288670369) (lf 106115288670369)) (node (lf 129757943185572) (lf 828755799051681800) (lf 129757943185572) (lf 129757943185572)) (lf 3408193))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 13422805064) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981896882577490058) (lf 981890278997311552) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 7969687075554907602964) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 139273) (lf 981870486713761803) (lf 139273) (lf 139273)) (node (lf 35737416605737) (lf 981879282806915112) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564352199) (lf 9150593983432754987092) (lf 14564352199) (lf 14564352199)) (node (lf 1007725) (lf 8191210137324945391642) (lf 1007725) (lf 1007725))) (node (node (lf 1286173) (lf 105560230330379) (lf 1286173) (lf 1286173)) (node (lf 12819259547) (lf 864785693569187884) (lf 12819259547) (lf 12819259547)) (node (lf 69825498701915) (lf 7969660047360073564168) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 7969786166841337839658) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454609) (lf 116558702215196) (lf 123708011454609) (lf 123708011454609)) (node (lf 1728707) (lf 1008926169741606964) (lf 1728707) (lf 1728707)) (node (lf 131407277777063) (lf 8781505937789120135176) (lf 131407277777063) (lf 131407277777063)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 105564659515436) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 900819989488533558) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274537) (lf 7453151215494289850380) (lf 7047274537) (lf 7047274537))) (node (node (lf 81000833945388945089052676) (lf 123154362793995) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 15033253984) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 954873079279550536) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 7453250299084138692628) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 94561490010123) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 918844280247222312) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 123153758896224) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 8781397866791225835556) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 112159515033676) (lf 121506840682637) (lf 121506840682637)) (node (lf 11732696719620923834398) (lf 981879283881033772) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1585320401457315872) (lf 8191047997842755108872) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309863) (lf 8781623053369664536624) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 868404) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745223) (lf 9150566945342316298294) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176133265261609002) (lf 7453205258689818394636) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 385035) (lf 12886040640) (lf 385035) (lf 385035)) (node (lf 8707709976289488437388) (lf 6715389547731715719196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 794701) (lf 8043735291414593568844) (lf 794701) (lf 794701)) (node (lf 8121147495) (lf 8191048005539336503318) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 7113965579) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 1035947767908483112) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454554312) (lf 792714906532446228) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260681) (lf 8560262117887677497380) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 1117012563684425818) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 100062672109620) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459523) (lf 7969732104954111623176) (lf 7181459523) (lf 7181459523)) (node (lf 3473717) (lf 8560262132181328658494) (lf 3473717) (lf 3473717)))) (node (node (node (lf 73735) (lf 3424627) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 123158187999296) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906121) (lf 8265060184905422045248) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960495) (lf 8560081960708442816524) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695879) (lf 15435874315) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 918820093004709916) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 9150621000632472748108) (lf 1744981) (lf 1744981)) (node (lf 141303956300009) (lf 6125039693076896153626) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 819742003734659206) (lf 100062672109579) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 1008900880973856812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990912328639266970) (lf 7969624018563054534664) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195157) (lf 1071957877524906022) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293661) (lf 126453166358630) (lf 53330676293661) (lf 53330676293661)) (node (lf 7121298999747529801888) (lf 954875276826345524) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273252903) (lf 7969786148149640167432) (lf 57731273252903) (lf 57731273252903)) (lf 3522881))) (node (node (node (lf 900799099506311300) (lf 3441021) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 126457528238156) (lf 11745468587) (lf 11745468587)) (node (lf 5167996941) (lf 9150593972437638709312) (lf 5167996941) (lf 5167996941)) (node (lf 909417) (lf 6272613642368306118676) (lf 909417) (lf 909417))) (node (node (lf 9731940489) (lf 1116978477548142603) (lf 9731940489) (lf 9731940489)) (node (lf 4362477609) (lf 100059182432296) (lf 4362477609) (lf 4362477609)) (node (lf 14967054487) (lf 1117009263874359380) (lf 14967054487) (lf 14967054487)) (node (lf 2105533) (lf 7305658338692754096160) (lf 2105533) (lf 2105533))) (node (node (lf 18143888187405) (lf 954873081225707592) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466222563482) (lf 8043681230626878980140) (lf 104466222563482) (lf 104466222563482)) (node (lf 12913288357932669026382) (lf 5682272789415183171592) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3440925) (lf 1071957877793341482) (lf 3440925) (lf 3440925))) (node (node (lf 8265006124671624773776) (lf 10469851164) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235342531) (lf 1035951066443415604) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 8560181037701221892104) (lf 131407143526599) (lf 131407143526599)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p37041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x455e069915581ca0c3a8a9c4af22a30b9c33a514f86621e7a8a6c11322970cc486f5149807a02828a3c0d30625450e248805f07da450a8a2c05f228710f4211513da27a03228a0c05f087a109289fc2e30ce944f63aa873d00ed44ee00480748eb71d6c0645139850e0c3a0a8c05f02a144de06780e1061d44d6195824e8e4b017c39251338e521092898c751019144be849824490bb21f442e86a4a25b017c12d804100e544ae07180e10ce944a6079825f058a1e7a893c5d90cf144960d780cf01c21c341d0912387660c4a850c0e301c217dc33c479f80be432c417879f0486004c00390a0a197017c3a0876d2195448602f8154a157032485581e6a23f033c0708312a23b0a1c18550af8032032485787208f5720bc3d547ed8fa61fb288dc3c5062544660cc903e8f2f1e5c0645117842a08d23a9c753019142e610990b8a22b017c075809d00ea444e39e8748a11301ac8444275811a09d2888c26d0f4621ba876c6b521d9443e17b83bea21b431c3c5510b8c5a1baa884c06700963f6a87cc10321f1441e0848312a20b20143e9874e8e9b1eac417874ca207040c154830aa2030b6418950cf8122040c15490cea1ff21ac3ec50fd947e43ee546813513fd43e6154830ea1ef0b6412750f58db243ce37c886910fa21ea878c7bf0f4721643d147338e66203a844c2d9211120ce419859ea1df089c2eb50ed8d7a1b62875c88b103b21f440e50e98c5a175a873c2ff076d21ae436886a8eb31d64064480990fa2022872c52d09e5221e444888720e91cb607f872ca12f01a40e990968f4b21d43d2479b90ca1e6a871c78b0e7b219439e50d980c6097c86c50e180c2054286fc06102ad437635c832520e61b6286dc04b00fd436601f80728e8f21dc3a34fef8d4a1be47f7885a8e271cdc38950d78d6a1cdc83a50cf80a602ba3ccc08d00c6083486782770f321e9e43b87a6a1ab07d41f450c180c6433a3cbc75110ea1d12396c091009202ba394c7ed01921cb43ad471f8f2e1e7c38f87290e721fac86050d38eaa0322392c0c90ea21d5438f87250e721f9c860d0c100ed434643287e6a19f083412250cd87da109a865c073000a053a864c04b00f9430e86180c8a18f21943b450c58cba286a861c76910ca1d520abc0c90eaa1c943b481568f6f1ca43db50c18012108a85fc21300a608d23b2c8750ec942a603090a8a17b018402080f3217701cc846c0c9211a1ce285cc2e500d60d041274777909e1dda84ed09d0f2d42de0dc814ea16b0b941ad50b390ea1e5a3b9c8770ee51f8e43a87e2a16303243aa87250fce1082857c8770ea542b63c381e2a15742343c350a98226429e06487550e4a1da40a850a581fe01f2851c11902bd1dae3b5884f0f3942860a78073213f1d9484ec8750e711d7e43b875ea043025c810509b8e521e7a84cc88b108b21f442250978686057a84ac2db02060c3a849c79f01921ca43ac509188b6020a847c20d0485423643a8750a11701ac17290898426093a041c0670105421e277814690af1a2c398c73110ad421635e87111fb33f6436b5083804600dc11a50818d8641fe3888737910e1cdc43cc8790df13f6e082807c8f971af47ed47358e6a1f2a83ec5310dd941ee10e821f0d65415e1c7857320ad41e631886e88e671ccc43850778d7e188436b50758d7a41a2839c8690f7721f43dd472f90d61cbc3ec83b6a0e31b3438c83610dd941be3ee83b8a0db086401c506b8d8a1c4a3e2c8890f8941a63788712a0cf221c44487b8a0470c9c3dec6f920461ef236dc6b50db5217e42f86a4901721b44055065900e206e444881aa0c7206c4448866a0c307d42db505f86fe0e041908284a0bb21b43de505b8ae602a40f981a8a0b3088c1718284a0af07c405481a8a0ab0e3c383505385be0a12419c86b10da20ca828c6c5072a0cda827c01f006a106a826c217042a0e0a825c37f0706412604a821505c20a12823c50f0a0e04aa822c067020e01f2821c11d0281146e1fd851aa083025c25283fb08f140fe08c8140a07b40cc21d8dfaa0770e241c15039819e034c2c950378d961bba3e6c8750f9940d61c68706a067111421c8dfea06301b4367843480ff019c082807ea05f00240028001092610e42108151205b1fa4815c84f0ed540a603684a50bf310d42f785f90d65409e0e58592a04b036406f8038a04721b443f4219842e08643595021894e11e280fc6cb0dd14076373853ea03704140e381f8a03312bc07350178ad6123280ac6a70d5a145a809c6c90ddd4046082900f838e07ea806c1052017019c03e5009820a019c22d807e904f21d441350078232050a101c0cd01b607fa0fec203019e07f2802c31301c207fa801c067020e0202800c06708ba02027ffc1091ffb0f5c1894ffb898e1f8c43a87fc9ff30b7433b451b812e129423845158a361aa428a4ff78df20edc43d887d0fad3fd62b987069fe71bd423286490a8e3fc637c881b1fdf222443c4fed8dea192423286409fd71bd43288fe985263f9e37c87b110b222027f2c6571fc715ac3834fe18dea11942a64fdf8c123f427eec6b50d7a1bc430986170c3219647edc6d90e223f664338fd79112221a7eac12902e9134e35a86c10db5134626884d300713f4e35a86db0d320c927e8c21b05be095a7e7c2fb0c9e0a4a36bc6b50dad3f3625d84c119b1) (ReplayFast.packedGroup 6 0x485e0a385710351485616d810907960c2a8b0c10922c14276103912d213a090a909c44f0869484639c920f892a1f82906c0330281482e1e88706a413444c04f5161838e4582903c1d502bd42b63b290aca3e70ec41c591f2a40b0b74187475780d21d5a901c3cb24030b6c88351ff839207e28fec2cf21a547ee2a08166a3f30abc38351f78e761e4c11751f5876247ce18d8382a3e30f1416d8312a3df0ea4073501983ae40628f6c59d098d47ae3a38788a3d312bc8e0501985d240628f3c76b048d479687181e2a34b03e40bf80432349478e22e8082a34b0a2c8d251e18e721d948d851df864a1eec3eb83b6a3bb43843b58248a3b743848ecd02b0e4d475e1e4836ca3ab176431a51d38bea19da8d3d1a70e7147461958364a39f0fcc20d51cb8fc21d6c39c87ed23954736223807aa39701dc8e4c0090841471e3f090aca38b413411a51c382ee05228e0c2e90ced46fe898875ca37b00a411a51bba28a01ea8dcd09d211d46de39e8076a36b12b43ccc3f308690bf617e8798a367074c85151b18372044c87051af8fbe1be215cc4ad01cd0ad615c8703056946b63fe84c6a35740ac87051a98b3a078a8d3c76502a1469604e874d04ed468e86390e0a3430274866d0cd0e9145ee022820922f609da8cfc6f9233b1f7c1dc519b8ad607fa1fcc3f923330fdc35942b380a60acc24580b2a32f06f43f0519580e6427c85b51698dc60d928acc2f91455453617483b0a29301cc8a2c73922631d94870512f864a0cdc3e287b8a2531cdc38751158096402a86bc207051e08ba866c73d00e5432626584e0a17b1b4c1af50858da60d5a1aed0c7029d0d561aa86ab06b91d560358754a0d7017c8ac479781121e5a81ec063225d1c4e37887128bf301b42fc5033893245a238fc0650e3d40a60d990bca00b0fec814488985a24532442c49b2199220e37890d69103022488a47cb8de21f2a43ec619207921ee084900482a306cc0a84877836644a243ac493228921b604491488f330b2c3cc48658de2421242fc6f120d52166223903280ef017c03b407380be01ca03cc05f00f101d602f807480f7017c03d46418de61902321c6f30c8518fe379863e8c7b1bcc31e454b8dea152a2a3c6f50a8d058e04581628487018c12140a181120282052c089014909de046827682cb022c0b241678116059a211c06508450276044809c88d3023c234442180ca1082213c065084d109603284248493018c124424580c60912123c063048d054e030815282ab01840aa414f80c2053a233c08f08cd027e044809e8147022405143278d720c9a194c6b90651139e35b84e689cb1adc27244e38d6e138a192c6b9064909ee046827a8db31ad436c470f8de21c3a2a6c6f50a99152637a85488dbb1ad436e44e18d6e1382388c6f10e211c56378871484f3023413c484f80d24322424c86d10bd20f6436883c8f9321b43e4483790fa21ea3fbc87d0fed1ebe43e87ae8efb21f43be472390ca1c8a40ac86510291e5643287948ec321943b047e190ea44c23efc7e10fbd1f0e3f087c28f671f843d947858fc21e1241ac8371069208e41b8822901f20dc40747fb906e1fea3c1c8370f05210e42c8848907f216441f47f990b21fe2395c8890e5520e644488429063222441c47d38fa620c240cc7d3103120163e98804905b213c4164817909e205a3c6c84f0f191c8643b87208f2721dc3c946f9910a1be243fc8830df121ee43d86f890c7220437c486190fe1be2352c8630d49216e43086a48e57216c35240198e560062393c72700311c8e39180188e431c8400c508f80c6423a85bc11300c242da8c7c1b1231d43de03590f6a0fb1b2c83e5059812a4162829c09520a5464e02d900088e3025c23840b7812202da059c09101653f7e0358fde849f01ac1274473812e11ca23bc09708ed095e035825684a701ac129425180d6094212ac06b04a90a1604a8284886b01b421a415f80d2057a058c091016102be04880ae816b024405a408180ce02027eac0931fa905d60498174a00701348015009809e40227e8c06b1fa13f6e0348fdaa323071c851c0692145463e045811102f2058a8acc59d088e45628c6c7bf0f6321643d850d981ea43628c5c6530e0d069603481c702bd068e0d287050345462632b82b6a30f14dc80f517ba2f61ea28c2c2c701f20ed41824fe58e360e347f24fdb80923f6a8c1c0d10ced46060138035086945fe0e585a503f545f686387ce905f164c3e8c4d50abd0f9e41787d087bf0f9c37f83de8ee321d43b8517b90ca1e541175179857a040c1894757838e039a064c0c90eae213c4168580a2ef0134822517585c619e28b9c067009a02022a2c5451fdd07962cd81e4a2e31d5c06450a58092019c8525135809a403203ec029004201f23cbc7970141021602780848ed30b74189475580be032402f875510ca1da489a814ea2a312a48a8516f837e453a8b6c08d21bd1f9e064875510ca1f9c8a0516b8fc61ce28b4c05f011e1ca48a1516782ee07e2886d10d03cd423e165908ea2cb1f943f7c8770fdd458e04a82d701cd11d604b84748ea3017c064875110ea1ce403b8007225d44ee02f913aa2c30f5c0fc515d80be45728afc0c90ea21d5443a88650e721f9c8aec0750012108223cc09708f1456e03582d901cd456603d90e303cd45360dd808b2299)) (q (ReplayFast.packedGroup 6 0x1de43bb87ab0e9609d4003809c9feb0e2c7fa53a38a86059a3a6c2c30e994e8603081c10eb14e7e1e383d306f94e76080818b015d4e6e26b84030d654e661658248a72f06fc0a7539581fe020217ec08f0c7608349ca82fd20794e5617c82770f4e0c043a953938d664e46254840308e520864218820a5530e1c954538f914a4e36464813511694e2e0358251005e039a9c4c3870e0d4e1e26693858da61aca81ac71b20694e0e0258082a7031a5c34c9328a6ff15b42d9537d89aa156494d851ca57f072495f53798c8e15dc9bc869f0d2e18f49bdd0990e1d4de62bb8647255e4dc29bbc6bd0dad4dd638187010352069c02880b2a6e71b4c28953718aee151a9b7c65b0b7618f29b6c3910cae02b415d536b880a104c01c5369872a0ee29b3c055016d4d967a28f570c763d7a9b1c23f1eb94d864ee861f12314d7e38c9186a6bb170c2178612a6ab1ae49aa535b8d924d6638c86eaa6af195415e535590c241741924ecb9d963d2c1988f84a6a7149c92653518d8e16ec7f7534f851e39429a6c0970126159c2ae534b805e093a41ac0970122194c246459f906a167a9a4c53526294d1e09684e48d4b1a9440784e0a68b0244016801d01264d0e0a381aaa68315cc246533f82fa139a997c12d265d4cf604880950caa0aea99dc319064d4cc61c7809101264cc2872c56921c94ce673d817b1c214a6694c86f8a66f1b0473fc6b5266d38ee43593329c5f02547178e3b02f605f473f4e3b9c5e024404a8e1502f238ea99bd0f326654cd629685b6a667189c36c53318ada07d40d4532f8d6a49a6291887f10c2203c934532d88ca151a995c4cb09c54c8e04b80930ac64c8a466c8a9116e04d4466532989c64c9e19393258f86204290bc091005a0074049921703454c8e267855e9dc3007401782349ceb0c4c15a45ed8bda1aca42bc85710c538be0488095012638bc770817f1ce94c8615d931f81ae032c189523f893248fa98ec5c30d654c6e92c863ea6131f0c98453198aee15223e8c09701261f4298bc03d00ea444c43653158d961bb2989c0d701960c3a988c73110c549b69368860a61f4a3c270530d8dea20da985c70507d14c2643986d89c8305f4720530785be086c1285305a13e053a981c2d925f94c0602a80b2a1031bc432586692101088611082230d654bfe359822307054bf61098250a5f70fdc266862f0835484e1f99212a5f304241eb830aa5ef12741f685e5084d4bd62f28424a5e711cc23c856524c54bc6047849b0fc14bbe1358f5ca5db0b440e190d2a5d7014497352e98b2e1612973c103053a02ca972c6c30e214b8e08492e18392039a242c56b090a1c1a96fc10925bb072c07352db85ae0c3a96cc3d7078e3e4a7e9c3b90fae1f643dd886b1fa5221e4438866a5af132c2a452d5885200e2965c06925954b36966836aa5a70bec7fb52d1a49e18fa967c68b0e6221ba966c6cb03924b32919d23308414b3610085350e2e0d8c37652cb80da145291dc493087a48ec21252c9807a11fc04f474d85161d32963c057028d1d3604e874d04e94b163048256a58706e40898162906b20d443f52c181ee124485352bf812a0b8407352bd821e044c70650a780c2429a95dc10f02fa4ae60dc91a30eea058a95bc05b00714ad62e486d10d654a6e252929aa18706cc8618154a56718fc958c39304e20df2957c82311222084421865d0c7a1a5438752ad8a5a14cc20d4315820602ca186c31501a20c32955d05d0fb14aa61d2831b06f94a9e2b980ad03594a962578ff8a547198430f868a82971c6438341458296007c0a252a18cba1c4294fc633230d4a7617083b0a5370fec21a52998f0a061294bc6550e0d4a5635c88628feb1fd4240529380aa121c1fa841aa5230c643e18324a51f203c43f528d8ac6133c27950e5899a439293dc64724f54a2e3268860a51305c40d546418c9621e441c8640a50f1b4c28e52858da60d62941c71b0b594a0643188430c8549fe35685d700b60fdc20d527d899a13ca93dc65d0c8149e60fa83e2a4ef0e4c1bf52758ace49d23fac8390fe949d60b8855aa4e7171c01c52718aee152a937c80f10e21b6a936c80b09c549ae43486daa4d321ac27186970db548962e39224a4cf133c2ac526582e2498e26a855aa4c30e24383525f83e607b4073525d85f60a5292dc135030949664218862a4af0e4c1dc52558df21a4c36d5253a1e61b5a928c2150509493e4358846a49b43cc36d4183811602240ef8182a497207c43586daa4931c6c383524789961532922c0630fd6434484d90d3001e0912921c0910202039a82bc01f04693bde2b99057071e039c04881a890b717ac41f885a9dab01540584ebf87ea11e275dcebb03723b5275dcebf1d76070477b4ebf837e06ec0e18ebe9dab06f40dd8ed4a4831d1c3f2523f87da110c91ec423247745ac03b488580c22214816814ea4731d943a25237858e0ed41ce52358ada06b2919d16b00e939a673785e51cd148c62b0856b02ea007c058522f809202c2916c121034915562aa8fd4a457034c2dac0d10ce916be2da86fd0b5d47ae04e91eb03c548a60839001809e4002913c1cd02bd48962e28038a44706fc198814ea44313542b085870ab118162ff86050d65487e1568706a43b15c438343fd87fe0ff4359521b8fda108290cc3f908350f761ee83d50e0d) (q (ReplayFast.packedGroup 6 0x16161ec920a8423066c1e0849f27ca474421b8067087a10ec6bd84150422165480e421180ce16142e98d69098a08422c2c089011e35242438d748423019c0358d6b040e08440348d6303820174869875b0f361f4c2c28d7d207a092412c83311ada50ec6b84d7d81be037403385d90cc219dc6be43c19d1e0f02a1fc7d30b0150f61e9818d03f150ee1e293d09d1f3a3c8e845e98cc217a2a1cc06d00d21ab4353851ca86f036c0139435871605d2a0fc7c306514f968e8806d00ce4f942778d6f087a3aaa9f2d41f00ce10f49f254318ede1f4c2c2541fa3a201b47478eaaa7cb4f946b747338e6613828e8c19b219b15d496550c18db241cc193509381ba036c38d83b09f8703d412f82c51af31f848538739000a01ca43bc06d283e0cbe21e88768337066c21e832e89e3083481e432f865e4ff46bc819b09e201b427e843728613e5e16590c09db3096c84e4915914603d4036806b1e323934020828f219a21b2451c2eb04be4fe2278c71b09e210f403693d11143111c7cb44f1887a01b443b84f11a5d21de2238fa889e30b1412f889b01ea1c5c38d806d114213c48e888769143112c8b78717123650cc48a489b80da01a42238ed889e33f0c2d38f0e833735e49fe832f086e01b40348067259621f40cd8d2f1b1a37fc2e98dbd040e50c438d87170b4e4f446d48ddd01f6096427884b5113513c6033806d27a2377469c891b122a1a0c3e5419b80da019c43e92cb086e10e4702849309e2174c6df819b00d6019c6e7820700d2364406e80db00ba1c6c38b85a727a236b46ef81b301f60b1412c889b1bea0ec419582430f36434c45088a30d06219244dc2c50366017419883b50486226c8495433910e43b2a18c4f1033716dca1280270036066c0a044f18056006c278942f8ad6106aa0fc06d00ce379c21c8dea883f0b14103828f0f2e028420f87490f360912a0ec25911554eee12c93baa7eb161c0ba51d58366079a7e2c6470f793d9606e80cd061d3cf60b88eb386360dfa6bcc32f1af24ff2758c02b0036194c20d4e8f89de4f926bcc52d27c9248e1c889229aef1b4c9e44d318d320c9a697c06d00d64fd47b245a1888e3cf227ec44708923f12197d3fd065e01b40338d730892111c0368eb11d663aac37388e721ca232447690ed10d2202427343c180da019c6b984491d6601ac74c85d3283e3a3a197c43d065d0cd612f890c865f019c19794070a6a50ba197c0671af2130421c806700d635ac0348d631ade00ac00d8d7709ea13f41978587286216842d18d67036603eca068493255a08442e894190e0e359404581131112437c6b8832b07810cbe0338d6f086e273ca06849308760cd469791d5113e0cbc4e24d2f81b6033403380fb01fa359c6b683d704010cd603480671ac6036c06681bf036635c4a0e8d66865f019c6b782111a6201ac6b580691ac634bc02e832f066a35f418b85ec8423019c0358d6b01ba033416882c51ae2446c6b6420f8422083c3954335a1a64344213801507e20fbc86f833528650cbe2f282d321a64344213801507e20fbc86f8335065e50ce36b872b10cd50c62d2942f887235da9edc7e921a240ac869800d21c137462e185d68bcf1ab435385188bc34f6c6e8411781ba033432a830e822b0b1402e875327761c842f385e1022a045c39588670dae239aa16c5570b2550ae168914e8c2b1eec19446118c2a1a9c30854298ade49f2771c0db019a0802718ce311dc605f471e4e3182fe05e471854278eca053aa12c5d10e0d487e244921ea847225c3f054218d7a1c3aa0fc25b115550761e3820088cf0fb4233541b837242a2a0cc0db004e3fd40ba43c181ba036c1e083b0a82f21a43dd8324a82b36546b38d4902f635926cad4151a9e05f46ca541582fe05e46a6489d80ce0224047889d1ab2121c6f45413912a429aa08c4c112ad503e03680671bce10ec6f7540d80da019c6bd843b1ae548f600b80072479364e036806900ce364c21d8d8ca81701b40338db1087636a2a04d40927d14f661c593d8a81314dc4605407a7d214dc9fe88c0a80b14dc9f454038e721f8c2105241a482027aa00c6cd06c24d629ffc6cb0dd54ff626088d6a3bf0c648ef53fb85fe0efa9fcc06d00d6019c6e593f79e3209947a653f580da01ac0338439088e372a9f9c2ff129d4fc612c825b1bbd4fae06f80db00da01a49f553ef8d964fb60368069099a14629f5c51909aa164a9eac8ab27aa22e29f4d2cb01be036c03680690b261b2c26a8518a7cf1c6498a53e5804e006c0a353e381b60334100838f03f54f863659358a7bf198438753dd876e1f7c44953db84b23782953c391254d4f662b38171034d4f5e08790a6a7ab08fc46e53d38ae215cc20d53d181ba033418953cf870e0f929e6c5670e0d4f2e7548d6d04c63a529e4c31b06bd4f1e12f825b1e514f1612f88aaa78701b403593c18b86184a9dfc06d00ce379c12d8f3688bf117c04253bda0160084127515d8e7e1fa421e915ca46f06d491b53bb858a40f29dcc71f04894ede35686b104494ed61c4837ea767081c9cac2d3048946de26391b7100101260249394a123013c84853b1a04a10d29d7c4ad08694eb62fe92fca757038c0698200a7530b7c14f830ea307034c8c153a7890e11d29d2c11102fa05923bcd07b049d1d36145877902c60014009874c8ef3) (ReplayFast.packedGroup 6 0xde4780911d056701ac0368eff041a0b2c07582750f5208e639e8073225a098c77d85d31e2107a60cb81dd00da01ac9e28efe83bb066c0cb803f00da01ac03480f303ba08e415981b31d923b3422484c121b2097c76d873b0e7e1e4c3c681e900d201b40358ec90ba63b1410382fb045d0ace0cb819b01e600fc036806b089213040f1878b0e7a01cc44f82b321b2174c7b442b380da174c7cd42b189be04ea11cc1dd0562065c079819b007e01b409680dd019a01ac034823909821d747aa8ecf27fa06cc6be856d246a4efc159924922051d7611c84370056006c9e98116847322940eec19b02fe05dc0cb80f300da0334035806900ba006c45182391d9e3b2471480b1015e12242438287022e3b5c7668d77011e124486c825f0e721d043f087b703ba0c1211cc02702ee036c0cd8197114605d40bf806d086e0334035801b021e06cc11c8d2f1eaa39346c680b1022e121c7a68f63011e12446cd875d06f2227c78c8f61058e40a26cdc06d00d63d8c0478d8d022e3d347a382c3258108e60cd810f01b605dc0138197114605d4223817f00da10dc11c8e611cd6363408b8e5b234e43626c6c02b0036159425ac4ed083508e606d802702ea0ac40cb819b019a006c05880af0aca195c11c84b510ee4ff4383938f0b46121c2748558896b15946b142398472033400d8487016108e66bb81b301e601b46c684b504713636046808f1f023e541bc825f229e3ee26bbc06d058a0b441658f9306f23dd211cc0cd003602bc14381b3021e03cc01f806d00ba1f843a981570e721e9c03990d9113e08e43ae82751ee9228e0bc817701e601b4066806b00d2017400d8e311dda3bcc75e80b103661224243848b1df2358c04784911de24364162908c8563065c0cd806d019a01ac034801b0e061bfc38293fd0b66228c0bb81791aee38c477680b1015e121c15282b11df23bcc6b18eef1dd2023c2488ebd113e0b2c81448a3832e066c9fe87050dfe16cc452859501e600fc03680691aee228c039873f0f1a078c0d981b11d79228e1c7839101ba03344514d778b0e50da4d5c4c111f1228e1858203113d0656066801b032a479244fc8a300da4fe43c4c25b1e59080e00d91bc832f01b4033819b1bce065c6fd82031b52227c2ca806700da01a46c681b3021e4384863878b0ede1f4c06d80cd004e006c07d81e30f1205dc0bf81791ab6366c05880af02ea48c432b85410e0e168c6fe84950b01227e033806d00d236340cd8de7040636a40d9810f21c2431c3c580fb0982078c0bb817f1ab603ec033806d00d236340d9810f21c240ac0358dcb019a017400d80af050e26ac6ec829d098212d46ee889f058a45c24d5c06700da01a46c681b3021e43843b387a700d6372c165820d04e90ab60bf82ac8ebb033400d82a1015d0ab6076809e840701b403381971bf601a46c6810f055a3b8c033806d00d236341e38df3037e01ac6e583d71bba0b14198820301fa12d486f88890112366c0c58d5a855b01b403381971bf601a46c693e5021e080c0fa836c840701ac03680671b9601a46c680db019a45fc0fc8dfd07ae0f1c0e08ddd1be60b1407e8331092a437c6bb8898832f10dc06d80cd0056006c28f819709be148420d875d055a080c2b581fa855b019c03680690a3e036c01391bf11ae366c9fa851484073ac4156870707b6080c3b0c5a725950ab6033806d00d23634087806b1b96037c06e942f21c21d9c3b687a707ce426c1568d9b06e20dcc6f98dd905a20cc41d1820d04f6092433485d90cf23802156c06700da01a46c6801b00d6372c066808b2576356c94980af1bf20a9415684911bba421c07e90a88ebb10dc0cb84df0056006c0368067083611ec75885250a4201a46c6810f025a03740bb85730eba356c02189ab0ec2366c0d581b9072243843b38747013e03bc97c49ab80ce01b46ad812d1b5206b407687888ec3147c0c68707219a01b40338dfd0b4e4fa44e7475d886e00ac00d841b0ae63ac4035806d00ce372c0348d8d252602b46fc808f0922358c6ee82c501fa429c0d981b91b524e746cd419780ce01b428f812d01b6009c4d5875d1ab61d846cd8175032e49f4464476180ce01b409689ab0eba356c28f80cd00361d8405880af237e122432b806d00d214541c4870707b6169c10151bf80ce01b46d4817911491d8628f812d119215c493e475d80ce01b40348d8d021e1d746cd81b9237e51023aec04300ce01b40348d8d021e01ac6e580dd01b6009c0ba817702761d743b087650e92488c8708df3017206cc1bc809d1b523764143828b25f34be46ee49ab8a3e01b4034928d0a2a161ca0389a70a4e26aaa20c04302fa04eaa17c06700da01a46c681bf037237cc1b88d9aa81b00ac00d8569285d4f962d585a9086e036c066853b1d62482e383918f87a60e2c0fc478980ce01b40348d8d0366043c0358dcb2416078c3c58789218e1dcc9118df306e2463c6cd520b80da019c0bf8d5b019a006c0bb91e5871202ba6ccc3791b314746036806b0d9e184a843c2c505963752747c32b02a935f68f280729aeb1b3c28e43c1851e0282108c5810fa61dba0cdd1d1078208440cd843d086e00ac00d841b09de50320cdc01b086e00ac10891d127ca1b9c20d84e9033615d403680690a3a1b4c1b44211a3a2009c00d90870421045e08b8d63a7a2)))) (q (q (ReplayFast.packedGroup 6 0x12146d18da1031e168c08b8daf1b4a070412c841e831f120c2d985872832063a242c47b01b6033403385ab0b4a12141e981f902ee063404f83670e920cac86390b7029e07046cf44bd886e10f4758802b01320dc400d841b090612d406d80cd281616ac8c78484896b10dc29f86e70dca502c9f1870686e310dc758802b0036106c06d80cd06e2405c2b9853f03f61b9ca0543718056006c20d8eb109190066249810f01be0374033805d1b56502c04783ed0ba63684023820700321fb497b8427224e36ca158c55702e908e60bf81791c69055e19a81970872055a0c7c12d00ce36540d188a482af065c24980670336063c6d6806b1b9e12cc0ab832b066237d421b84c111ae503484985b682af22540d9810f00ba08e407d8156847301ac0338dcf058a0b446ef943b1be9063e2598197033610dc033849310ee08e41b882b1037e063c6fa42b1821e019c02e814f02ae1d9c044808f00061d7c6af8e03090e0ac21b8c06701ba03f425e418f886e019c0c7940d033604b40dc8d9d06e212d211cc0db065612cc0cd810f00ce065c249875d01ba01ac6e78331076237d20c7c0db00ce066c09684b3021e065c24985a91bea1d7406e818f06560ec20c7c4b3032e019c0cd810f09261d7411c812d0b52036c06681ff0ec221dc0ed806b1b9e01740ab81b90982501c6ce896f139e063c08b893b121a377c12c8fd290ef01ac0338dcf01ba0b1425ecfff1bbd08e603384c3097a03c407e89931abe377c11c848b1ac516a603380db019a1d740ff876100d6373c02e839305a20cc40df85a902ae130c25e80fd1326377c11c8d628ec302240458d5f031636723aec06b00ce373c02e83d7078e377c6fa82c501fa0cc40df889502ad16a621b806b00d21c0475884f328221aa42d0c6b106bd12d625a927d1d6112d63b087068967066c0338335281e12cc02385d31b7512ce43b847b0eba019c19a8437033601a46c5810f032e124c25a81c10b52376c2d087670ebe1d1c259940f00d6372406e80cd00ba226475885d31b76081c39083ed1bd2120c24383dd1ab203c488e80a09133019c0348d8b021e04b406d80cd09be04ec0bb90e503f521de0338335086e066c0348d8b021e21dc0cb8493096a07042d48ddb0b421d9c3af84b3281e036c066802b0036106c26f84ed0ba2174c1ee8dbb008e459c09d475d8b421d9c3af833500ce066c0348d8b021e10dc0448003113a356423d82b08b53019c0348d8b00d6372416280fd282512d6259833500ce065c21d887700d601a46f685a50982501c4e785a912ae0d541c984b48b53501c4e7806700d2362c0358dc9066212d22d0c4b3066a019c0cb843b10ee066c0348d8b021e01ac6e4922303ba37b42d284c1280e273c25ad43313a912ce19a8067032e124c0cd80691b16043c6d38895036603ec26091a300ce01a46c581b300d6372402e878b21a6078c16882cb02f237946cc8dd6877b00ac00d848909690cd621e8196865f06cc159c10f21c107760e090e0832f065c03682b303ba11247d641dd80da0acc0cb806b1eaa03dc0ee8739096507761598197033601a40368ecf021e077419780f7066a16947d581c1092a0ef42d585a9019a006c3b885a11f0e0f2c3ae870706e20e2c1c48ef3015e4b0c0be8e608b4301b40358f5500ba097c1629422896744b42e98f36877b01a40368ecf00d63d5402e83551f460b44198889902ad0cd6159806d03ba01a4767832f0c32147c0358f55280e13044e78335077a0e4c198835512ad0ef60368f8703b63e8c1e5896f077a43fc36e4335832e01b415984c100d60cd47aa432f832e01b419782b383ba065c03682b309662284259843703ba066c0cb803f00da033400d80f51136043c451890b1a5e097c16290d90e761d7c3c985d30b42081c84e832b05621224245822f050e02bc0ce870707b645a2158c0cd0056006c058841b02ee0ac2485c06d09f9228e03684fd007e01b4697825f21b21cec3c985d30b42435c2238e6a913f036c066801b03f207ec05780b10b52122c81a44b3832e066c0ee82b300da228c2e9889f0dce00fc03480f700e61ce43b284b3278a3b34087922325b23e4c771890b0b4a0cac7cc89158382053a259c06d1146174c37382b3007e01ac0348ec91e9a043c034806d00d63b2407b889500ba227c03987390eca35dc7b082c7037e1f842598491118a24542438f629aef01a4036806b1d920f1c4858ee3065616940a781c11ecd242e1e3836691470acc451889512160f1c77185a5089201b4035805d1ed23e6c7e382c501ee43640e092109217228c036806b08923da47cd8fbd058a03dc12f916e914701b403484491db51ea617d83be8ebb0374066865506210ace1eb93d08473036c06685732335080e06d80cd1dc607e42d485ab03d3067438341dd832e066c036806b03ba3c1c77f81e91e0a080c7b282af04720aa477d825b019a006c0588d63121615b425c890c84733d9415784891ac5080e03680691d82043c0358eff007e10dc015801b1c7a03ac15982390e92027404f828708f6080c77d912d0e761d7c09d84df083508e60368e3d01d601ac77f803f04710ace0368e3d01d601a4760810f00d63bfc01f80dd019a38c43ae8f0d037e0b441989223229e1db412d83e71df60e741d9830b050e0a6c1598f008ebb0374066806d078a) (ReplayFast.packedGroup 6 0x13640ad9286a0b304d44f850538d5a056c095503383be4cec95583be977f345c6228d1d1c7a2d22585cb0b180e2efc71e8c0ca03b0c2415f4fd986324d421ddd1af07753f4e32d8cfc9f8f221c36d4fbd898232ea432c65d10c93ee693d865d1086223c3884fab90d643b27ccc6f11dfd3e5635a86b717e53e4e33092e49f0307140734f75906e21a48764f6780c2430a7b2c13513f53d8637992809e331bc441b886926ed3c363788f058d7a39fa780c5210a4632e277fd27b0c8e496277dc6cb0d653be616b83129de71b3c31a4ef1a49e49ea4bfc01912fd3bbe0ef81809ddb046c0a44ee9838a07fa772c8431b353b8e2718edb8d460c9a76bc6b7026a4a62767c6f10d7a4932766d0f30db93b269bb84d317853b16290852317b53b0637886f3181d3af607b91b68e9b0b1c3a64eb181da47aa735c0f720d5396e25492f28bd31b0c2f44e4181ee457271ec62326c538d603192ec9c6303cc0f14e29892a4ba2701c0f7247522160e088849bfb0b0c8d24dfb81ee40ca65fc6af197d0f0602283c09bdb19749bc4db3837a4e8a6d7c647255d36ae25092f49b470b6c9714da182264ae26cfc2cd04e9220601e88808f971ad43e54d7d8ace35f269ac5631a6932ce10e8cb2877b07441de4d9d83a20ac2156c0430559366e323936e9b330b9c9624d93872a217a6c8c1d72299363e2b392649b1b0484913486d81d621b20cec5f10339362e29893ee9b131c5c9a4455583a215526c3cd611b0602ca6c2c3f508e5360e0108023050a03942394d818bca22726bfc69f0a9935f60b8855c9aef05c42ad8d638d620e0a6b0c0d101a60a1401b8472920712bc17180e68c8319044814d5f8de21bd44e146418c82238a6aec6551251353e43586d89a9707d49bf4d3582e216a2320c6450c82023c0468d3524f6352a6a6c213049d352e32a892e9a6b191437986b924b1190637986b9011e02343208089011a3f9c3418294927f0c6c1ab491f8a761bb2481c93f0caa247c17c89029a674dcc8c8493f927e195448f8645011e022404682950f5a20e493d894a9a5f0b6412a4d2da2be000c00892329a5700cc1c2837d20f60e2c26a8174997f0dfc1c2838920b132ce19e8252964b084c12949cf802210824d5c6af0c25248e07a889c921b1ac41ad490b8e7201d247cd09f00e9228e1e392cc91430a248c2489f895245d244ed23d2771226e106939891333ec47db863b1ef922563278b9890fb32fc3288b94847308e47208ee490ef15a42794859821216ba3dac795196e196c65d47958cc2197465947918da2170c30647898c36189c59244fd89fa21f23b0c10706251d761c1829b20951a1e27e88591c0913f621e84fc87b700f41ed46718ed60552337c0ff245d16a6267855a8b471acc1fc84e98b9600e225ec6bd1fb21c3a25ac3b1070e0e0a259c5f5275d107e10d905287b703ac8d043d3a7ee097c3c443bd894e50b21b9c121212d0dc6367860c86cf074c1d843358cde0394338419d8d4e1ab483d82d904a1066e8688420832f07ec81a81f882af0c647f7411791ae148ca0488e680bb17949ca401980ba00640cb843d00d2019c21c8d9080bb01a403380190966065c21b833500ba045c21e8d8107b6364c0ab901c822f065c21e81db00ba0cd400c819b025a10dc03480670056006c08b8d4b02fe067420d89ab09da06b20cec19b003201a403381171a9605fc0ed805d066a04b44d581958ae606b208bc067003201a46998d35066a147c2598197086e0ef421d8d9309821b9c08b89cf1b121b744348687106d017619a93e300d2019c00c8197087a3604033801900d201ac6c284b3032e066c2498d93098203ec2e98d83008e081c0ce8d89058a0d9c6a5819500ba35fc1c8817911f10d9e260819b02fe0a3c49189aa833b1c143818d6280bb0d9c066806900ce017400d8195016602bc6bf8487033a04446c78d8107da06c4857436780d2019c046808b1b0e0dcc6bf433580320cd403480671b260d9c2e98d8286cf01a400c8067066a10dc259940d022e3624035941d1b09080e0c580b082af13b4a12401982ae00ac00d84c111ae4ab40cd8019098203ec0d9810f082a4384863878b271a078a0c7c207277500660cb843b087a10dc0ab819b0966019c0c780190406502c6a786e7077a045c29f8da501fa1054033806b1b460b14066801b0166174c1438da1008e081c12c822f0f221e5485987b504860c1419583b306cd080e06d80cd00ce00ac00d81fb27c60f6c08a841b09da1c1c2e886550166358208ac573231500660c78197087610f421b81570966066c033940d003216ac08a83711ac2227c24581f504050dc62e880db019a482a08ac1570b4a16ac21b940d032e10ec21e819b00ce00ac00d841b0a760dc46b085d3022a011c6a84371819a006c44f80b303ea1954101411582ae10dc015801b083613a425981970876124c21e851f00d6019c2e985d1083e1c1c2ac837107a650dc1018d4d1aba354c6968d2b1aa2355c04581b907da081c12c80fd02290066015801b255a019c21e8d4f090e01ac00c8da2831f065c0ab819b096604b40c790e527f90f6e1ed8ee2890b04b4872441f8056037c06d80cd08e217442ad943d0e0d0dc62c2836c831f03c40218099087a10dc087806b00ce0174015801b08363ac423d8371090612d425e86e70ba6)) (q (ReplayFast.packedGroup 6 0x206c43188430aee49c49b881610d3e1a5c321871304e2514a961cd3528d949ae61c865d24f6457431e827107261a7c1c081610a9949a68b39151a2a2184a8aec65d0c7a1a543884ad98de21bd4689454f9f9e1ec43ed83b6832b04b40ed81a6830f06541fa8ad90d72118c2a78b8f08ee519ca4194850d722e3c9ef81350de249a40c3454f832a2b64207926b22ba153c7de92c3259b148453952c38d721bc4430880b21f6139a935c6b919ea2e9c68f8ae50c9e1bc49744c4f989e2d448c2c22d27710eee36092c2832b0fd456c8483081e4b141dd819522bb193c2608b82832b194c7fa840f0d72118c2a781950e323c048c2915d1a26482e37a926aa2bb46dc78c8625194d0656207846318ae06548ae8bb298af130462b4195890e1ae423182fb032a04b47de86f110c221e4405881b09ce424c2908ca6832b0e2c0ca81db1f7a1ae43788eef906e1f5c1df454f8982327a1ddcad907ea120c35c8d1f0de20eea241cd8f08ed0eee5d3864f19ea0e2c2318483090e4b1468384cb10c221e4405881b241613920c3cb8f0d721bc4430905d030e4f7c09a9473281212fc99d8c28830f1ae4378887f0f062184405905d25764f7c09a948703be4cec77792cd030e0584382854f07762dbc979933e87771ae417d809b077630a4759c3931d65521e25f8c62a90b12fc6725483897e3312a40d36f15d551fe3278bb0a8fb193c5d9547b99da51d467d547980720c842d153df897e2b7a8ded2a9074a4f7a56ccad928da34d42679479082a4aec8de54798d72118c20a9478969308b45a454498a4e29ca56cd46d1a6a1ae4231841528f22e3c2088fbd15b212fc2938c9495b31bc478c887f0c4a1fec64a8b8328922b62a3ccb8f28cd51de3278a2a971f19343278b8ea37b46f4a3954758aee449aa39c4bf19c551c626691bca8df1af43608c50a8db1054a35c3f508ed51a602880aea8cf347c66b8ae5174e1bc49bc51bd8a6246f2a32cc3f18f20e5468a54638aee364aa30c6a306324dc4629545f883e0df2a2ec16120bd516e3798860a8b30e0c1bf82e10509515e35a924ca8ab1aac1bf52538d6a494aa29c393070120ce41986daa8a30c6c9c3544f825a4ceaa26cbab045a2d32a25c2810579512604d8480a0df1e0c837544786360eb41be539d9a424e7468c544581f2063a93bc1df26d141d62bb881f111a49c483a816124ed510e35c9394a8830e547fb543d85ee3fda84cc669273a4264972543b86361b3435954378d56184aa17c64b106d50b61168292a84b1ae441b54238e5e1b62a0fc31b0709477e1ca91dea45f1b3c430886b249a1b6428f8619245e144a8aec6f10d6e2e7c8ae8ba6a8231f0ca08541d849e184aa0cc6690d861c3aa0bc52124d7132c987485d863221749355413a0ba504634c8324a81f05841c0540d820202baa05c70d1fed47d60ba91f507014c9e99384e6a8130c6c95483a50d9a0d8420f8356a7fb1b341b08356a7f320c443353f7844e49ca92bc1db24ad49ce2eb841724e54fd637886bd25854d0e9ee9210a58b0e2c2b292c508d605c46bb855b0d620dfc1708487082e0a140d4934300524afa9f7c31b0da20d6a9f4c51f203d4f9626a9372a7c71b4c98e530f8d6e4c3a955d2ab09a54d0e0549342a7bf107c49f53d38a6a16b29e2cc110cd230229dfcc050cd22ffa9ddc65924214ee618c83249aef159c1c58d76a75f507c37c53a3870e052a9cec5bb0cd218f29ccc64b0c922d6a9cad2910df14e361c3831b074a0dfa9bcc09b10fe1fec240536f8a464d8e09a91a0a69300644a8532986324b628cfc1df233d4be61ca919ea5ef0bac15b52f58a4646869c091a0a5e7147c9b952ed89aa4a1a974c13510fe1f04193880f25c71a8c2725073a0e61b5a96cc22706494b36777816124c54b1626e81730ab51f063e087c3101e1be434d84e49db73b6c27252c38d72493284ec64921394ad618d92b4a5770fec2528472a33b013c2304893a33a224a8fac17523e94ae6617839519e14abe1be81cf02e94aae18c9416a51f170c940c6cf0d6534ce6998514a4cb038c1d8525983be27fa831d0630a99493e1c6814aa49700644c549678032259a4a0c6b50d722502924c0350046051a91dd27b166638ee71d884698df31bc6338c71246237b463451eb87260cda015c02b23d548c638b8706a45f1ab4306522789ae00e28b7d16f1805484636283950e21482e923812d02c206aa8f5c0df08f147963678512a37f1b3c30b51bd8d96144a6bfcd7f0d1e1a4432188210a9935fe43c8f61103635fa111c223042a175a881cbeb22062fc28dbc6bd0a46492c84951af8c36449c7d5cfab1119469e29185251959469631286d6a34707340908174a3431b6c771c8690f762024771519b8a3e4ca28c7c6f11ee9462e43486d8a30b34a468886f122b9440e8818bf4a2df2ff46f68c10a2d321a436e4d31906e2184434905d1a621b628b3c62d0b86435a8afd28f09c945767f890929b4f1b9c6d350ff8c5a43fa893c6c327bd43fea0090fea20737b45f650ff849e184286cc6cb0a6e144a86bc6c90c19320e3308c82a19b198467d4f8da0ba0ca2781cf030b363e32861c135140542a620080350d9614749cd831b02bd42762dd8f60a127132c9b85033826a40ca843c03906461a1e26c86b289fb13f434350658996491c83284e0a0d7) (q (ReplayFast.packedGroup 6 0x5162310c62119f233cc3348cf4a9772ccc1168b96a9731acc9f594829b170e2c1bf838129520c846c554b78ae6194c3598d2506460dd48128479091a0244a4180db01ba47caa24c1472891188667c8cf3193a18843e554b59a12132c67b54b389ca33da762cec517b6300c2908bf29d8b52cc762852717a552ce5eb852517d952c62938c189e132a8453a8521151d3b467688f091bd63e2c7da8fa900c206cc07c843d059234b2a57d4af0a46149c53554af94de1494544418781aa061a962d2c51af952b604880970919230600c88c0a95702a494984b101cd52a604980252919529e1118d8a9e273c4c2cd8fc8a94301ac20f9497a9060df2a48c029044a0a0c073545d9a4a51e4812806b00da037433a86169b17525ca4348d3812600bca2c48b78d7a1b0435f8c4c8907234c2058419090613346c586cb1a4a22dca4348d3a8ba15c4469545d89061054208916fa2de28ec1c5949128ba149ca5054a5897e528e2608bd0a8bb51745f354a197b62f745ac8bd917aa1ad43289452a93f1ad441b549b8b76196c31f4bfb8dea1bcc5fd549389822f52604c6250c3a3022a48d49b292652443128bdd17a2264c5ea549ba932526c521865d097a15dca4ec4bf17c1526e2608bd8a9332f8c25d8bd69de73bcc35954398b2650e2a4bc0dd050952561c59459034e06ac01081f1016551261c5944906fe07240d34b018c4a189c58054938c4a2f62a48c62517ad45be6068bfd17ce11948b74ecd8d6a3b32a47c65117c952361bf8381012a520aa45c093012a0e02a44c0cb01aa080490b54878716520c01c816d28b1520e1908323007151fe049809103554b0604792c0a8fb171c1124d878716417c1c080d11b0e51c610081a8a0471ae481154678de64b4aa24c1a70356040410053dd8dea1bcc688525590e649528a8c2fb076d41ae16b82849a6b2e3c5d38d0718fa0bec37a8ff693371bcc61c8c2510f2206c7f044838ae2120c469c4cf1a6a05c42af84a7082a36123fcc65d2841120e469841520d626848a887f9090610444cd47f991a6105483589a10aea1ae466d8bab1a16347c23286f51fe6218c37c869f0d461fe43e18f6109020a34192506b91a610541c5841122a241ac9ee8b8f28922a0c54c86b928a7119497454498822519a9eecb8f28a62aaa835ca93153e234c20a9151082241ac4d251518832102c26685710d96501c29884f3027a349401c902501aa164a692c3210b8e1aca4d2ccd9097632ba4c9c4651bd9234e469899f132526864d086490c962e4a4d0cbb30ca233924cfc64728f9264e46989930906104420a899b097e10544d289a122a1266e67384b91979120e24186b90de6218443584111336105425f8c990c4a1b724cdc52714ed120e35c8ad910c221ac2089449197641dc692848328de1b6a469c415171e264ca38899b133e2a646c588d322a1267e35c85770de20e2c431887910863f5c40d93dc933751c44c984bf082a267c4cd915119c551c620884151326514ca33d46727ea149c536546d8b7619a495992e4a8cf1ae41c592e908ca3b3ca2ec52714d1514e35e86f10d72218443594490db5503e323864f173d4fde323947ea7bf4f7c324864b17214f7e5d8865119c54f7632e870f0e2a1a5434b83930c7e1524138940ea73718b43774b8f8c8e2e3a9b8c64f16dd4cfe39b9420a5871b4c49f4993932610542088cdb132f12ec6584993932610542088997199549a69ee8710932f12ec6524993882a2a7c83586470de21ae41c5886310f2210c7eb881b1fda33644c9899722a148ee18c8b2d245f08b41925151883210442058571099a51c4298927d027a4544365803906421aca8a8c5c70b864ec27f6c65d08ca3fb48ae863d04e20e4c34f838102c23f8287fcc5f24223092835c41508220e2c32386f10d7241ac2328ee51f32218c37c918f062e1fe43e18625064a12041468b80a0d71ae46488625231d3b9637884651f32218c43c827110863f5c1be839322b931be96790ec96932d241924c2f86461aca241c5c328a1061e07081d720bd00ae0c384632586363c0158b95172e37b45cd402b830e192c96186f30d72118c8208c6f22a200ac43188431b3633f4364906a80574104325838b0de61ae423192e90cba00ac6178c670e3242642418475006e039425490ff10c63b946754c2f985e0bec95c93428057410418d94090d9a319c8358ceb00564e6c2415151830e4b0c820864b0de61ae4231923b19e2340c431886110f2210c435881b1b3633f42e186cf24d230dc36086d9245e18648a8526988c60c6c359939b0992120c2a6909902c24e3438e523b830e4b0c637864b07161ae423192e90982326c20783f5090542663298ff498df192c1c586b908c633e432e933f0ca615cc91d814b0daa31bc17d9099186248441ca93dca133194c231838b0ae61b540a58c6f19f24104366802b19e641ae2e1862d24d100ae366831b05f6194c32e802b2082192c1c5809708c6366c84c884d108a0e4c3d9885306fa1a2c835939b04e218649fb8fcea67f197467486f3012e118c23a8cc101ca218c43c88431fae206c31e915d0d3e0e4ca2e8fe0a47733e467b865d0c960e2c32985730e0e1c7491d8c310632103c64e862521da21a443787bb108a1cc4192927b05121a2a91dc6bd255209c491d52f38c321a2a974c6f310f2) (ReplayFast.packedGroup 6 0x14849054c9b997a3c0465c4c8d8d72338c6738c2b25d21b142bb83190a8a18e43874bd3971e148c56c86b907762e047678c409703148c905480f8716120c4bf81771616203a4e6d26f2191203e56c86b910fe1fec40788231702311c66c8d2113a22734a5a8d091a3a331c18c86c51fe63fbc2328481296606f42e085bf008604c4393c1630eee1c9a5c0c6b915b221e441c8fd710fe208c5c08bd30a4a469c6488fed19492f4e35c887f101e0eec8648c3892ff2b6435c897f17122f4c6788c9b19de1af49a94bd397121ae46468cf70a4e2f4c6514cf795b21ae467b83bb186a514c61b4cf78d722f4c6644b89971219443248b98971333143258b8892ff2b6435c8cf7186233e464e897f0d824934222918e96c73fc496b487d890621f4762802b1c7a3e545b14f0188ca424a5b1cec917f60c6c41b88691dee2d8c5fe4ef79d92482a5fcc7011a1d2d8e5ea9077261e2d8c5fc4ec9a732523c5b04be9961a491c5f48465181d38f62418beb97be2fac4d2cbf108ca440a43ec02b10fa2692663ccd9296a34247f08d1c934b120c65093df0d720c6c1c589a5198e34665ed94589a1f069c0d581010165331e9ee887f1046058454c8cb5961a491c67384651a5132869ef86b9071633bc67b8c8d99fe331c23292e91a0530be1d292c29813132c7f04bdb804200dc20d4bbf8dea1bcc6834b6389924f8a43ec02b10fa2b6435c848316c626845c08523249a1a5c9874b8599e6412c2eb487d89061ae418d802b07162e1443e8cc9194612e467c487d8d722efc5e9887d17b6149c6468649193d2f6e2bb86bd0db6219c4358fd720ea1c3c31b847d19892f4e7678527191a326ca298c9e977f32744bf844527e92e1656c8b851342328c67c88370a4e45a25c2c6bd231e43b443e897f10ce21ac2bb90751fae1c3c31b8b990ca2331256cc6f315b12e066588d0b0a4a482a5bed2550f860c9434e869924992d8e5c786b9295e3b3a586c4cb26312c2e58586490c962e32585ccd70ca22e9a4bfccc10c9233d2432c5c70b8a521a399c38b19e6194c2eb8409209a521a310cbed097b13045e94433a5a21b621dec6f50de633b2015c40f297a00ac1c585732132120c1de84d50abe11b420b8d8b079e4a4c0d443bd8ca615cca5e94ad00560e2c67990990906105c8e285d7081218d46c586cf079e069c09684bd09920ef49fb93dd16fa1adc8af43bd8ae6194c1c5802b19e652b420b91c50812175c31a86cf097a13246c583930c320ef4329838b005633cc20b91c5297a10242eb84330c6912f6617945c8867426420b8d8b079a0f3c1e483a9074e0e4c36786530ae652b41c58cf3090625fca438ef7290634942198383083e3f74a558cf916762e6c17c8f02805752f43298171082e00ac04994390812529c954840f0bae4264241838b1a2a422c1c983a707920f344388335097a2c2c3108bdb161a2d8c9e28c0905f23e82310cec516021ccc43244bd8ca652f40b88417287200ac0498409294e4aa42eb838b1a2a422c1d388710726103c24186b90c424fdc9ee8b7d097a343c265930f0a423c0465a8b85210232f2310c653297a05c420b94390056024c20494a72552175c1c58d1521160e9c438909907920e4c20786210d7222dc5c085230db621a440490c909c2503c34d924c97032efc5c086270c362d1a5c0c3351f6e0ef432e84cb1a1518862eb822702e2120c31088718d9e184c30784330ce9188645b8621170221c4445888d0f7621ac19286db063252c25c0cc37167638f467e4871a54251ea399cec910d22024864949317ed12f69ee86b9188e3464a5a8fd91a3900ae015809328721024207861902da05c424186350d9e517426487331d8a12f4270880f10e21b745ed84c1180512f65f58bf117e62fb45fa865d0aee12f2399c1712872024c20486cf02da5174264840f09061ccc9fb93dd16fa3c249874b7d99ee1304650473382e250e41c5809308125284367816d28ba1ac41be8271081e120c3998b7d0a4614948d3864719622c8c5c0865d297d2df6a168b7d183333e42938ca296fb2df487688690f5e1eeca5d852727723062a16c6b10d9e0d7c28586170cb22a44876886910ce1ebc7eb94bb284215dc543473389921ccca1654bf85f231baa16c6b907161ac41be82710dba21a43d794bf133e2cec5cd82f9285952fe76788958c8e2252a5dcb33172e33d4a5d864705270be414954ab8d9e164c28384af0c2d2df6a5d852716f9345688b823506420df2687c6b91a2a34445d090811a1d2f06a3d8d008057103c20494bd074a0e4ca1c861902da024c24186350d9e5174264802b1d8a21942708807101e3f5c4388ec918222f04a558c0c90cb2fc45f9886517e900ae2048093081e18d4367943902da51741c98619090600ac2648171077a4f7478493f7261d52ae36292a0877b1ccc2918525077a469a399c7330db90ef6658865d0f9500ae84c94bd079a0f3c1e48379074e0e4c01584090126103c31a86cf287205b4a2e85d30c3205a42b98653090625fca4393b70bee17f41de94ab09192df6590822d16f952ae4bf8093295615d4784943315210ef6207897f0ca60ef2768c3190d820cda1dec0930ae6123405480492956039c29f8509091e3b42015c3bd005550e60b6816902e2024c2e385c5204a50e4a4354bd8e3a4262679c6af0b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c240ab49d989963f8453e495799d233047f68cf88c7305c45df86b9005627646158647106e1be443f885311161ecc4118c7f0cba2f9c31c895712df31cc9088c3892af197435c8171177e0e2c329864710fe208c37c87b3106e222c429841702c2024c923846312ae30544b786c510ca1c442eb83931a29255e2b9921112ae2db44328c0385f6300a31cc6b9177e20dc429863898ff05c420b85730ca605840498c8113aa2eac68582fb10ca491c2318c030cb618ec68d8fcf0c5a43ba5f3c31b02e2105c2b98c2b177e1ae43238879107221fc41186f90f6620dc4298161012619745f3924708c6289c4e2896f10ca300c58dc2f91635271632e857307162f4c17d8c030b86271443246398c321a2c5098a5f05ee289a0abc63902ad30ae2b98171082e2efc0b080930d72341c5d389c91a3e31f4265886505f6193c41b86f910fe214c3d988230a9a1524231940b1807193c329868b0c3212342eb8099044e0a625fcc6590cc2345c316824d0c1d27660b88bbf0d72120c5cb8cf518d233e444a82fb0cba4c444ec4bf1973a31cc17d862d0dc60c3419a8f9097cf05c454949d989061a2c2078c9d0c522cca015c02b1106276460184bf17cd27664ec84830716083c0b8802b11063e542b38d8f0aea3b045c78bf1190e3b045f885230b3d2fc67608bf1198e2fd24ecc4830056220c60086f31f2a2e3c41b888b041e220c6008d8f191a3012441c02b041e05c4441938d1b1e15d44ec8bf91d661ae45c78837111651cc6158c47097e339a623c65d0d8a1c3a615c4bf18552fe675986b9171e34746238d210d8a197489449d9841e363c2ba802b13b20e2c0b886b9171e159c2418bf90a4631fc379859f190f076c99781a698ff148c35c8b8f1d9e2ab25fcc4bf14f12766107817100562e3c441938d18fe1ae46c78575153e1bcc41b888b0ff231244ea89d906321b041dd8bf90a4a0c84191936b196131fe10786b90056120c5c78cf50de6363c6508cf891071ae44418c7f00564f7c1078d8f0aea3acc41b888b1b42322c643865d0e2a0e4c6c34da18aea4f7c71e84bf1b413ace37886f31a5136866738c2b072a368271ec38b02e20c6ca2c84d50da634926d0cce319ce1bcc32e883711161c526b1c4d50d6531fe441802b27be1ae468e8c7f0de620dc445820f1a3a05c41c58d8f1a4215d432e8d930e2a3acc6234cdf894e11ca441c38b041e05c42b3802b0906363c2ba871d0e0e358c6c3839319be2e3c35c888317363404a338c709b0f0e2c2b38171030e0e041bf80950d62361c2af4d63871605c435c8b0b1ac627646408d1f17561bcc17d88371fee1f5c1c983bf20be076c06893749ac72c2c0b8856707161bc4441839307020dfc35883170abe360c811812d1a1d337e29191a1025a33666878cb580aa06aa654c6f3106d328632e8575267d32362ba87f89823197417d8c6e981b0e04138863e841f00ac1078c0d17c212fc5fb4c0d841e3234606802b17ce119460184831d923e541c592e91821274e2e189d2991b00ac10784831f2a3234764838b194232a42918cb4998f197499f4cb58716120c015820f1f2a3b2477b8ca997be514c5fa4ca197e2303c2918ece991b0e2c6028bfb98022f8c7648bfb101f21fc43c88231fae20e47f64727970a0c84191936a841f00ac407820f0e4e2a62629d3b9045a2d0a627c37117630b9c1274849885e1182393d3dd1092358c5d8851f09961ae49ef88791fae21fc411838b189e32d40b08727191a11947f9909328c215d46548c528e4f4f749ef887f104632d40b0831b070609c465087271721328626584651fe6424c84e857519411c9e18d837f075e0e0c20f8cf327ba4f7c43c883919ce2f4c3698cdf0d6652ac3934c4f89064f749ef8879107221fc411838b19b2331c2328ff302c24e742ba872697634f7c35c886120ba21e47eb887f10462ec468e487d90fa4b5a5d8cbb1071634a465a857702c2313c5d8831b06fe0e4c8348699064a08b45a84d6390924f7c9054ca9a6a232863938d269093120c650420f8056083c5498ca9109134d61168b409953148c5c786b915b232a434b924c99ef2dcc5e98c7499732e2c5e98ccc99532e3c2918ad9261d2e0610a906a9093120c543420f805621241078b8f1701326e5868a8493a710bc1b8472799e618bc21786cf0c26144c20f8d62841f2a7c58586f5193632a435c86f510fe208c2658fe10116218482e88790f8a05dc6d0872713a6312418c86c106720c9410790228e4f1ae437a887f10463f84045846510c2417443c88390f8a3f5c1c581770d7a49ac18c8339064a408c031820f841e011c3934ca98d722c2c430905d171a48ec6124c9b86361bd435c8b0b10fe208c54f84cb071629f42328fe102c20e0c1388f610d2a1a845fcc38b28b2008435c886110d61b648118619025a2fe45c24bd3a10219a42dd92b2939b0e4c69a487d8b320efa424c87d1092120c5c48a8d08ca2a4435c838b25d121f642484830d72332437a8b8910f23f5c66286bd0aee1974387484989062e2437a86b9198221fc43c88231fae20e443e8cf88e4f1bd47f988491fc206f42df81110e4d21f62418cf507163fb2407c02b22de21f4015880e92ff1b044e6480f89060e2c4bf880f15b20e2c5e993df193632a425c8cd099371ae443c8fd710fe208c65a8c8d1936) (ReplayFast.packedGroup 6 0x175c20494871a2a084c1d68870903f120c56c86b9103e27245c788370df221fc3eb888b0f86208c5e0948507162e9458d8b0b02c231dc5cf8cf3172f0bec4d84b0b8aee2c2a4e4c483082e21f40b089c9081e2e5a4e4c895133e503c2bb8b0d21d62c2a43ec7330812272240fc48315b21ae41c5881f171e275441b887f02c21f5c445882317822e946448bb31a260bec43e920a974b2c3425f8cce903f103c1c5831b0ca62e140b08483172e22544cf940f161a207c40592cd21912e5e56c883710fe214c445882317822e5c5868fbc972f343463b8ca7173e2e3630e8af496ff340465d94171a252dd635c887f104620dc4458b71161a333c25c8ca696e333b4636946318692d2635883230abe129c38ac4730046051c68746df80561b7c38a862d0c6618640ab86f30d722e3c41b8853097e130462a8af516f527366648cf119fa25be2328d9a912322445cd46df8056120c1c586530ae64264a5686e10dbe25bc0b892c519e6105c20484d52971269e1c1929d06fd25be01590990dbe1b842b986330ca652b438a862d0c32055c241838b082e269c0b0896f0d621abc204948329724b2a4d3c4170056426436f8483071633cc2048d8b134e1ac4a5b49a78ae60e2c4d3496f8c8e1bcc35c896f10fe208c4e68afb09822e1a57dcb0d09822dfa4e6c6f30d7220dc42989cd15ea130462c4af585f61a2c26087b4939b1bcc43c883910fe208c41b885317a62c3459f8cf70cba27324b7c6f30d7220dc429889116e22e6c57a865d05fe1a2a448c6f3106e214c4488cfd18e2196c3ca48918de621e441c883710a62f4c32e8c6b0f2b0bec3454715805618b431981570d721c545c787951b1e15d457d8891106e25ba336d45909ba19b257dc6f11f7925be4458b4891230e2c0b88483005618cc4484795805618cc38a8b8f0c5a055c35c848315b220dc4458bc112de058457d8fbd11161e5458d839518ad2bee1c5848311230c6c68c471580560c34316863302ae1ae4241838b21321b843718715112205c4962857516ea2db43278b7717062bec29082ff1f152dd63788c89176632ec17d85211a8d2db63168633106e222c31c8b499f7a2c2e58586c51b26320c3874b0ba24e312a448c157090600ac31690990dc61c542b986330d722b6420b889102c22c2c2048d8b07261e544048837281e193c864852117051e564458fbd16361b1438884c10f292c6e61e947518952c2e1c5831b134f5164019944891231ae44b7899f281e2c342bb88231122193c8938bac92df2b6443f88231f7a2c342608ca68e2b0cd41868c6d1732340467d82fb0cc23e42336c0212891055e35c802b12de1c64a0490991616055c68f8c490de61be43e18319289a0c920abc38b0056055c4b787192132269c3788b0b0d7220dc43f88791116208c41c865d0cda3fb45498d8f0aea1c52336c38b090600ac0ab896f0e3242644d3865d0de21ae45858837111650246608c250d8a311c38885750726363c1c08ccb04e219b42a18f98934f1bc458594090d722e9c62283190df21f0c5a44997906221424b7c38b02ae33cc35c802b0906269c585896f1902336c68f8bab0de620dc37c87d70f860bec4cb89b113aa31224d8c31927720efc193822703b604b42eb8701034d265e319899692df269c58581570d7200ac1c586f11362255c41b887f10f2222c411883912de363c2ba865d0e2b1c3c38a8695072630324b7c38b1616120c32e89d521fe3fb44b749d5863651645c28021006e1bec8c3841a92af1bc4585802b07161864316865d106e21fc43c88531116208c41c89571b1e15d4a0c8b4718f62e944e6c2f70d15255e32e868b12ae2e347f68b9c93631bc44d38b0b0716055c67986b90056335c63e88370df2218444587b3101626c44e68d8f0aea449c6c98d17188a1b2418d837f28b20e4c5fc8714939b2e9c63e82fb090633d466b8b0b071633cc35c8d07099627341388feb052a089c04c85d70e024d1c0d549cd8d7227341c049b18c6612ec65649a782ae1ae401589b10de6191c41b8853134e32044ea8bab0e660bec30c862d0d16276632d8d1a934f00ac35c815713621bcc1c58647106e222c24189a7258a15d4a03863928321ccc32e862d0e1e1b1462149a78716194c0ab8417134e2e1439984090636272606d80dd0762362a4d3c4170056055c35c89b10de60e2c2b98647106e214c4d3886110161be43d9888b213233cc316865d17e2102426584e51b1604b41c981ab25ca121c63d8c031749269e3238483134e2e5c63487330cba0bec97949b1974e272468f8c7d05f61ccc378864f0c3218b441b8d1710a6198434547338ae6194c20b94ad0e65266e5ba82ff15f1255e17d8b1a8c7333cc26a943a82af00ac241838b02e22efc0ab871921322c2c54f863902c22a4c336c6b910fe208c4ec46398d7220dc43f88791116208c41c895682af05c45df816d02c2024c35c802b09060e2c31c8b0b106e21fc43c888b104620e454f89570cda055c18d86cd13b22e744d88ccb17a6341431693e309763294384c7090f8f1bec8c347098c5a170c2eb927f26d610bc10986128cdb336c6048d0a82af1ae437c87c3106e222c3eb87c702ae2e744d98c7318720c641ca92112772364c9b4905121023fdc33681b72889055e35c887f104620dc44584cb248e3f842a4899b21fe)) (q (ReplayFast.packedGroup 6 0x1c9c0c388078c664d7a393c187081e201c107815709062fd40c3863313422b640ab838b0d6e25344a4887910362fa48c381610df61c9a403c20f030e055c2418beb15b21adc265880706364e642bb88791fe63f5c6238bb6900f18cc1c586b7273215dc56c8ee510f22f1c7eb881b1b262fa45db816113a9061e0c3820e8cdb0be434544bd8cba31ba0cac8451fae51b20c3c157030e1c6484c81952931061e336862d0c322b640ab8483030e426437084bd18022f2c5f68b5f0c8e4efc35b871385f6215a25ec4bd061a1c4c3e3c335181e2d945ee8bcf1816148417d865b1f3d1c4e18683350e262d845ec8bcd180e148417d86611f3d1c4e56c84c109c71adc5ac8bc50c964c4457a41878cda18b430c815709060e2c0c38c0117da301435b8956830f2e3ca498187178e2f7c5f286b709c519b656c8157090619b43898573082e194ca5684090f8e30146008bcb17da2d7c49d8bf70c8e1adc399948310f220dc37c8161103620e442987b3248e118c4e247c782ae120c25e871315b2055ca4984cb0f8e1484270880710362034586940702c21cca406c99f24151f1e35b8157126a2d645ee8bd90e66192c2bb816116c51c4e389815717c6120c389815717be1c4c0ab8be10e26055c3e385211ded1f1e0ab8bd08e27055c241838b08f62b647648713180a30045f68bf70d6e203a389c18709722f520c3c9a508f63b2425c818717b119b60ab848307161c6484c8ec9032a30145f18bed17ee4fa460090c9101a201c4218fd710363fb20cad4a3147212e45ee899317b1061e23286b725d212e45ee415789060e2c44181870e3242640ab81710ace363c0ca9459292a00840198146832b159c0b8838b1691055e0ca84bf02ad06562418883030e207c0ca81568b3f1bd43798cce832b1c6484c940115b2167c6728cc51852333c3628319171e15dc26586b907163fbc38988790b720e4c40d8b0d02c251540ca459f8e32461c38c909928022e3c56c86b910f21be43368fd710361f0c0b0859f193633243e38c20903f00ac0c387192132055c319862d103e363c2ba84bf0d722e3c38486f3106e222c2608c992832324a40fc719213218cc5c794090d722b6441b888b097e1c242608c8f1932305c3e3c577188d1c262608c948dbf0bfc57b466d8d721be43e1838b19e6346418b9023064a04b411385d70e0233622cfcb8b18464ee41168b2a89c71bcc41b8853097e138c2608b7a89c70bec34584c10cb6324a0c3c02b07161b7c271856702e2363c0c394070e66167c4d386b10abe18762538d848b3f05c41c5802b0ace120c679831b0cda50ea271cad90dbe055c35c802b0906138c30e85c30d921c244388b8f0df21f0c2cf87c718822e8c9dc822d16891f1e2e186c90b3e1ae456c8b8f0df21f0c40f84bf185a4ee411387c70bad207e25f8cc9282e32622cfcad90d722e3c41b888b0b3e19744e09211097e308a2cfc6b9171e21fc411883711160e2c2cf92e90aee05842328195188e308230ec4e315b21b7c0ab86b90056120c30e8b8f10f220e440f8865139a21f435c8b8f10fe208c37c87c3106e1f5c1c584cb112233845d78c85189a302417d816119e626c2448c6b910f220e44aa83191121255643c883926a222464b78c2c90cb1ae440f8ad9171e21e441c88371116214c1c5889110ca1ac4190832315f61b0c33485bb28321c4431f8575072609c41c0809312aa4364036936a92ab255457dcc3b18ea29b632e921092ab2e3c3348955138312fc62e4955a4222dac5c68c1a91234ba42bb8465283231846c98c26903f2b645c7848310f220e443f8823106e222c1c5831b13aa058440f886510fb12fc6694865897e32e240fc81f139a3024542481fa5d215dc58684652832330a30ec4e30dbe055c30e840f0906105c43e81610c8e2b64432881f098232aa40fc48315b2105c43e81610c8e024c432840902da05a432986b9103e224435794830bae2554113944291232b6435c8879107221fc4118653082e529c1c5837d07620374939822715f6510c5e98c3a90cb1ae441b887f10a6222c41188651122132c9058521183e3f6465b489199fa31c45cd8b8d194521962bb8b0d28321974619921118d5187627186df02ae00ac323840f07160c6c469841715b21ae42418b0b0c3a33c44e0886514d9187618d861d2416148453b461d99fa328c30e889096170e2c329831b170a058420b8ad90d72120c585887910722c6ca1c8a6da8761324987852114d92c6e5ca8bd319d52c2e1c5831b11a615dc43f9407104621942a484c92875207e5ca8ceb18ce4ae4840459fa5d22c342bb846518b6364c61044e395b21b7c0ab802b0906207c2e186c90e1221c45c7859f290a1ae443f88230df21f0c41b888b0fae1b242e1838b16e2138c5b88b0d085e31dc61e93bb06e1167e5c78ad916fe1ae45c786f90f8620dc44587d707162dc45ba84e382c2065463b8b9f172e30f20cac6b910c2202c37c87c30716132c2bb8b0b0df61c04374851f09c606542cf4b0b970a175c18b92d890e300ac36493c30b860e2c3298573082e1ccc2eb94ad02d21024a438d1504264534307470980561b249e185c309060e2c18d943b11a621c44ea816d0e12170ca1d831b0d92120c1c5927f0df61bac37484f70c26107c4e4c34106f921c61c5831b11a64f0c2e18653082e) (q (ReplayFast.packedGroup 6 0xce619c8e5d00c247622bcc6650af21c3a759c2e704a916262c485ac9cc70e1c2ad855f094e0fd45b0948c90bb1ae442e4ceb8e2e33aa377c6cb0ddd100e356855b0abe100c66f4e5d866e0ce40df90e088e3129c2384e558d621aac28b4e478b0205943b988289c8320fc4474e3d89b2146271dc6b5231d30ae32e8c2b07ca0bac6374da180b6307a29ec7170a7a1ba25e6c06f16fe2f32597c5e50bba3eb2491c2c512451fce323864d165d07a61c58381012a3fd432b905e833f067c0f442778c760b2424e847f1b420a2c004800708d209dc3d587f29b4311fc145863b059203f405087450f4a09e26c5c05f2279361e83d82529afb17f49094c89807e04440bc80f302ca322403a4d4b83820aca6a3c49907da1082696c599036e38c2695c1211b3916a62b185a89a4303d403b4d1d8e7e01d268dc2d10739346636589789a2f0e2c1bf4d15826a4cea4a0d0e300e920ce291883291c31b2c47386cf11ba1b2c4a0861b11da463c32388e08a5f14bc9f64d1380d601a435786a706b52e5e2e1806d00d62e5a687c62705f2193c6374d0b8c122f62681c4931c8133ae3658cea99f71c6c6a543c181de0f02633c56118cd2e162b38b8498ff195463f4cf985aa449267bc3211a5533d603093da8f3b1e7439f8073000e0912679ce41087a40ac0a88015000a48ca678c08b283533ae29a86e899d3012c0404cdb85fe3fda663c0590835330616e92de993f469c64f852719e932f6323864d19c5221e443937699734aa41d2829b07c932de053901c995b013c0414c4d812602446264cab8126025c2af4ca782b6179a650c15b0a32301c28b4c9d82b60d6a64dcbdf17cd3266355848299270e2c049809501aa035c8f994a8991f03bc3a64c8d8bae171420d48db91b6149c4614c8b8d5e1a9c1ac4c898ee61cea643c6070d6532161c781f52469320e26584e499031b443094c7f8b8e08c42eb4c7b823e06aa638c1ad0352046c9634c6d807205b4a464c6b8da64662634cf3f1c0a096c7b74c678b0e498a62ecf3b1cca0a347be46878d9e1a1a62dc093012a0e0a62cc6ff0359315e7b9934f1e4531567bd8f8b0516398a626c0cb01aa51c260fc097183d312e0eb837e988f311c7bb8e5d051a3cc2623cc4705120a3c72a4c479c8e0a2c7924c4186da0d5a61dcbdf105d2e160b78b84905f13549c2455d905e1572615c3930f95055e10b8156984f00cc82b4c1f87ea00e260dc6b51e31306631d8276982b10042384c0fa7d64b2a606c2e504a1301e2558434972b159c26e816f172a301666f855e972b159c5ca855b08e605bc812416b82d6156a601c6ab2786520a600c6d117be1aca5ffc03f00e92fee0d990a697f30fcc9d84baf975e36ec9e38f1684db08b41364bf783ae14525f8cf8b1e720a247bd4bed867e14625f4c43b0892379a5f3c6d30d0d2f7e18e8bde97cb038c21a45058a0a2f4e27c86b2975f2f4c5d74be39f963efc3868fc897bf0c7c01c4bd985ce094217ec2d305f92f560318fc297a7099412c8dc897a337bc5e6cf8f04be3d725e5d36b178b1b4c26c831f0d6513ce2b884d1007204f42794bc1978a2f0460c4bc7815a4d025e2ccbd1a0614846904bc18a4a148c6584baf9e964f1c6ed4bad80ca34b25d5c059028d22363e4888c974b15b49184ba3823a047c3594b978c5a1b243094b7f96fe3d2c1318dda972b159c2ac485190a248425c6c6b3024614625c5c0a703512e1626e855a8c2b18544294b7f84c209ac6e44b758c9a39fa5b8c4c1097e323a5b6c2ff10ad2dae7d5942096c30e9c8f74b5f944614945104b49951a14945394b458a32481c2894b1b88c246748054b0b851e0f6a57dc0d1019e0ec257bc021028e48d257ac6d10c1d276637886f31a0127561ca83b6939b19749679376938b14cc2db49c18b0e363a4d8c6c9136111ae1d683af08d526c638b853d20f126961ca87371f25234e445871088d70e2c469802b02e2516482d802901ce11ac2c48d7c92df15c4279482190423f824abc099035917262068b8a8b471b3c2d144e98b9213a24aac6bd1f8d253632e863e9293135c2e49280927b4414263493b8d5e0dc242ec6c110b924de1ca865d268524d618d945f127d224661c83951a15220e32e89d890fb05840d348718a6249f2377c5370ddd219641b87d70f51214683393b88f8f4bfca2c47338dea1bcc5cf47158fb60eda31cc5bb0d8e196c310c23f0bd5138e410863c857301b415c44838a2e146425585928647069c0d48051028d061e173877882af016c11a402b89c6061c0b88157090600ac49b83230e6618cc31044e3830e05c40ab838b0d6e138c0158c0116be24ec1918c0521321ccc31c87190c5a2eec5e58bff072a4202271c6b7030e05c40ab84830716138c015893d16c2193c38a9099258a1ccc38c85751d822db2271c18702e2055c379802b0e2a426438c94070e661864371862d0dc218cc19a84e3061a14843e3865d1f691c560c383238906363c015838b02e233cc2b386cb09aa163c359855f06461c523edc7310fb5207e35f8e3b1b35203e3138b10901b1f5c887420f8d6a3b3a0c3c157041e30040c3840f041e055c25f8be4841f055c1078bf7030e103c107815729391c9e17d82f91631083e0c3840f041d06563458853032a2142107c20f0906055c1c58bed180a1adc5fd420f841e) (ReplayFast.packedGroup 6 0x38bc4544025806223ec06b8025019600b400e802f01261864a00871926b60e1c040824f203e523429883c7078a051c90b89df119a08d445786111ad2099c6b648fb885e09da478c28d05163a2a33cc61919d619e2394c38718b519e69b08277085e2624314891886cb193c969427784ee035c06583650cf22494394831326791ca645788f10cf2032c06b830b04d209ac02f80970122021c00e8095005e024c11a88fb1e523cbc7738f2d1c863c841288347068212641f6844301d617647618f2b084606e41668728924b22bc47886cd0cf2186437f89250dd5258699c8e70928b38dc76e817d1cf524964ee8095012623ec1a0941e91e319e41b188f091f7035c065801d005e0c2c11a861091e3035406b86790c320ec49ff80250062007404986ff291919e601280d501b2032c06b861928023fcc00e8095005e024c8f784b50d564d641e289df046a22bc308c26304d609a478a436584ee2464134826b04c6035c065801d012a00bc049861106ca507c4ee830b046a3c541a08f2886cb09dc48c826304d2184406c80d701aa009406586191fe60d941898bcc8c232514049938d23de25841c989e906321b14897456f83be3bba29ed0d11a8d09de33c802f01ae094447d861101b2186433993610d9a48cc2b7853d04ee243c31489868adf1864919940101b2035c339802f04a203540658091005a007404a8999106a41a42b9856f03fe08d40a489db11e224924ccc02f01ae094413b89c7097e266213bc27713c6374a65fc31b18b509de04a8cbf012e3d8c04885dd0bb609da65fccbf0bba176c7a34cbf9f06177c7a449e38bbe380247dc67911f618424eec09501260c6c81d495d82fa38e247dc0d701961864189940126c119e630886190cf21e4215dc2bb046919e606c80d70ce9184630c861111f619e498948f181220254049895d13ba177c6ec8dbd11e235ca4eec091012a024c6e28db51ad623c61468d9511e119e647d9233012a024c30c89e323da40ec1e286790d564d644ee49e3a63e23ee91988fa93bf024404a8655249925766ad85df1aa523ee4ef895d01b2035c06a8091012a024c30c83b1096a470433c83870d5637e44ee8dcd26b20f1c487921704c223ec6ab8d9702f636924efc95d01ae00bc30c824f01ae035404a8093135612d24edc091012a25d66aa89751aa20a246ab497585160a346dc495d8c3248cc4ae897501ae02540498381197e1c0c92a497593c61bcc4b080d7012a00bc049861913ba095c4ed8385070247b44a286af0e0624b42eb864b044e4e524aed23323de18644ae89df0cf225d24efc0d7005e170c364941c93b734e42ef8d3692bb48cc937895d0cf3035c06c8679005e095c93591d892bb035c06c867913be25744ed865d072a37da937c0d901ae19d48b3526b8bbe373292acd4d1ba11846065802501aa036406b8ff30cea1842926c389057526ae35589aa997f184404a8093070a32fca1b52418122025470a8e110512385a91dc0d901aa025c04986cb0a7a1ba437e855ca467032c00e900a9b9b035c06c867701ae00bc12b80971b9a02549198dd30bb6276a919cdc50c76374a8f9c17b03c547be04a80931ba947b604a809307120e026eac38707011d360bd874c9b6f024407880fd1aad35566aa8db7051e37528ecce010bba372a6fcc0951bb2025c6fc8e010c76278c8b389daa3af194c9394d0f8cba343a8e2c389053a0b6c1c181cf01cd46a61c491a90502525a8d4c03902e652328d3c2bd2343040c058519d8de6191ca2b51998d6a186c42b518f954212fc5414a31946245be525813513dd45ae0bb9102a2d30f1c6c8515d8d824c249dc513da2d6351a892c1f50b6117a62f49127083a15d4289510d89263fee7fd8d46a20703c46a3847f248143fe0df82b2a1df148c54e50eb8da20d7a310c6c70c4143a67ae8ed306623e92219c5bb0cb6186c219426da1e209b286cc27125ed3dae1c8921c880310042a984789ea30a0481d4f1d80b249f2726c6f510c1370632a85d69937326c01c4cc1895e3302625c1d11895178672685e11b813936726825f04b63cca726cf1d04ca3d4213bcf6b1e9a09dc726509d8dca475a849c05f01ea0b0c8b85081806e00bc01480210716525a83cc5630e0d41de2bb9420a0eb15842b68174a0d31c0438282baa0cf49f402c903e92ff148c4bf505f80b2439282dc6c12665415e35b86b9146d409608d811f0ab538b60bf81791c5940767d185df1ea5091e16882469b0312846c04fc181d601da39bc1b501f61d6a388c6f30c8e1c44421863d22ba1a3c39b4711911e218c34687109aff1bcc6bf4f6d8d6e20da29dc7170a761ba27b1cfc11ec6176c7b64fc18bbe17747e04e739ce6384a742c023010139de7108e7702f63a12739ce7302f639f27f9d34b01cd3ef60208fbc9fe309ac03d4fef808201d27f6c65520693fae01e809c9fbb044c0b24fd9894e155c23a4fc98a82129c23a4fc78a8205d27e1c05902813efe16390aa9f7b09940394fab8f1a079a7ccc3ed0932108a7cac03d00e925064a081e69ef7026c5164f77836644340a74f61820a071c1004f3f8e2e16da792c0fb23513c8e2e190e89e33086c16f824e9e07012c0a34f01820a080277bd24508463b96008801720793b3e5338aa303be280a764c2dd228e3fe2762c43923d939762af861d0ab5)))) (q (q (ReplayFast.packedGroup 6 0x40a471284a10bfa38727b3c0bb1c4a35240798e1b035e038402f8f670656353478c82551c2238542fe85f71c3a389c2508f2f0e7a10f47f74f67817638946a480f31c3603848508e2705aa4b0c70e85fd04a24c1c70a8bd1011a388c2518f66a58706bc16a84a119ea3d9c04692b78022385421385d9260d4ace05d85d31c49076685b8e0c817702ec8958e26817738046a480f303b238340e88e230176386c07080db01aa4adc1348e111c32084c6a692b326060d2419e8e1d0c061acc0948f20a56f388c25192b706564224708902925733c640468e14a56f386c71180f3035e432c1f38cf8a56703cc0d780cf01c2110c24f8bad058e0b3470b8e150e4b0a6c18741d9817606bc6a4808b03b238742ed84a108861c943aa8269042638420ecc1db029a05840ec8bd10176352424b87558226022c0d780e10ea902ee0708d4901760b3c16a82c91c2a386c70b821b03a6073c7058e0d250238440208269232a4a76195824ea5030ebc844512381ee362a492c1c903ae383c4928e22845f0b3c71382c31c2e08bc8914db99b72385293fc5d9228149ce78c8e14a4df129c711526b820e4956027900aa45b48b43f4524d85b24c0c12a8f2d1c21490608487569c031a0470b4dd99c02376471251e7a3ce0552919c1bf00c20cc48ee90d321be1e6c0098248a3bb003400791dca267176421b842f1c3a019489942fd893a0bf2916d02b02a9485e0408d48a3b31d641f3832b246d35c60d981b50f27382c1a88e1a845f17dc71280d3019e0344065822f1a923d246fb422f8412182470e85f71c4a03a4020844304d201dc39c873b1ae21e4c70b8289045d35c66b88e038926125c70e86091c4d35c602085d91ae2380c70e4d718212383c074805f011a182471382cf20521f8470581b71ae1453e24984951ae23872891c1071a92042470780e901a2448c709914f225e0942890d09f2241453e07481071a92042470791231c2603448ec8e1d229e09428ecc1091c1e041c6a480e919e5453e07481071a92042470791231c26087410f80370366017c0698435189a10dc7108fef0b3a1ce439f873d0eca1e34797815523aa386c19583b315f544be24984951c3a2f447115123811a06cc165825b1db240a4a15832b092a125c70c8e1b1c46389c861c3c51b2142e60af8e0aa0d307040de81b71c1638349168e0e97cf0b94019812720d21acc5f386cf04ad41a601982e50c0236dc12b4fdf8fc636dc7ef8fd11c3a17642fb8425088638921a5c6d10696180c35950679c3242e47084f83820e385c22b8f089ec713ec7104f4980ce041c0734f47836a0b1c3f04f2f811a0b348694f2d84b63cae70c83471c253c861fc92b69e2b01ac7de80731c2200ec10983f900713c263448e249dcf13fc7104edda246079a761c04f086e020a75dc4230bbe389273bc1051a92371c132804100f139c610d838904264d5a721c3c51c3138e624b8e26856b084c70882b500422be62288080856b087c10e8c4d0436089c0698105020e385c15a8451043638541448e211c1e167401b843517a217f42d78e2504ce2be271bc3791c2938be3418e169c0304148004df987ae386203fc01f00fd37666ec8df78d12385a6ecce191b9a0b740828ffc9b9b19fc7134dc7887a10e46a490091c4137161a38e189b7712842124db99e3236de1a08e189b6b114404244f1811a13c26d2ce1506f238326cbc0fd05a6097c6cac43d1b0135ce2ab90409ae3143c7114d65a29e382a6adc8a31c31355e1328e109aab43442124d5189fe10e471048a39aa2383c0d281211146383470b81bd0376388c70d83c71b22354e3418e269aa306c46c68e0c9147363470681b10376383c70d8109114517b62f985ec9a73113c2594d37a95e3c22626c50109ee1aca5e8c5070a1a41ea0f0c0f303c122be4578a90979b2f7c94249eb8da6145a4f4ca2313da04d450e416b8ace05aa4f1c0230869277e0d9815493b703ac98b49c780a205224ccc059029126265038a11026a27aa4c3d30726060af2492c4a3205124668538cf511f7005421048f191e23cec7ae825b1bdd23c6478826304ba36ea478cf1704d23722459cb7f17a122be8618a4290ef09741318dc28cf3284c50581df13d518469e586111af6097c74e461191e209846b545e18bc221dc30886790bc221dc3088db890ff1b2c29886e890ef1784133826904ba371a33cc2611b69157609a92e32045151e26692808a7304d4811418190fe1e0c0c04239847239da012c0250c4e22ba271c53910ed009601288ea8577119432484e30a8d09de06c80d5012e024c2ae402581ae035430c8277003a00c4017802d004a4ec429b91870e3248ec04a86ff0cf247d438c88a8804b19e406582bb003a035401286190402024404981a3005a22a480f8531028d22a637e86ff18990aee364867901aa186415d93230a62133437484830dfa419a3a6c091012a1bec37f82bc857700740168143004a032c33c86c901ae024404a802f0c322334454874d0dd61bec37f8313057622ca3a6c0250196035c189802506c619e400e802d0286233445488fb0196020406a81ff04ee024401780930c3222cc11a933d0dfe407c28184f709f64f8c19d833d115e3aec4788d651ace35b46db8d710e9a3522478c26304d63a52459c091012a0ad445988f1248122a606a80cb03fe) (q (ReplayFast.packedGroup 6 0x1f424a8e2303ae386c0ea8e0b0662072c70781d1257a05642ce88a11eed01f60ac80711c2606bc69e807d0392383c3a888891c36074c0e781d71c164af4711859b0bf6388485390e105a61dbc40288190fa6131c29585291c5219347b686bd11a517ee2fd8d4901aa387422a90289113056403e87510392383c0388e1300c606bc16891710f1a222470581d51c46166c0f388a1819e03841d983b50626385a444c0711c26056416892328ea305640388e13011602fc70681cd039e382c9198e1a8bf705640388e130bf6022c001800d1c1a07340e78e0b1c3623e491145fb82b201f40388e13035e17ec71282631c021d422fdc0d51c3a038c2fd8e270bea484a2fdc15900fa01c470981af05a61d4412d82b58ba638420e4c15900e2384c0d781c7038a07247058e0d257a386c04582d12295056607b80fb02b101f62ec80d51c3a01f46a4845101aa387407180cf1d0a10d203ec5d901aa3874071807d056a1e6203ec0711c260b44120823d1c36367c03e42b58bb2035470e80711c26038c15a8e212426389413188a1000617ea15ac0d5089a387206ac0711c26035470581d31c360b440d781cd1c1a022c0e38e0f01f6018c4448d49087a124c86990d101c6038415a4889a052124c06a8e0b039a383404581af00e2384c03181c71c1e03ec0e98e1b05a2434c86880e301c210dc15ac4251b56176433b8e2681ab0ad470780fb092601c47098063035e033c6798d491112386c0e78e0d011603544ef90d321a2109484fc4370109277e0388e1301c60b4c1658e2708bf44fc70a40d5856a383c24980fb19e6352406a8e2100e2384c067845e91130ad4707849301f633cc6a480d51c4201c470980cf05a248cc22fc5df08be389215ac49300e20ad470940d5892601c470980d51c1e0ad66ec81c5039235247068e1b01ee222206ac439092601c47098063035e34f407d859d01aa1dbc86387ed100a206421084251b56131c29580110c9a434c162919881ab01c470989df01aa0ad27fec49f1ffa3872814c0cf01093ff6251849b1c4e387c1fd84b29f7b3fe47134e0185a2386c06a8d9fa13e01ea450c0711c26098c4508e23089601ec39c873d0eca38d406a8e1a8bf701c47098063035e42ec0458e0d039a073c2fd48a180e2384c0d781d503ae382ca158e1a8bf7359470d42b58662386a0ecd1fb08f1057607c80f502b3383c6ec8d4881ab06bc0e981cf2292382a05dc0f51f7901f60e981cf03b2382a038c07d00e235246e28ffc80e302ec03e81c71c1e03cc0e98e1b00e2033c07080730e721d043d287b701aa093c78c82050426385470888a11b3e44e470b40d59b8a01f205dc07d01c2036c06a80411c22084c128824f0da20d3c0ac8f2080fb01c4705815d1c4e17ec6a480bb00fa0ad22fdc5fb1c4a05747008e269b7336dc70d47558bfa094205dce0b00e206bc0708d49056a03cc05d8e2102aa40ac39f807b00e6112c22080411c4a38749d68e1082bb05740678021201636e470580bb2142388215ace0f0392386c0e58e23038a38340708db9049e05741958e27216e128c16a876d0eaa0f9c07a82b49b73383c0e481c5043a086c1c240bb9a9201c4079912f1c4e05741098e11008201cc39c87651b7202ec8144db9835e36e28a4d2bd21c144be6a480f300e206bc492807d225e000c002804121be384416492b32502385a897c07100fa03cc0d7912f00e60034982512f80be01c40d780f300fa465485d8e0d05aa073c70d4e01a4d638027fec0cf01c24ef2038cd0b00e13d9e6e68e249b7343840e792bc9a1710fc2fdc0cf200110fe712926b1bed01c60d780e11a9201c497e8251260e095470892c31c2a0cac7968e27011a0b3c7058e1906823d9c707912f01ee071495e90de80e310fc7128d4900be06bc06780e10bee17f42fd8e271c3a12840388e0b03a607340e38e1b1c1a383c16a808b01e61d4c3d38d0b049e3c641028e151b3e0a1c17c830f1c2d342e06d80d5049a3cb41a781591e423842038c43f1c4a17dc71385fd1c3a12846a480711a92033c070824f042638441328e170626352470c82651c2e0f5c1e28f671c1d01c670e8e270bb206bc19581550ede1fb4212842700e2004400a90df05aa0b3c6dc8e1a887f352406780e104d209ac7088e191c2e35341a383411c1602ec7fe8e0e82bb038412885f71c4a342c70e824f065617640d7815d21223524221843f1c46127c6e28e0b245a109221fc1d503ae072c70580bb1c1d057668580e104a217dc7128e21019e2fdc0ae8e2303aa072c7058e0f24aa02ea0aecd0b1c3a0384127849f087e05747054bf783a62fda850cd49035e084c70880412586428470d81c903a6073c7078e0b257a03cc8a450a1843608741c990a11c1e07141c250a18436385416683931a92084c961808d1c22010402f81af01e601cc85d873f0e821e343db88a11c2e4b148508e231c4a075405d8e0aa58b06bc2cc849f1c3a079c30483b31d914b0e708826920534284712443f835e0384128824f1a1617642fb832b1c3a38940aa843f19f31dbc3f68424924b12842518e1d09f6388a15accf91c2d01f619580cf01c2093c78c82131c2a384404682cf056a249403e8d48856b0cac78c8e15059e0234070824f042638440108255035e033c8148081056a10dc70e84a101f62462814cd490176) (ReplayFast.packedGroup 6 0x1dac21a85d909b2049470580bf021a070424a90df011647747068e13024e180a3b5c43702a640ac39f84511a921dac709814f1c2e10060ae8ff106df35f4712412b824a00cc24b84951c4e388c6cc831f1ae61004095414f8066053c16c836e8ed711446a4815320561cfc3b6909b086e02fc395876b1c2e02f40a7476b886e02fc1ae826313bd0d761ae80768e57097c338835d800e090a0a9c1251c1604340a9414f824a382c03080bf021a053c16d82d71c3638540df808d06ba056486944a18ed6226a0a7c1251c1602fc0868035004e00b403880e71e9203a40848d491c1e06cc0a790df2056022c001873f1c1a01d40938129086e11242fc8e2486df125c713860904a1076605f810d0066437c1958252824b04940ec8e2705c6048417481230709076609286831c2e0b64709806303b20484706808b017e0dbc25081590ea50dbe0908e0d024a1a0c70b82d71c2a0b64709820d03b2039405f810d006a1e9c3b9827b02ce18ec6434333889638820ecc12501ca03440908e0d017e009c01680b9037a06c40dd8e231c1e386c80c8dd91b460b947138d491c2e384c12f850f1c3a36042208ee6824b00b419981251c1e1cac71392411c5d04963958e270942048470681b1024a387c016802700e20ccc07380e906de384c031808b017e043401a91710eee0762196c54108f104963958e27093a00b401380710666039c074836f1c26018c0908e0d0116048c05f810d024a3874823832d1c4504963958e2706de384c2f281248e570ccc33a4125824a00b401380710666039c074836f1c26048470680bf021a12643958e23105a06c47078dd91b8e22746a4482d9aa23bda395c06301160cb60de91710eee36ca092c02d004e01c419980e7065a386c0928e270d06385c70c8343078a2bea092c02d06de384c1998c191c4a049409185ed0ced18161a18e18866705641968e1b066638641a188a28667123c069832d1c360dbc70980630242383404580bf22e21ddc1998e270d06385c721831286670434302432d82423834086832d0e561ddc1998605895e12a47118db31c3d0cce3958777065a05640908e0d07260dbc7098125024600b4019882d0bb218142f68e1d1c4a306419981bb017e043401a84f102ce1264643c54108f2387a60cc07104c2098c70b8f491a9120b633b832c8e5705640908e0d03760dbc7098063011602fc8a79170865b056419643338c163852196ce27024238340dd836f1c26018c04580bf1a7634f460c84a10eb245c4869909b105a43446438e1d0bca36ac2138437002e0fc41f7824906660cb46568e190e563524433844108861b5c7108e250dce2a9a643c1211c1a06ec28785031c4638843868e2898331b3c09281232639128609181210946128471190471c39182e9da828486df37141b746038c06182c3594885806609421b7c033049d02fe05f82c10066093c05f836f1c4e0b546dc475d887a3b0c6a44373910a382a1b7c02d0582009c05f8035003e00cca4184d904a203063008c86817f0b0470982d31c4e19d470982d31c4e12a470f84ad1c3a0fb42578e23004e0b2c70a82c51c2e0b4470d80c7018202fc0868035003e00b4a41837906de38346d9877521a21d7470882070e4601046a492291d863aea1b3c57506e6425c706810d0a06387421e83671c3e351c3f287731b650d9e84b803506860dcc1608c191c2e0f141b34c198592396c71348f98386228c1a18e1a91a74a6c4698e1711f2277e2278e2491f3129433f8fbc91a712949098f08843f087410f8c4d1c4200846be8e2701a610ac90b84470f6922860df873d00c205647978e150e721f8c00680150fc20b441638e131c2e49ac6a493070bb2182443a8e1c911306fc3ad91210fcf056403a843d0892111c70e8e251c420674626475b837e01840ac800300120014020814f1c221dbc86393030fda176443a8e1d0c12389c3a8c49705aa434a340c0631c2a023439c87e11c32063670d81bf1c1606ec70681b51c1e228c8b0833f031a0df2338c25f1a4117ee263847b0a3612ce2a0858084f303cc03a425d84ba070c0db8e1b1c1e390c900425d887a05642508065059e02348b887e10eb640ac39c87ed04ba09e42f28e13260634bc708832b008201dc9268e0b11f6245213cc08d059e128403281590fcd097603281590eb61fb493f41c985b20c3c1438313094e072470f91430fca1e9c12e8e15059e18ec13c425d894e387c8a187ed0e8610f40ac829b1e32384402083a500ee386c79682d51c1606fc6fd41d3859e30620e4c5d90392384c16c8313061e0e3432a8986839317642f292a51c4d06be70b8e250d02389a06accf5084101f61f98c0700fa384c30485fd1ecd01f6255850f1c16141c60385d9035e056403e8e250bea17e471382d319e248cc70683771c3501f60d784ab1bb2383c038802500fa035416082c51e92385a06acc070bb2143c70581b301aa386c0ac84f119e236920d7cdd91c1e143c70581b309f6301c2ec80c7092e389c2598e2500fa035470d91e70656364470c83c9203e0da206ac3310ce2091a03ec25d04c238448018e1680e301c46858d4880e301f421b815901aa38740388e1301c6111c2248e211c4a484c27d85d90bea140c7118e271c163ff4169923319e2386c0e78e0c80fb01f424a8e2301aa38747b180711c26))) (q (ReplayFast.packedGroup 6 0x12b470e91430fda1d0c2578e23089205642508e130c0e01d41a38d49000e00140208e112112084c790832b069e0dca250c3471a92098c03d443f8796383a1a3c347087d115e70b8e1108030b5c392435d861e0a1c0e940d5a4de387a008c493036610e406a80111231035621c80d486a712a416e8f48868f013c8f140d5836603520ecce1d1c260b140328159091e1a0c71384a9095e387c711808f07da1d74858800700e206dc0e08e0f1c1637646a48d470fd61fb484d874303b20d721a0ce270952387c2578e230eba0fb4047806502b2123c10d8e15058642c483481c103861e4a10fc21f0ea9055619984fb1c42111c2558e170a1e2f4470584010e721d94129825106560b940aa81bf1c35092670c83410492385a1a0c2cd04e202346b880f300d6017c00382eb068209ac1328e251c224764109848f00b6307c6be8e1f093238721a0ce171b6e386c1a08093283d0d066b8832b02ba001c18d92370f9e0f9c39e90cb1e2a0d4c705433384ae34ba170d2071c45095e70c824986560d1c1a0833d1c16222470d4245808203a413c80771c1e09940848e1683b30cac0af41af87e61a2471286831a72389a0a7ce250bea389a095ce0b037e3592092d1c11c3503061f98d3880fb0b6403e40bf836e4bc2003c0071c3a124c05f81af1c1d02fe0038e1d0182384c6e3802d004e04ac713814f1c46330470b81d91bb2352449185d9024a382c05f806102b209148e581bf23d2386a0ecc12b1c4e0304709814f1c46009c01681af1c1e37646608d4904be385a0d7c12b1c4e09140ac81251c1602fc0868bfa825705640038e1d024a382c00f86831c2e04ac7078cf3208a3522095c12b0d06385c0928e0b0182384c0ac80bf000e38742f282488257030470980071c3a049470580bf02b204ac71385e52466386c16d8e2e8257030470981251c1602fc08682e905c6386c70a81bf066245b2060c2571c1e37646a481d90bb20494705806101820b6470b815d017e0b7c70a808d05ca386c0df90d321a204ac7068129024e001c70e84250d9e110c0d742578182076416f8e15011a02fc16c8e1702ba0494705806105ca386c0df90d3218e043400f81511a9244cc04141d981820b6470b815d024a382c1728e1b037e0b7c70a808d03b103060958e0d0252049c0928e0b017e0434019815905c2389c060824504ae0cac86f81bf17ce386a170c0071c3a0494705810d00660b846a4843d110a176421287e92056093c19593971b710b869358e2e835f1acc2f88e24829f00cc0a78e13035e0b9494e81af024a382c0e0812b1c1a02fc086815921be023471b41af9c36001c70e810d024a382c0d789150ede1fb4863814f1c26070403080bf02b2437c79792b6835f053c709832b024a001c2ba812b1c1a04a40198d7504a5053e0928e0b035e0cc40a78e1a835f001c70e81af1c4e17940928e0b038202fc086815923ba437a0a7c14f1c2e001c70e81af1c4e1794199807106560b8470c4333824a382c08682d705b6385470d833109422452124d2331c3638641e29106835f06bc122c12b1c1a00d412241af82b206ba0a7c1251c16070405f810d02ba053c6a48dd91c1e429c0468e15025638340928e0b021a0de470d8331122a45f491b414f82ba049470581c1000e38740958e0d017e00d412f814f0bca389c0d78245811e387c254817308f106be0928e0b017e070408690a6829f4914772842682570494705808b000e387405f81590926506a05ed1431c3d01f66db824e800f02f46a4812b0bb2001c0928e0b017e00d4013802d029e384c1988e1b00fa02e40e081b30372388c7078e0d0956049c09483791b46385470b820d04be0914859873900f610dc2fc84fb0666389203ec1251c16001c0a78e131c320cc470d80bd1a9201f409585d9065602fc03881af0492385c170c3c5076109260928e0b017a352409585d9017e04340ae825f23561e720d7c2db05c2385c70a815d04be13c20a7c12b000e0cac01986090bfa43dc0d740bd825610bc00f808280fb02f403e8e1a817b04ac00381251c160cc470986091c7101f605e8d49091e009c016807100fa039c1748e3880fb3e0c03e84951c4502f605e848f0256001c195802d006601c412480d1029e389413582631c2e456c7094249849e384c1318e25029f17d471c40bd829e02f4062812b0bb2049470580bf021a01ec870902b0f3a384c30485fd1c4e38944928332829f03140928e0b021a4512095c14f024a382c013802d0492388c09581b3037e383c70d8da31c2e054e34191e91c4d04ae01a814f024a115c6a48159086a10dc70580bf021a43840a992c12056125c70f873f1c4e04ac03d8e1304c6166669c8e2488af00d40a78451086909260ac8035029e10d426c81251c1602fc0868575038212540a98d491bb2115c22a8e0f1c4a388428b85af214e166436588df0c3627420a9c035029e10d421b81251c1602fc08690e1214e40ac0018d1c829f049470580bf021a123c25584a51c46387c0e0808f02b2429a003c1251c1602fc0868007091e12ac2528e231c3e0704047815921bd001e01a876b086a176405f81590c06388c27d8e2100fa35244168153088e385c3b6902b029e426c39f8e1300ea001c124482d8c06388c27d8e21017e054c3b6902b2136111c39f84010e56384a301c159006a) (q (ReplayFast.packedGroup 6 0x10947138e1f0bb2227c70a82cb175a06dc170415d82b21f8c02e801701a20d1c6a483330bb21de42858e1d229e45020acc017068e35240ac8e1306661b3c0ae8e2109f241ec87b81591e55057602e83471a92005c0ac8e1306661b3c39c80cd0196001c22382451c224224109834f1e41056639c83471a9201c413180d584b602f615a8e2480e3017400b81091c1e03a41a38d49239a388428184ff1c3a388c24981b7017a0b4470c83671c35005e00b8e1d035e385a00bc0710e721f8c3ae8e17024a384c16283471a92017412f90b3000e042c2498421002e090c19581a480e3001c038815f068e352470b81251c26017406680cb000e0cac36981591c46142427f8e210882091470880d504323c820acc2c5068e352412f849f017a06dc7078dc709e21cac004921b0f4102f602e80e9068e352402f843d0179049600380711b8a057a05ed1cb000613c202ec0bd1c3a06bc02e40d5800e01c40af833f1c3102f620e805d017a384c16283471a92097c0ae80711b2e076421e84931c4e22742ec80d51c2a025417180e700d2382c092889702b104960df818d1c35035605e8e13068e352402e825f058a124c0ae843d113a17646cb8e27083a076406a8124831b07048f48e2282b3017c8e540d5817a384c106808d09260d1c6a4843d00ba0b1412f815d00be472c24983471a9210f402e80bd1c260b1412f80d504861e8485987390ce2002490d40d5837e0aaa05ec05d017a0b9c6a940bd80ba0bac05e8df71c4902f602e80bd0bee354a05ec0bd1c3a017417580711c5e09441a0938a817b17f410f85fd00e212b49c5405d868e352470b83731c4a017405e8e130bfa0cca05ece1700ba01b403880d5017a125c2488e271c3e0b7404b80e6817b035470c8e1700ba01b403880bd1c4e0b743b480e7078a47ba05ece17074202f470a82cb02b20d1c6a4805f031a0234869879b11360cac06a805d00da001c03881c91c3e025c07382db1c360cc485c41c9817a38541658159068e352402f818d011a1d643d5820d0c7609ea0c6c0bd1c32385c8f8818c81ab02f470a820d05960d1c6a48e1902b2385c02e805f01ca123c25584a5095a388c70f8e2701aa23e40e08e0a81ab02343ac87ab06b902f61a38d49017a096c22b40bd82b2385c02e806d074201c470c80d522c602f424784ab094a12b47088e231c3e389c103808f27660b4c84d82492079035670c81591c2e017403683a106e638941a38d4900be01c470a808d05963e5c3cd909b03920354073848f09561d64711824991f24e8470540d59c2a025c48780d51c3d072670a808d02b20d1c6a4805f05ba0b6c7138e1b031a1d4206ac5f51c4e18ec48940bd8802385a02ec05d1c3a0e8403880bd1c3e035470a809522c6456c70981c900d2382c1a38d49049237ec168825c849306cc0df843e81ab38741d083471a9202f470f91430fd6426c124829f1c260b2c44d80d51bf60aae1958d5b1c150a7e124827100ba01c403582d925523fca124c0bd1c3e387412491011c25092613883a1068e35248a187e50f4e08341658dfb0ed23864713818d03a60b6c88e40bd9c3a124c1a38d49087a056402e83a100be02f40e48e150626386416d8e1b031a355479741c980e24f448b140bd80ba01c404b915b1c2638741d080bd1c4e0b7407380691c16117c06ac493068e35240ac805f04e238641e28e1b031a0cc4797879b113502f624983471a9210f40ac83a100be0b4c124825b1c2238641eb83c51c1e386c0da84011c2a1a0479790d12276108a02ece1d01ca01741899155091e0e841a38d490392384c6fc8e0f01e6035471384af095202f47118e1f21a2023c71a825d9c86386a06ac3471a920b4c124825b1c22386414d83c51c2a063412e8dfb01a909261a38d4902b2365205ec3471a9212a405e41c9a2aa1c1438083731c4a261c2fb8e27068e35240e48e2304ba385412b8f1880bb039402e830f01ca0d1c6a484b106260a7c1558e151c22096c7098e191ffe0f147078e1b049239c487b44b181ca179202ec3a11c3a0d1c6a4805d240a1da42548e1f22861fb43a184f100823844155858480bb123c70e83471a920e840ac843d0e3e48f40728e2700ba384c2588e1f094e388c12e8e152752179618985858b0a3862258c48f1c3a0e841a38d49087a056491e871f1c4e01747098463039212c2278c43d00f110fe21f8e1a87430dcc71283a10ed2389c2788e130bca38742ec921301ca0c4a1d0c4f11c2617641b98e25074248141878e2701ca17949098e1c87430dcc71283a10c06113c70e460389e2384c2ec8602874313c470983070bb20e8470e86038bca0cd471345f184b6081c02091f700f10e862ec84f11c2601c494d85f109560e842568e268743388c70f8491011e05641d983471a92017c1698e431c361c340e1875907ce0e8411f865b16a517c603680e7006210d2278c5d90c050dce1a38d4906e617642f884f08c070d1c1998d488be30dcc01280710bba177c7138e1d05730b7415c43739c320dcc2f880dd223517c61a38d4900d6384c131806902b2386c168812a89e30ccc70944a1a0f609421b9cdcd004a0d1c6a4807105ba039c0ac8449095a12a470e8e1f22861fb43a1837309e248fc0208e112606128470944f1868e352413182691c264c0c7084373804a0d1c6a484a91c3e) (ReplayFast.packedGroup 6 0x47c91342aba2ea47041be429f823605d2148c11b038a05d213dc10104bb0144058425799a219445d0424989524e9a123c04d010509163268e3a84871ae47fb424184823dc47a1825b1c11090643b8dd304d23c7a11ed38d25520e94090930706bd08ee313933305fe4442117c6bd1535087e38a868a843b107c875420da86a0df2103c035004605020f0cba9097e2e420ecd0ef1515072604b84a725b9017602e8e5f1c920a2472b41af8df61c0c1f0419d8e360e3c93c418d8d9a1c64a00907127fa0d641f0819d17a50576328937882b30a448c6832482ab191ca4d41538f7a46120a7c38b243904ae37a86b716c5049632b8bc681ab1abc3538356818f238460740bd892a070c3f0407d85d24b8203bc48728d501ce1c783e480bb01747bc828d1e650176147828b1e4d005e37e8c58802703ec907400f80aa307a006c103053a4b6a003c00d0656004c70980171c16001c02e80bd211238441179272801b0d1c006805d0216004c7098007002e382c02e80731c36003c70a822f1c22084c03e400f80e6386c0098e13001e005c70583471a920174074821b06f238348ca803b0082384414d823480e701740098e13001e005c70583471a92001c06380c301d20b543ad8e2700e61ce445094268027386402e8007058a385c1688e1b078a2bec00b8e0b068e352402e80e90026384489687390eca001c0618e8e8027001c1688e1b058a385c1e282cb03923852007c007068e35240078e13058a0b44165825b1c2e386c70a8e111c320f140e4400f800e031c1a38d490026386c1638e1704ae003a009c007018e01da006c00700ba042470b82c71c360b0c70a82c91c4e0b1470980c7068e35240068fdf0e71003602e81091c2e06bc70e8007058e386c1628e131cee419a003c01700ba03a41a38d49000e0354006814f092a125c0098e231c4e384c0958e1922d2386a006c1251c2e0d1c6a4825f001a384a0a7c347024a042c02e400d824a385c00383471a9200346ab412581aa001c2498e1d018a005c705805d01d2034c06880cb068e352424b8e27092a004c7118e131c32430c70d942b183238942fa8ff881ab001c2498e1d018a005c705805d01d2034c06880cb068e352419580131c26125c2488e271c3e0fec3cf8c190b31004e2498e1d068e352424a84971c46389c3048154801b084c02e80d11c060942003c0070026384c00680779b6e005c705805d01d203441a38d4904aa422c708826504d2385c71281090bfa383c6798e1c801b001c0068077017b385c02e86832456389a009c013000e005c705805d01d20d1c6a4805f1a7634f405e8e17029e0ecc06a87390e7e1d040a9878d0f6e383c18281b303c2193c3f0808b25310356009805d01d20d1c6a48073024a000c06a4153878e38620a7c0bd1c2e004c00380171c160d1c6a4800d01aa06e40e08e0d1c46049439c90b3029e38746cb8e271b220cac8478e36829f005c70581c11c46001c3448683029e054a092c05d002e382c0d98e0f0382388c07483471a9201ec6e384471ec6387206ac0bd1c2e005c705834717aa352205ec013000e003403bc0171c1601740848e0f036603a41a38d4900be35e2009c05d01a6034406583471a92306406a400d811a022c6d24007802e382c02e80e9068e352470d81bf000e384c19880bc800f003470b80071c36003e1a38d4921123844020805d002e382c0df80e900be43dc78c821d1c2a3cbc39e87e6801b001c1a38d49001a099412f81251c22084c709400d80ba03a41a38d4900be005c7058e1b037e0034869879b218e003c709833102b2004c9cb400f800e0d1c6a4800f00823844109805d01a2093a007c0171c16386c0df83471a92017c02e80e9217600360038e1b002e382c02e80d1011a000c0078e15001a384410a812500ee1ce485981591a9a384a0acc3310485049602e80d1068e352412f824f1c2501de02e80e9068e01cc6a4400d800e005c7058e1b068e3524132800d1c260cc4483400da572001e70d81251c260574003808d1c2a086c0478e1f00ba03346d08e11001a000c19580171c160d1c0ac8e17021601dc39c8765272d01de1a38d4904ca017407480d300ee39dc0c6415d802e382c0df83471a92017c02e80e90fc21ce406980cd0196001c0ac8e170216386419e834902ba384402082651cee362c0c6ce1d08920dba0aec2131e4105661a382571a91049619580171c16386c0df805d01d20d1c6a480bda8563b6413180bc80e314dc1b64017824a384c0ae914f02b2017400b81091c1e03a41a38d4900be38641a18e1b036a0b443f0808d1c2a01c41d9818c80e3049470983471a9201c412d8e11002e072614d830c80e30494709815d06560564859805d002e042470780e9068e352402f8071115a1cf43028e1b036a091c3a885d92306389a0c6c1251c26057419581590f9a017400b81091c1e0e9470d81b51a35057600b83471a92063470983330d9e05720c6c05d002e0424707818d1c3a143c71181b7092a140c710859d068e3524223885902b203a402f81c9040e10bc5918c1d13060762103cb471886237c0ecc23b0fc1072602e80170212383c0c68e1d0a0638842ce850f10b2388c0ac80e9068e352402f85d911a6387c05f823d04822c520c6c1590fc6017400b81091c1e03a41a38d49000e10f42498dab1a8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9400c48dd9d2a35b412d8e8a8bcf14cc47392cb11da15d48d785e711b900664a78019118250141b6494f918234f44a7495b87163cf24aac4930841246e30d891a92a319547b5475b8b0e4df22f3c06d00d24b2c2f385750eb5253e1b6801892371afc323865b0e5d24261c880ad0cae0afa36dc3910caa2e9205cc0b900e901c68f0889c803300644648411118100664608437003201c448d88e111ae239c08b894f0aea1b6c35e88ec8db71b6c4338fd7121223b24a7c06d00d2241428e88b909aa25fc467491b8a66246a498c1b703c52426035806912aa364c1c98908923701b4035806911ce4b2c2f3857511da1d6c46e861b28660e4c1ca890986aa22e2482c06d00d601a435492868ddf13bc5d5401980d601a400c86a91a2650ea00cc90501ba036c1d886ef00e2037c0668b97062619dc925839500322422482d3490ddf0374066831300e2036c03580690762246c377863101ba037c33b80cd062624c44ad89050cc24fcc7c8493180e21bbc31880dd01b60ec406f8677019a0c4c21b83951211246e4b1891b05fe3b2a484c06d00d6019c7c28fa71f4637947a982ff05ea0c0c6c046ef8dde037406d83b100e20064036806b12a2262c1ca8b971a3240744c2407192ce01c44848c8912f124266a4897300e20374066806b00d2019c4848313178e2ebc4348867044e1eec7eb8931129e0d541c98f9312f524c69dc89309a9318bc03880dd019a01ac0338909062622ca69dc06b00ce2eba68cc06b00d243a2038c97b1a92346403889669a3301b403492cb0bce15d49f58d3b1a3135264b385331a9135361328dce9a93259c03680692596179c2ba8d3b12f234f63198cea9a771d6c8d789728eb701b403591d1237e18643ad41f183e22e2a65ac05919691f061bd86b2830f1abc35586b10c26061c49d43278f820c9c34e86a322bd265e22b89970d1534e669290869a632e8c27587cc9a5b171c10985d692c311fc4364945928a2582694c67f0d123e7a693c63b1f11348e0498f80928b25140bf81791c5516c638d85b09a43026c0034d1d851239121b8c371048d346e044808f1c6530562a984a7182933e667c90e0817f166c05f47118cba1c42685c38906f933de36985190bce1ac464d4ce78cba339a67ac49108fe131c88280a0993731ac64d4bd982ee36725e5c6b30f23137426d803886e311741b8460195fa0bec58e437186e20134065900a86e30dc41738d4d0426019c9b58bd90c022f121b8c21300ce0dc43c8825101ae173c5e54371964a11442e7837099e70fd420784728f2311443c849238ac21c5c4914cb98b6e072c2d64cb78e2e4f4a15dc5bb0cb60aea649c4891da910ce35f8432991f1ae409a93ae991318cc3774385841e111471d420d841a0e12643c4a908e5240e04a890298e3022c8cb40bf892203ec05f91ac98db0e1c1be4b5396a6405262cc4d50a2d17de04682c321a517962fb85e49887119c8b28d46983343c4137489391263e4a607c64d10f12fee992932a97cf0fcc5f64bd5898228ea5e9c6b51a612f461f98c06978f1afc31186d89753077c9fd4b958c5e37423cbc0f10f2d2e462dd862096fb191c7b64b6b806a008c0a44b638d5e414a5a9cc070bcd2c8e323902295f731fc9b54a3d81ae2f7c36990b5179928e65438135147127ae0fc85b68f2f11fc248879693bf2a3c5008135148127467438d6704d63a024e6c6b70d722c0a4e2c6471989269682c8a5a9307191c575494d889e175a492c647147d248e2c385ac859b0b441668f4492331e7454f4915a04a3f0a489c4bb19951ede0d887b6921f193c3ca423d863e08f2486c1b11911004607d8010920f191c4a648f9811a424a2c4c5610b1120b6019882c91a70e3c65b48a38376323a450c25f25dd119e24c84668f3f11243cf47158e361c521a9c09706a522760758f94913700f47e048218062208244bc56324cd09ee0cc827a8523062414848898de24be2443c6f12885221619094908d4b1adc352487d871631b243bc6b916f921661fd90a88f831adc3e0421b843633da416c01f17290bf61c68cb880c7018c17e4821803a324a3f5c56b1389084610882b28fcf040476a47cf8d6a1ae45fe42038202080a3e6c05720d91ede07691f28f570b6496f47a185163faa3cfc04104d201e21e1c3c3079a1c1a171c2e324a11aa6354890c85cb0b9412a479da4b2298a3cdc02b0cae3fd23c9c2512606171c2eb476b8d92459c9e08dd105ce35323b4c7b105311d7634183be8eb719645b5460d8b864f048a9860c8eab093411247418e3615b42db472fa59e1b62395c56d20c11526265932b0a9204b443e47258e5e4cca38fcc71057d1c562b691248d031b2431686e8876f19f41db46718cae498231cc64f10c1181e0b08c668527193c14946058c8e2732301c13509cd17de32e86611a451796693865b1a5116660db81b5110d05ae2c8816a8b0b042410044b18a3204645a2445f8cc23e4c72085ea88af187c31c443f80b213bc827814688030d641ad82e509410f8623288210c790e8635b926c86e741ec5ec436f8d820d9e35a90f486bb1bc44d243498cba4dea1a3c49319e50d0e0d981e2868317dc759433393d64dcc0ad92d4866302641458c56860b00cc01b91d717b50b864fe8a8b026a28f2169c10101690b2e38d9388858b34b48718278856b) (ReplayFast.packedGroup 6 0x2c0a2d1ca3f0c4e35246278afe849f093c207820e849f2ae4313820f1a92009430c87f314120c64601842f13a61e24209818705ce093c01985a309aa2ca45998ab7177e14e2594c523097e2ca2601cc030775314652785231495313e360919c98071bc437989d92902347a5eec42f18fe170c627878892bb39cc716895d1dbd2e0e265932c96f71bcc4ec85231a3d2d9e26b8b448b1707bc2c5405780ae00e246bc38711ad2d6637886f318a11e26367935c841f083c3c440a7872205b443e81ab2076069c05385ab079e4eac4554b01826a4c9a107c619041e170c012841908162c02593cb2716f619245c14b278c96194464a4b218b861b3c266905f081628f2580cc030a8d1cae2968740841f170c10786191602189408b8dc1044e352435a862716222c9c7e293b8841f083c31286271641083e107872b0c4a323c6a481170d6a20dc3eb8a4716be295c17d89d514ed203e02a8c8489a72d9c26947bd828a001a395c20f0a4a323c30c8b59101e1ef458093290e551ef629281170d6a1ef2407cd49101d1cae6e886fb0a3e1cac0154b59841e352430c8b010a4a1ad45ac822717ba323e323864f17052f7608b8c8f0df24a445634b598a4a045c35a8dd10c8a1be443087c31016168476d420f9b46089c6a4862516b2369451f8bdd0c96083a6d2c2271a924aac4074da38c3237443228625022e134a5b3c69b09c12d665b392ab16b136860fa802a8c1f13a43074d9f881613ca6bed3071af9271632689c498d700e44a78c6a9b33186c6c04ab98c4e2ae26cbc4d9166936562b6871b20a936463c885589b1f0c6ca364d19a4424aec68c4d818c8e193466e4d498c4e35246c045898a6648842c484729a9300946a48413080a233c2e186d1004a18642178af5049a4f026a4c6251419328601b8ca0968f189c30d8d49168d360630d8a14994300d46504d7d84a20b6415b4ab98c362ae45a347898c4a1e226bcc4cd0816258a6bac40b0a8e0c746ba421d905e08726bbca8914d612e453c4d758b86106469d4d718c462aa26b6c5331091162e2c585b29acb2cd40a04ca1804a22d259ac6d319412c264fe81df15392ae65848ab926de2cd26adc8cf270d355e35781570bad35562e28b529aa7034c07181fe9a6334c44ad4d518ac21c1a6a4c523166905ae26a816a843b0c6c1d2802b043934f618d83a5043b4e3495491a3043934ee268896293570eb41d780e686af0e2415e435586aa0d5c28189aa9a7314945194c818d5a142c6404b97972e039a698d25727b1348e25782dd01cd2c360ad8b0c9a33161c9f24d13849a320267bc39304e2342a660c6f120fd32ee4678af49937135c2d14c7b86d23eca46bc8d7120930ee3dd944f21c9307e2ba85690a5a16b2600c56b0b6d2f7e0568573035101ce38d81f500e51d060fa8740979b468c1af4bcb87fa17e20fcc0d301c607e21ecc39107b12f1e8bc82b696470c6459145a18b4227ca5cbc1f70b6d006600c8d30920700644814b618032348a586c01919ed2bee00c8bca8f2300643c84af58032326a51ec0191a711f3600c87cc8f5700643d5498b803228f24c2c01915f5072600c81c8860b006418242b580320ad2274c01909d1168e00c85a286670064199400f8032003a4bfc0191e4125ee00c8da080fb006403e497980322f324b9c0192389259e00c91a892c70064600494f80324892487c019210d241600c949691e7006473148ed8032330243ec01910f9239e00c8c1e91c3006461d48d780322d82279c01909e5233e00c8bde91930064a4148c580325232460c01928f122e600c91d6916b00649b548ab80324afa452c01922c5217600c92de906700646d147db8032490a392c01924bd179e00c901881cf00640734039803200e2268c01909a1168609a8a328a5f045c76644d3a61e1a5ca2b447d8cae493a149c7b105250f6632b80ad05790f3609190968793148c76643c78d7e0d9a08bc6f30de232ea06fc6350bad03761c5928881b7173435940cd83be29ba063c2ff0e4901b63d487db121d01ae1408573015a0fdc00c838b10fa00e41bc8c7a80cf00646bb927505021e42014c1091df1006e1268af48033006c00c8719253e230200dc01b1155009e38d838f21a9006e46080290bce238400d88d7086e22d41b488e70a5e009c46488cf022e4d8c4528573118a23b48db847d041d009e297801b0bce009c2b380668053179c470801b0e0a1bf446b80190a5e22d446488e70a464d8c4528567119e1bd4265802907c60e4c03588b909a6217443385b90f8a3b449ea862f23a101ae06f80db0b262412014c8cf11ae037c06d897f1172164c014401b8822006a034d02b1a05019e46b93eb0a3e239c9c788c900ce4bd4479401b8bce006c063851f114a239c4648067a6c622d200dc01b03b6179c46b88e7119223b403385750aee363c46740678d7a20ca014c01900da01ac03489050da64a1c1e385a0804f01b403492ec8037179c46b8437004e006c014814711ce232445c811711da134c434881d00320e3c0d38161161a4f64467402980320e3c00d8027028e06b4470802900ce0a84954406780320e3c0d6806723f20e940394067803201ac034806707b20f341aa4067803201ac0348d3b07924f22014c01b11c20374066806d00d601a40338029061e08d42f0894f06be1ac422c8518929f)) (q (ReplayFast.packedGroup 6 0x39fa58ac2d3162a2f7461284c1182d2f7658a8b1f17ba32542608c5c992b13043238c9497bb1b0458a82d3233a335a58ac20f05a632e45ee8b149973193458f84bb18bb045c1dd4b1fa94a2c7a5eec64d097214ba58fc2d32931149e169820f165a045c58f864d0a4d1da63b487be962b12ec60e4b118d8241cc8c245279d9a0dbc58a852716211eae32a82be85a710442b489d50e360b4c1eac38d252d0b4e5ee851f0daa0da42b489d50e36083c1698ee72626455c2d685b7197207dc1ea87ab10ba23b445280850e0e0b046c285d11cca3cec44c88f118ba45ec7be4ee797ba275438d851f0ad20b4c36a8369195a083c7738e651e763e3c6f7828f04ca281277cce3b14353bde32a8e1297bb083c36a836917ba27542b48ee78ba20b2a772c6470c9a32542938cd69993191c5c4c64d1501167e2cf883696b71ad441b8c1b0de63392579c8090d6a20dc60d869b022e138425d8cc88c072e24326864f1582180c5ad44d395e6134a5c0c6cf121d134e2698b809a9f1a4c6a74ca389c22e2460d8ca29dbf148c5514bc7a60e092c5e34ed9979a4ed2768c64d19b53b2e36e8869101221142738e2d138a18fc3e58d009947332425d8ca291af2aa42198aac85070a0c46b4ec58c5e2122761c5330e8135c66b88aa893934c1c4e44d718d7e35c255bcab714ed2c9e593852517113aee38d8d509d6741ac1e2837c8b131c6c2c44e958c8e4dc26b8cd7106cd08460e082109d1f098c7a74b798c8e51da300cb790c010f1e1e38ecc9d0b253c57d43c7878e076273bd10908c139d604a80910196035c73a42d385a616da739c04f201a16da738ca9908ca2a0a731cabd1662026c57e4e5b953e2a7472d8a4e9cbf0f4c6e582591bb92de617f8b78862b014c18a495792ae0a625bcc2f916f1396e82d93f908ad27d625f89f495e7193c3268af290b716ec32d885a8e27193c3894e578c8e392632d8b2894fb032c04042b580720ad408c851692bb29f44ae4e47971e3b32278c04109e139161e38e3b155120c641888789c87306c9298e418d7e2aa2448c89118e538e60708285039d339e928837d0762073e1be81cf0705338e6738ce29c6f0d945324e259c4a28024f5ccb913d538d607292649c67135c77d4e2d9c5a19748664be986e22fa2717c023006e025c57d84749c5b3f4c6804e2b8de244a2714c64f1735389e8d382b6992f3f3464b4e259542077c53246ed8e2e1bb2066c0cd14ad2c265848a6096f71bc45bd442d81ce10b423043fd87fa1462711c50b06b538862c685ae8c7718ec9b24e15980e10d470a85169c3f0a340f041878862061a70ec7b51c370cd41204c4d83a214524a2c945282917be2f78c4c9c3331343094e17847e27f264dc687193600e26b4cd6904b235aa70ac0e321452cb626084bb165932be50c85271425325e64b84bf195d257653484bf14dd25164a2825b12b929f626084bb14f936fe6df8dc89c2715a481a45db8bb617742ef8fae8bb73d542ed8f5e9c2327cc25d89f49b7f10f47aa4d4d9a9a4fc46df825f1e6135367a78d4d1e3503b607690aa9a4f3c5c725828d1e8918ee693825f0c75349e7b98d271f212e0660d8b3a85370a6c5c04e0f81e6079a5f4cbe91c1d34a66948fcb0d063e72707cdef087a3eb2706cb3108ca2d0a705c62d26b5065e32b81969b5b3ebc7af85df1f6d369e6d88da71b59380e2998d189c03159c94b4d5b929e356a6fdd3f90db129462678a5107ea157a6fcc6bd148537de484936d024a085404a805b07ea21f26f4c64d185136de2c3922109aa36da6f2c2ff18dd376660b85271849374e04a8091264137364ec83669b8f1c743384dc5812a024415e4db98092372255cc62f157118862dd86690c4136de95d91e49b67271441b463b9bd237c431d8dd69b5703dc03a4d558c6a31fa602c6f3285d29462678c050b5127566aa8a511aaa083c3608a630db2219c4398fd70fbe2ab490889d50cfa38ea6aac20f1aaa191c6d14da58c8e38ea6d1ce3b14a9366671d8c369aab083c5a7c6f30c8e0dba51dca370a4628ea11bc4d10d622d3c140823723d6342a68dc6b5191f191c6544c858b86151a014c90900520f62627c71d12a130ee36086d7187621a2601c82d064705c41914bdd8a5a3eca5dfc6f306dd2d9e4738124969f134414093b68b1715842c54b478b863552033d34d00cd07c61c681f0924714d449147a181d61e82182c02f060910ce3238432962f03ec58b41e581f607921a3c0f3068d188e32386229173102445c49d38c5e274a3c4c62f0f11006e2e5801a81bb159c06e482d806a20b2599c08b1a352ca6379931a831b0d840c648f3995623ca4b9c09112e52c6e0de8e46910b00bc442476b8c5a1daa1f0c64907c11e4e16c879286630bac19840f981f23d1a009c1b700252c5e2498ec483cb06dc0f246238c4638ea4b3d1ed12cd2416a458904960f296c2928a569607194c2eb4ab78a4a2a42504c6f31559093e01a843116cd083e504861b0c4e2adc6a48b17049e083c6a4861916052ade1078ab70c3228246a4824f16072f740154ab98f122ec44e94ab7841e186c3138a09169e1bcc2088ab69413189c30d820f0c32282450a4ab78d82083c55b840f1b312ade5a39456941314cc4e9842f24562c6a18ac2a90629168e1408224849f083c208824f0b46093c3138b070a46) (q (ReplayFast.packedGroup 6 0x75c1a288db24fa1064205813d1ab50eee29381d70daa16cc32a838d056e0eec04a85c31ae916ce29381d7040f1b4c18d83870b6632141034527804e083c36a852707ee19541c682bf004e083c36a8d3716922adc38d86470fce30aa36bc71b0caa0e3415f83a50b3f1f9c1f245279a6e147c0398715072615d4a198ab687ef009c593820f1c762ada013c02707ee08dc013802b004e07d438d83f70ae24cd21fbc3f7004e037c4ae41af938a167c49240df8caa3652013c02703ae06bc06f83091daa149c34fc655071a0af404a85c30832102c34f452781be1954107895d071a3aec56c8ecd138a249440f8e1081bf075c06f81af804e075c36a81af0a4e19541c683090c6a3b5420c8dc1057a1a9c04a823d129d149e0d781d70a4e16ce18d8387074a24d435393868a4f06bc01381d707a21b4c10341af804e075c10786d507ee19541c68309035e18d404282bd130e370435786a7074a4e341af893f1db245840e68ebb114a163c19a853f1e262f8c6348b4c87ef009c0eb92a917b641aa013c1d7004e16cc1c785270caa0afc055823707ed149e29385b383ae009c2e185b30caa0e3415f933d00aa35e41fb469f850234ea1fbc41b07ee4ad22d9c1d7004e037e2e180de89eb16cc27a85b6863b0c743aa451d993600e435884310a39037e18d882f1a79009e01380df046e037c293c1d7068a00aa06fc1d70daa037c1ddc655071a0afc1dd86a70c6a370206fc6d503ae037c0eb80270da60e1c103c31b074a32fc954938d13922f340b98563063651443698207129e0d7c6c184ff112d081e266927d1e3a081a279d0e520be13342968207840e3592013c02712b906be31a80551919037e1c383a5126a06bc35380de87774aa41408655047a0e1c65f83a5063635f476c80551d090d161d280728677056c2b0875a804f075c82783bb004e01cc19d83451756203c90c43bb8e36075c2938655071a13cc75d831b070e27241dd460587ee2f9a293c20f0a4d180e18d882e89e70e3415f87e707d10eee18d83a5271a468c85e42378caa0e3c2b8823683af075c1078acd1b450b4e2098259880a21f211bcf6b0e9a102c20c80a705020adc1e1890483af08dc0eb86c1041e1ad436c825910d1029e464857109e6029c01c42598fe620dc37a86f31681075e1dd82d313aa096432a856711a60e440b881d7196a294420d83f711e50eee169802b04b30b4c12c851f0e82275213bc4191b3d0966169856d0e6608dc16989d5071e07d412c8277041e30ea13bc71b171e083c51f8c2b161d09665c7820f0d821b5c43586b504b22b64430425985a609dc4ea423784b20eec302823708223b943608ad91cfd08de1dd82d304b2180c18c86c1041e1b5436b88670f8a00ac4a8874d0822102c20c88c9046e1a7c2e68ef28d3f1d3446485711b8231fc4a784f3014f04f4053460584b20b4c232c57102e229421ddc2d313aa1cac12cc7910d82181412c85230a4a1e4416989d50776195436093331b2a21a4422881d0fee05dc10786d50d3e2e5464f8bc11dca329464884650cba1f2c63784811812228c93d469f85a627541dd86551b2a09642918e5a8c0b27141de8e7e84b31e4416989d50776195410786c11b2a2b643028dd118fe0cd4129869f138a38b43978f4304b23dc234fc6c10dae21bc41f88691012432434f8ccd08ae333a34fc6c116e91816107865505a6275446990010c0a271434f8b951aed1a7e36a8635066a38b422c872f1c0e09947a04605841e1b5c434884510121954169839109c2432434f8ab1199e334c30290d9120d2ac656c8b748f230eec1698ab113aa159c32a88d3072238043a6817103ae2f6c65a879111e52ac616985670e67195481a89d487770b4c01589d50776147c3a043bb85a6275413b8b8f0c06083c5888733077509de01581f50ada0e3c60141d78ace20b413b81710826101445a806712ce232414081d7074e12d240fc1350b3f4e0477186d687931a6c76642d385a6083c55983c90b3e2d6456689d5041e2ac455f8aff176e28fc1078abf103e2d5c6878bc2903f0e3432a8ebb17721194562881f17792b1632a8b9509762ed255fc13517a52ac65ac8acd041e1ad45688ac515922ac45638abf10c20d9c1169412958f27541c686551d762b2c2328ac7103e2b3a563c655172a12ec56343c995662b3416983c9186212fc6104acd8c8e37a21e4cacd1566083c56b8bbb1d820f2256bc13526de2f4c3798c44959b2acc56484bf15992ace169820f0d6a1b0436c886b156627144ec88609567083c36086d910d21eec3018d151582180c10786c10db221a43dd8d1510d61ad4559945b15752ace301820f0d821b6443487bb1a2a2754559871b10d60c6435a922f15ae2b0c1c686551aa239345704ad7841e2efa559c20f0d820b4c55989c51b992ace10786c10db221a43dd86031a2a2acc560c6470c9a2b7a559c603041e1b0436c88690f763454437883f06322bcc5598adb15be48bc22b8ac115ba19545ca84c115ad2bce301820f0d821b6443487bb1a2a21ac35a945b097e2b92301ca3f0c8e083c3608ec106cd167e610864d1b31149e36e88691012180c57942d388220b4c1078b150a4e376425f864d1c763122293cb150a3e2c7c16985271dca083c36086d910d21eec35a933b025a4a342cf45278a4e193436084bb022e) (ReplayFast.packedGroup 6 0x2b1e37888af1a812b16470815e95872b0c5628dff04c2372a562c26b04be3da2561cf9b1bba098c7a641278d660864093897a957f03cc03d4ab380ca023c24c90d287f304641fc87cc95631bec7914a51835a06a408d8f029477146428a84d52071282e37f86fb061a447c45282bc940b18b46e0498b8a0e17e2279c20f09e5261e266840b083228f24a8c71b11ad17a635c93ae8b63147c2d8895118a235242c590ed10ce3f5c437883f0da6135418d882f27c616e42f481d892a3147c2d88a3b12a2089c36093b90f8621cc4b9c20f0db12546a57893f881e009a47dca110a46284a2d8c5870ac216c224fc7650fc6127c47d81dc926b0be417f8a1e923f03948a349159c2e27ba487c2611bbd236e71c817528b1235e3298fe28ddb1b3437648d380be01946f348a38dfe1bf400b81ab038a3c0244bcf910d123eda441c6fd26151f2e6a487ca901f22bc33082e08fef281417d8a0a863b0a0418e475b882610143ad88b48e3f0e4438f47d9a60e30341be47c78d5a17141e9479198fe00e411988b887a71b4c46783d300711d6e0ad831f13160942268c41909a10c7e369831e88bf1b0c22f47098d9a1c2205aca2d150605144ef80b51a4228023a6c64f0c3e19843a647558c9e1d36988866c8e67175c02d8af48e4b1adc35c8bea8e2b102420b88ce8e131c5c48f46d791062a7a18fc31f1939063618d83a5070e0632354c6fb0e060fa234fc571196916ce3308e2a8a3b1b4c274824d0a39168e14090808b1b02b41c88573254e158c0d4458b9dbe2a422b1c11b17550dbe1b78c368a5f2b0c40f8b98875b14b42c383ac89c31ad43eb87d91a9e20da269c6f110c1132669c8a36890700d46cb431d8b960c721e4c71b0b1501ae04a806a875f040c4b943ad8ac6245494642078a4a207a0ebc38f2799009e0eb8027040e0eb41d78419081639d44678c84878f0e4470043af840e0eb432a8b9503ae1b44107831b07124f8c90c8055057e0bac26485b30dba21a440484e1138a276476643ad840e0eb42e1945103ad0eb610383ad0c5e009c36a820f061a0db479d8f8f0dae1b541b6862f0dba3ecc434845b101237bc13284d2875b009c1078b8f078e2e3c36e886910120f2465143458c9a2e4a199c8e71b21081e1998411075a075c4ee83450b1a147c013820707220ccc2978033105a0b4c1d786d302b61364241458d875a0d141c880270daa075c4ee831b0666083c297803302da0b4c81d839304e2168c6e085b91d9604b45b143d382b61002199c207068a009c36a871d066625441d6c345040e00aa199c6d5040e009c10783450e3a00ac1c88e01075a1b74434880906650eb636a8bc11dca38ea199cad91d9a360435f89c5219246743268cce840f075c1a28207004e439482f840b027a20846ad4207868a0eb4103851f07a6009c0eb856d07224d1432a856d24c20e44209852f006605b426c8bc5194e0b4c199842b1356169c5c543ad87a6104c013834510420e2c0eb831b0da60eb4356894f02da1f1a1d6c345071615b40eb8bc5175633641e9840508261b4c0138821121e380c56c831b171e081c28f86d506da24d41c983ad06f251f41a8869f0df616dc2d6858d0e491a7e28f820f0bae113c28a8575286635c450d45a38caa0a1c21b845908ba0db479c8deb0be23d642cfcbc71af914be32a831b082622d44a78bc70b45081e01383451042075c1e9820f0daa380c29782068a6703c467a452f8a660e2c21b8405082614bc0f98655050e1b4c1b6900b1f663ce46f585cd0be2243c5e38f588a5f0e2c20984050caa14cc369831b06da3ecc2e6890f0d6616bc5e385090d5113ce35e836687a70f4c0eb86d3004e19541a2856d0716075c18d83f92432331c05582bd057e06b413f910687a70d144e08027041e2e3c10383c796922c1c55b8c1116bd0d161e983c7068a075c208851f11b6149a1e3c34508220f4c10783c70dba21a45ad86470e12335a1e3c3d3041e193429784f3078e390a279c6f11c850f4e1a28411068a13cc0eb43c78de612e468f434583ae083c6648345078e1a4c34e86f3147e43ec8604345868a147c68c8ad906ce1af435f8ae918162afc67e434598363b3434e86f31d8227645808aea83f307e471041af87a6397c6de402783ae0e941a281af071e009c0eb8cbf25520a041694345835e009c761802a846f1b648768e40835f009c2088027035e147c1a28237035e2dec107859e835f08dc107869f138a24940d7936313ea3d9216bc66115d508de0eb83a505ae08dc01386d78a3e0d1216bc20f05ae19541c68ebb15b2167e6648e4485af075c11b851f05ae1c6c36b8655071a167c15f46d783ae2e3c10792a904e238ec46b423783ae0e940eb8027046e0e3432a8ebb172a0c6c95493070da63b6211bc0270a6608dc0eb82d7870e32fc954938d20d60b5c019871b22ae44dc83a8b96846f075c36b82368d3f3b3460d8a08846f009c0eb820f046d0d164e98ec5082648ac80542379c06081e56c8e46804f009c28f86d5040e1d041a282371a6d0d16013851f040e0c263a0802a840f0d14013851f03ae1b541038655071a0c2476a82bd012a1c5469b869f0a4d1c5610386551c26009c1a282eb041e16ce5a48ab707ef191c25e420783ae081c1fb4527899a102c59a83bb8832102c6ad43458a4e0eec2b880270a3e)))) (q (q (ReplayFast.packedGroup 6 0x12fc06780d101a6166c77e87db1c9604247a582ab050e0a3c1458f171e8a0b8c59a42ab819e0344069859b1dfa1f6c72581051b9204247a585ef10da1d2439e88a10ba613c20cdc287051e0a2c78b92511e89015e7ad84950bde015c7aa819b1c96115477e8105021237247a5803d017e3d5c23f88d50a660bb475e40bf820a372401e81091e9602fc24a85ef01d20aac2638ebd0ffe2ebc3a3886d050e0a2c43d44558112019424a85ef01d2034c22a80130ffa131c23d847f1b0a3d5a22ac0bf092a17bc2598dc9020e3d2c16382c31ea63d1422a88010ffe43443a385f31a8e3d5a2f9c0e901a2160c1e08f1724a20a1c1bc88350145160e23d83f5190d11562f780e901a6131c344847b08fe3d7422a8f56896706dc24a85ef01d2034c15288011056131c23d847f1eae12cc23a42a58bde1cf444e40bf80ca12542f780e91ebe1a0c7a581091dfa0a947ab83ed08fe131c05f88010ffe17cc3f78b0e854b3d7c3418f4b020e042403282a50d063d2c0848efd036e12542f780e901a6198c33385f3100220ac263858308f6150423a45f38bde43446dd42a59b923bf404485ef00261ce444e419b80ae3d547ad82a51eb63d5c1f681011dfa06dc0818f4b00ca12542f780e90be63d140cd85f68be73d5c08180ff01a217cc27882a124a113c66e48baf09e23c5a2f9c3ed092a17bca014473990e3d7a152c4950bde03a415284c7055711ec1554455a722321c44f85f31c5d0aae0698d84854b040477e8065092a17bc40087fd21a20a944e78012854b040c7a580ff1b92034c16482c31ebe3d1424384731ac20fac15288750bb20aaa02bcb6300ae1d2439e84551e96041c3cf8dc880af3d6c5b387911eae0fec06585fb1b92041c0828f4b1dfa0b241618f5f1e8a321c23d904107820ab42b28f171d2e409410a80568bf71e447ab80c3092a17bc074879f0e721d0c41388050bf520d60bd8eea8f3f17bc44e4791892a17bc53588010ffe1cf43a387911e96040c08388351c951e462f782c705920b0c7a98f5f1e8a1e7c725847f07823c5c10a80c100b622846e4810513021e4477e498181a6032c1f98451007210d481885ff17452286450889a8f3f3d1407f8dc913023d743cf8f1705424122535c5ef01d2131c23f8e4b02063d2c1648a6a96cf03245b1ce4b020611547a54b5f8a063d62484c05f10021ff439e8013000601d222ac6830d123d7c4848f5c81933d6c24a85ef01d2022422a8ec700c20704064445581a6034406584551dfa49047a5868314d71a247af80c11eb926060608f5e91ab372401e805f1e96022424a85ef01d211fc29984c705161ff47a28c71017a3bac1bc8f5288ab3d6c0db8089092a17bc074845501931f8406487fd0a82131c23d847f14d511560ed85ef00be37244c084550b5e23524c0c9810a0616ba2f7c5ef1eb2111c21c84451b923d547ae810701822d6e59a8f4a96af3a5c158c2b11ead17be2f78f5d089237245a6c10716931a247a54a6b8a363d5a2f7c9f7018227dc07480d314d63d6c90983f30bde140c76381c1166a3d2c08181091c963bf42cd8b4d1d2e01645a44b4d82fe42b41974b498196232259ac6831ebd2bfe3418f4a94d713ec4fbc437195a36fa484c0d301a2474a225c44b08823d740608f54856305dc0bd8eeb02360ac244bc9db07820a1c1458f1710f70b8c7a24835913a3722407c3791e891ed645085d3175d1e461568e968be334b45d845a19512077c4fb40f58f0e03d42ce82ff03cd163636685c30e2a358a2c2c5c3105d13f62d08a6a82df19546568c7f0052374420a816f05c243f437983890e0e35f424482bd04e20cd4407864702aa090442189cd10c511e61208ec90bc105be0148415028a37042dc86551ba232b463f816f071a1c1c6be8489057a09c423c89cd142e43141ec44799c3a18a47498d7b04b63a720b7c029082a05146e086af0caa37446568c7f050e0e243ec88d702de21ec27e891f08f23fe433c89190cb6090227ec14503fa0b8458484799cf639f46b38e87089217c21ecc647165107ce2dd8e5683db277c170843321f905be3838489057d01ae4679084805300a4953839117be046c57f841700524a9c1c88bdf02360f641188b66805300a401b803500462d9a014c0ad0caa4d040b784170ae652b423c84a50952039420781f3010207b41c883cf0052174c2e7891f26da37dc08a86db076201ac2d5836d12c613f43da889680530f3c01444798722195475f93cd0b4e019a0b7c3cf297a04942048573106a16141e793ab02de11e22c2c3cf159200a20b7c3cf015a15cc1c8816f09ba2e140d581cb023a1b2c2c286b30b9e24221e7c3cf0ba615cc48484150b1a19541ee43cf966a15cc1c8865518fe10243c8801f082a1c1c43e83cf0b192cd604b8124864f1adc19347698c9e0be48c2822d0ed12c9e3789440963f03cc8e34b1b8aae11c258ac02124192c4604691fc961f19ac2344b078222150c58d41878812009a018c031030e326a581c6c9273519b6327866c95ff0a0420b8b6695e71be4a08836695d70c5c6854ae98d92442a446c1fd1d05217e3628337111a217a56fc4cd0a621b2c4b78add88163854258426d8c3e0be411f826d23092b6e1b292b11fd12b5e1078e3a959f0bfc8ef4a7d9606009a25ec647041e12f200ec01d14f92b2611982310071) (ReplayFast.packedGroup 6 0x3bac7a9808b076a3efa000c0031eb6028477e859b092a17bc0748089017e131c3ff87fd10061d1c3c6804b03ca027c0008045007a004c78b8dc922ee3d2c17780a28097030c74b80a11dfa012c067817702f60a7a061c0031eb6028477e859b092a17bc074804302fe02fc49e809e817f012c069847b08fe11d47ab40a180063d6c06980cf01a21f6c0848e4b1e9602fc74b80c30eea02840628eeb037a05f408881628143030c3a480cf01a2034c3ed8e4b020a372401e804b01d225840508f5708f611d2061c0cf01a2034c3ed8e4b020a0a946e440bf820a042402580031eb60a4477581bd017e030c064c5d31165030e02080cf01a2034c3ed8e4b011204146e4803d02123d2c0018f5b092a17bc89182c705863d4c1ba8f44817f033c06880d30fb6392c04481051b9200f40848f4b00063d6c24a85ef01d22ebc78b889b22460a3c39d82c90e8e3d7c4b080a10b063d5a025c541017e012c77580c31c9605f474b80590082150405f804b1dd6030c725817d1d2e047400185a92385030e00180410a82012c2d48eeb017e05dc0808efd02f23a5c08e89c68097000c7ad849500820ddc7a9837b03863d140258e4b01fe040c0808dc91e963bf447c859b076a1e34707404b80820ddc7a9837b1e8a000c7ad81c3092a03a40258f4b020e372402f82a51e5d012e02080bf02ee0dec7a2808d06ee3d4c16680031eb6070c175828b018637240828efd02fe3a5c02590428187000c7ad849500821abc35586b10bde01bc02f803d22461e5c5d781271ead02fe0018f5b092a17bc07480ed1c96066c77e8105021237247a580bf0b2e0aac7ac8f550186140c76382b11fba032477542b1807a017c04487750eee1cf43a5917111360bb404e40c982123d2c0828dc90bde031444040c380060aac7aa8f5b0b2e3d640e085031d8d02fe0cd8efd021204140768e4b00063d6c15880c3019223547aa80bf1ead0ac607485ef00063d6c24a80ed1c96066c77e81051b9204247a58581007a20ac414873d0e8e226c17c809c8337000c7ad849501d2166c0db85810fa61e3c0f140ed80063d6c24a8041019e040c0808f4b1dfa166c0db80ed03363d4c1da81e50f0e209c2c0419b82460d340af40ed80063d6c0808efd0b36040c7a580ff0bde03a40698ec706861e2c3c3873d093e03b47aa8683242617d47af415188b64e0a07cc90d1dd5031602086af0d561ac414581508007000c0628497092612447af8f551eae030427d850f1eba3d647638b4d1eba034c06880cb01f23bf442e8b4882a31f047a240f99b92167407687390e7e1d943c68151236238c40868bd91dd503b66e485ef113a2afc72581031165000e020800301da3d6427d84ff1eaa3b1c8488dc91a0640ac0cd40ed800603b428f80410d561ac4065804f01f214641f988c881f3010435586b1069a048c2878b4481db000c0208dc901f203b476340f981f23bf42ce83930bde03a46a18d4503660ac43b790c7205620143c5873f098e079c7688abe8563066c02040f9808217bc06980cf01a21f6c725889d0e721d9407c8ec7033746c41bb8eea81f30104076c34d0246481a001c0410d5e1aac35885ef01a603440658f530006392c0768efd020a21746e48f4b058e03e40dd81bf1dd63b1c2878f55113a1ce43f189551a8e0fac7ab8b1b024e11ec1e040f99b9200f47a580890bde03a43da8d8a81db3d4c0ed80f91b92041c1ef80ed21223d62076c0f91b92041c7a583b5058e06d40018e4b0b3a022445d80ec81f306d40018e4b011201042f780e900be00f407c8f590b3a09e439c873f0fc21e3416687b706f63baa001c5ef01d203fc08181011b923d2c77e83b5036a03e47ac8e6b00ae000c07a40f989f611547aa40578b3a2502020c5ef01d2015c2298f59096637240cd8e4b020604047a58efd0b3a0ac402080f904f23d4c39f83b5036a3eaa158c497092612447af8f551eae141c2868487272503e60cd8e4b00aa114c7ac84b31b92040477e859d02063d2c02b85ef01d2010413c87430d061a244028f5f1eba131c8f4847b25f617b2020c19b1c96040477e84b31b92015c0658005007e010474b8f1701f23d7c1588f55068e3b1c288850907f10ac60cd8e4b02023bf408184b31b92015c2f780e90a1e030476388b3036646ea07cc19b1c96040c57f40f580be06d407c80f4833717cc06580d300ae03441588efd10ba3d2c2598dc90bde066c4ed45fb89223d5a2f9c47b0f3e015a158c4b31b9200f42298f5900ae17bc2ce82790e761cfc3a187470f1a20143db8eeb056211ec23f85fa856317bc07480cf055a027c2638e9709220ac2278c50f1d8d12ce2598f55020e3d2c02b80d307e611444c582e2896703fc7258057096611ec3cf44b38926041477e84531eb2015c2f78b1710021ffc86887ef0e8e472407f8e4b020a3bf41568e9701d2033c04f85f302ee05ec2a0829f853e3baa229d0910966392c2298f5500ae034c06880cb0f223bf442e8f4b10da0b8c2e983c19e963c5c2789113078121b623d80570966392c3cfc47f0c3a3d5a3c8c4551b91199e77585fb9fb23d5a2f9c0e9019e0ab404f846716ad12ce02b84531eaa03fc6e481011dfa115627f83471d8d114e27d805781a63d6c02b859b0b2e3bf47ac81091e960aac7aa82e308a6140427b8bca85c71a247ae42ab9eb6)) (q (ReplayFast.packedGroup 6 0x16dc9bf84fb1b7d00f60098dc9007a01640bb800503123bac0358ec718ce030c051801108f611fc23b8f56814737242238b5f1b7d01ae08981b92262372401e80eb0e8a1ce4964809f113a3d5c23d844707ea4ab47ac401383ca0014078800102a23d640bb859500263d5421c849300af012c4278ec6809706cc1a180bf0f0d004e02c8af8802322740759208800b01ac02c814d1d8e012c7ac80110b3a3bf40028f5b014610dc0098f5500ae11746e482eb1a06150481591b11dd6155c7ab8c43049211ec13d40579d8e012c7ac8013014600442ce8e771df9004e008804b1eb2167477e84b701e90046051806b0022004c7638057092612447aa8f57089e025c7ae80411691053608c814680af004402c806b01ea3d5402b81b91dd6062477640f5800a3d6c0e58059014600041f9844f08a212ac7ae8dc9004a03dc07382c119e23bac08d81891dd20a0c01c405780963d640518437205e02fc39c80571b56372202bd1090023012c7ac80a3086e000477e80fb00ae114422e884f1eaa3d747638493002206cc16080bf0f0e475434483b30ec23d2a05fc7e30eca108400a90e080af3bf40028f5b00b2012c7ac80a3086e372405f80f500ae392a07ac0fb00020244a34825d08f6121c7ab808f0922131c40087ff0e7a1fbc13c807b1fde002478b8469219e0a849b28f4b0bce03d47a940bf9b923bf40028f5b00963d64051843702ee050c72581911dd606c4792878b218e02fc158414381f600f444e873b0e7e1d1c3c6809f25921edc23d8666817f05dc6e480051eb6012c7ac81911dd606c4792878d0a1e340c7aa400580d60014763801382322eaa002c01302ee12540258f590b2e028c21b81c1017e37240a187650586438477e8005058902fe025814d0aea02fc0514013892a012c7ac85970aea0164051806b00263bf48038ec70586050c05f8dc8828710dc0a181671eaa0bb62278f5c858707043b288272362160477585410521059e07b85970e72204c03d86270a55050e07b81c1205e127c4854013892a012c7ac85970aea0164051843700d603ec0db80131d8e018446c8eed0a2a3bac2278451028646c205fc4510a29015e0358eed106a27ea009c1b701f612540258f590b2e028c21b8001109e372402f8167098e11ec76a8e4b011200f444e80570e720ecc05f801282cf06dc07d88011006242439e878d113a01ec7f78e0f1c960bc478b90cf1e95058e91c91b080d33d7420e8dc921a21cf444e807500f6392c00488b311e221d42ed82dd21f1012e0348efd02c6012c7634163814611347aa845b068e37220a1cdc9218e40ac869873f0582227403d8e4b1166047687c88f080d3028c21b806b0002016422d844d1b923d5408e917f0286401c7ad810d1d8e01a40ee411d9b9203dc7aa8177033206247258eeb007a227439c873b0ee21d1c04f92c908f63d5c377804b021a3b1c0dc849f02ca3f247ad40cd819a27ca05fc2c105ea0c4c7a540a3817e028c7aa806b0232046c8278ec71dd611ec8d8876f2056201408e8f591a06372486d8b171df9047603580a31eaa14fc00086cb19d22e8c6e485cd0b9e3d7447884431419028e03580a31dd6058c4cc810d023a046476381670b861a1a0b3c1b907e64a6c6038f571eb646c42a187670ee6059a08fc1191d8e06e408f811d07e617342fc90051746123c2558f571eb614042a191b11eb21dbc2cb943e853f4d94539416380d601641f9841b005200aa05fc06b175502ee39f80f300be022c0008f17060a02ec0608f4b1ebe0c3c24b82c122e1028e2b1806b89de3d6420880bf14de01ac7aa83f309d6058c6e484ef1eb210440518ec7017e00042ce85971dfa3d6c25581cb180e40c414f8eeb236240ac39f889d1c9606640fd429f80b2024c08d88c082c710440008ce8817f00042238ce91b91028e2778f590002028c22284471eba40046e440a389de3d64208806b1eaa143c050cf5b0b2e29ba035c41109de3d64000841d087213340358119058616742cb8efd1eb6436c0e58163232214446e48e4b118607ec01e829f02ee028c7ab80bf014101ae03584cd09de3d6421c841d08223b1c28a85190aea1b4c1758dc921b63bf42ce801117ae32c460e839b0632217a175cd03068e40ac77e91b105223baa035c4ef1eb210e4249841d08220004991806b1d8e14542c8858f01ce0b040088efd21b6372407b8bad19e206fc7758f5303120e9c774406b89de016499184111eb20004161859d0b2e3bf47ad90db0396058c8c8858f1c96080406180e7075601aa161c4ef1eb210e42088a6e856346c476342aba22a372213dc27b1c950a966788ec6853f1104124c3ed0932500c44e41e5a2123bf20cdc52d0289065e33781970e5905ee7aa8d47084a3d5c12485da82c7014488c412788fe3fea076c67f1ebd03a657c8dc8818b0b7425487568187372401e805907ea0fcc7ab8f551b7e45ac81f40bf80b2480c03540a387ea0fcc7ab91031ea9028604b8f550a261f341e0847b0c39012e08c86ee808b0a1c2994041892e12547af88ed1eb5000e80080018002392c07f8dc902063d2c0018f5b01423bf42f780e9008a01047a2404580be06dc2cd849511f217dc3c6873d03ce0bfc55f40418002392c07f8dc900be040c7a580031eb6028477e81b70b36125402086af0d561ac407487c106ea) (q (ReplayFast.packedGroup 6 0x3b1c0518880817f001474b8043017e3d6407483f50226046c6e48011113a220423d873b0ebe04ec26f811f00ee016c20d85d308c1047e0028e97008602fc7ac80e90226046c6e4801108f64aea08ec28b222e3d1203bc2870132000403b92db1a4d046e0008db5017e3d640748113000a3a5c021811b08f6047409d8763103218747ad85970a51047607483f5023611ec02784df083611747ae867f08e5046e7aa8493017e3d64074811301e2001474b80430002027c3a4874f21a220142638b170b2e3bf47ad84250392032422e8f5d0d12176c16e8f4a822710e405d8f5481d302fc7ac80051d2e010c0008f5708fe03a46e4909f000a3a5c0218f591eae11fc0748dc90002440c6da8f5481d3111c00840bf81e2001474b80432122372403e8f5708fe4b2400887491b7e431c27d80711eb502f604b80051d2e010c44e801108f6146c58d8541017e3baa038c0051d2e140c03840779b923c5c7a58baf1615003e24380772576003a03bc00100aa121c1fa8f59012e3b5405e8f5b0b2e125403b8f5b000a3a5c2a0816b170a08444a78ac51d8d02f6243861c801f121c02a83f5255a25747aa848700023b5498080051d2e10dc22d84591b923d7401f80f7092631fc03a800f0e7204343f180e902f63b1c27f8b8480fb025c0008089017a10dc226845b08b23d546e488d31eba03dc44e84930e721f8c2108425002a176c07484a91d8e13fc7ad80c31dfa01f43ab40bd800a3a5c05e80bb09f6140c7ad8ec703820acc815873f113a42446e440bd817a03246e440bd81e227dc7aa8493000a3a5c0218d0300ea1ddc39c873b0fc61d1c210801501d23b1c27f8f5b01863bf405e8eeb037a05f49d2809f0a8211eca3540c3800a3a5c0bf859b018502f67aa89f701e2001474b804300ea124c39c87e3084200540748ec7039a13fc7ad80650112025c00081130952039c03ec07d058202f47a941139eaa001474b804301e201d439c806501123d7c0898f5305aa02f2089d20315fd03a6681902b012e001474b8001068e43fc0ee8efd1ea63d6c0e485e705b62d6a064c001010902ee21b800101d2032405d40e9886e00047ad8113010a03a2089c3f5094a046c28d85410aa2001474b8001092a047476382110986166c25c81131dfa392c0c58ed4823b10dc0028503014649f4027841a823710dc252800108f6121c72580f1092a044c76380850145044e04480051d2e000408781c1214e0acc160876716c21d1c1568efc81d337240648437000a3a5c01f8eeb01d211ec24380a31c9603c4763817d02c6027a074d29b07ea146c63385a924c6106c380805b1e46009c64b40c989f6111c7ac40bf800a3a5c0be81110e721cec3b8874702ca001474b817d000206f40dd8f5b1ea6129c4558833017d01ee087943103b901c66a58ec680af11ec23f841b00aa392a01ec02500021a2433f8f4b05723d7a009c0051d2e07540e581d11d8e3bf477581790685002621c8f58800b00247aa803d1eb2004c0008439000a200439e807b1eae015c725889d0555015e243825c800b00247aa8057019200f47ac8439092600142ca80e91b9203dc03884c71c9611ec44e8cc70e7e118440b85d301eb009c29540e980024452064c01316d501ee01e8f59087214f202bcf55007a3d6421c8493002600142ca800100ae0fd42038f571daa392c078812680af13ac26f8f55007a3d6421c8493000a16542948813102a1f8c4008d471eae01ec2c3805680f734cc2d74057894e11c49d3847b1c9603c4263400980b2000407480091c96015c009800500f611ec23f8f57012e129428d80c91ebe19fc7ae921316422662064c00101823d743448f4b05ba039c1e4911e80f700f47ac8447113a1d0c402873f0f1a1cec3a380eb002600142ca84c7092a125c2488f5b1ebe3d5c6ce8097112e3bac7a587b700823bf2004c03d1eb2004c000946904ba121c23d8f57092203246e480f7088e01c440087ff0e7a1fbc7f7807500f63c5c00490cf054211a445980c10c75032602c800115f1015e00980050b2a0004086811902363b1c7758061011606e402b8e4b04ba01ac870876f100a01c405dc0851b9101c6009800104ba00f47ac80050b2a03dc223805080d7121c7ab8491086e11442278dc91eba03dc02888010ffa1cf43f0807b058204745bf405782323b1c08d8eeb00ae10dc22880711b91015e08c8ec702363bac0dc810d007a3d64002859521c2431c815878b0e7e1edc77e90db1b92111c44e403d800a066c009c0131c96066477e81911dd606c40458177000a165407d81e30f161e3c39e8805007a3d540328493238e015c6e48dbf157e3fbc02882f31e2e0c547a54057807a3d5424980131c96066477e80050b2a05dc07d800102a23d6421c8056807b000401e8db51b9100f60098e4b03323bf40c88eeb036200142ca817701f6078c3c788050f161cf4037803d157e3fbc78b8051062a0322028c47b090e17ec263403d87e6004c72581991dfa064477581b1000a16540bb80fb03c61e340d08051012210dc22484471eba3d642778cc70ba6047c5ef80bb0071004e00281770b2a004c6e4803d1dfa01ac775811b0186111c3778f58818703ac44e81430e7e3d6c3c68930817f3d143d08f4a80d700f477e80131b920264002856d0b2a05843db81a90f161bfc39e889d0ada) (ReplayFast.packedGroup 6 0x43c0078f5707da126400087e50fd21fbc815846903ba46c487f8f5b1dd63d4c04985e7008b0de49b240419d8e3d540078f57000a3a5c6e4803f1b7e01046a34035806a3b1a020c7e90fda40ac3a180b9056500d623d80051d2e043c0078f571eaa0fb403280131dfa023c000847f1c9601543f39301040605dc77581b9006a03dc07e8dc91e96402414e82a91eb23d1478b902f0412476a01ac1b9000a3a5c0878f5500263bf40078f57006a1d9c86387731566059416085431eb6072c3ed84af1ebe0b241678f4b053a3d1201ac1b9000a0acc74b4013809e392c01a801300be36e2009c0130b3603ec0078f57093606dc04780051d2e01048698753238e1e9c0bb81791dd6018407d800f1eae004c24d81b7011e001474b83f3008a4f5c76340458002013c7258055015e0a1c0488121234600e44b38379040a09d47a24041809e392c02a803501220104763804b00c201447af82c9008a3d2a030c035009e392c7aa8061009236fa030c00f0a7a3d5a028c3f3236a1b3c2ff850b1479012e0278e4b00aa0244009859b01f606dc2ba800f000a3a5c000878b03c6079c0bb817905ea02bc6498eeb1e960a74154812123460ccc9db855880830b04009859b01f606dc00080411e96012c863878b1db9012e002832f1d2d0116160804f1c96015400082d5059e3d4c7a292e7053a122c24483c3062101060028e97021e004c2cd80fb036e0bd40f3878b218e077201ac0451eaa10dc0278e4b0026166c0db800f1eae023c0028e97000211446e4805f006a01ac0204045886e013c72580130b3603ec0db800f1eae00041f680451eb225543f490d10f1a20040288f24808b10dc0278e4b0026166c07d81b70002116c22c80690f16200402881e2808305dc76a4035807e09e48718e308027003c7ab8491006a3d640228f5f0026112c6e4804f0082392a009c0451ebe02747a981b5006a3d647ad800f1eae023c0028e970002012c6e4803f01e609e4059873f059a1e34481859d0025012e0028e971eb601147af8001013a3d4c07d806100ee0b3448181d11dd605e40ea8ec7006a3d64027859d1c96012c0518f5480c33d6c0328f5500c213c203bcf5b008a3d7c257809d1ea606d401a8f59001e3d5c04780051d2e00043f08787009e392c048807702f23bac0e880e705ba3d2c1da859d03cd01de0da800f1eae023c3f087871e49011602280768167017c05d4045806a3d640598447008902ce04e8f5305aa06d40078f57011e001474b80b31b92017c01f80f30177423413c40b3813a3d4c16a80351eb2028c7aa8065036a003c7ab808f000203ec2ce8737238e2014028c17700a23b52051c4510091027601a8f591eb6003c7ab80051d2e000402780fb0b3a392c04885e71ebe02746e4803f088e09e439c87430d0601543d288051e96014405992e7062a0a1c7a28f170412074a04ec0011eb6013c72580910bce3d7c33f8f5d08ba013c05140359eb613ec04e8035009e36fc051c0491c9500d67ad84fb1eaa003c7ab8005006a3a5a04ec4fb1eaa003c7ab80051d2e10dc01ac4ff1a8e00d4763407d804a0004344867f1e96348c7af4077809e392a022cdc9008310dc0244035a05a0cba008c0e11b9203dc02f800100223d4c0df8035008222947978f4480233d7417480ec801f0044007807d1c9500d61718f4a802300440078e4a8023001474b8011008a3bf2008c0051d2e0044775817d00050046231807700223d6c2ab8dc91eb202747aa8441094e03ac00181771a56409c01a8ec6813b118c03b80111eb6372404e8d731dd502761fd80051d2e05f405d80bc80ef01dc03dc0011b6901de06484371eaa3d640028e97000603c40bb817d1dd601dc7638035013a3d6c2cb807a813b155c2539026806b001474b859500f63d6c2ab8d9d006a408203dc10f0926070424f8cf900f61ff440984c70a56186c1224077838a34ac80d9011024241d4941404f800a3a5c022c17f000500466e480eb1eb23d5c0028e971b9200fc02f844700ea1ce439f88170022209c3f184950b2e3d5c25284a91eaa3d7c33f8dbb0bc619844aa852b0cc61b642bf83ef18e2418a008cf590b2e37242238495000a3a5c01f80750e862014263847b0e721d946a58ec70e7e205c04b805f000211d42a0928d0022039c1608c711dd6048400a8bdb12f603d200acdc91eb2111c0028e97007e01d439c87651a963b1c00888270fc6165c24a80151eaa118430c8955084a16042bf83f10386117a00ac03d05d900460028e97038e073407c8efc801744f403a40038006016c00a8dc900163d2c00888b307b60a1c08e40118ba6000a005c015000a3a5c05f810f1d8e028c00a80e9050e3724001805b000a3a5c05f81111dd6024c0878ec70016043407880430002004444e847b08fe1cf47ab83f511ce2c6c10a8f5b1e8a12540618efd018a48547af8f5303862c4200ac00300b6001474b80bf021e3b1c0888eeb039a010c00091931eba0204806843708b63bf47ac859d0cfe1a247af8f4b06a60b747ab8045061d000e04c80011e2e000c1438d27051e4b6c7a5400381e2001474b8043013a1d2486880031eba01dc02780bf02223bac049801500020204806843708b6114477e8f591eaa16747588493084606d40db85db1ea6179c7ad4003800601de03b80e99b92001474b80bf021e))))) (q (q (q (ReplayFast.packedGroup 6 0x103c01380090023025404880110caa0d5a008c02501220254989805d125900260048413201a116c228800b00064954083836906da1b4c00780110df61c043818e7307ca425c51d400980124294005840f004e000c209845b24aa041c082803d083e00fc37d87010d5216dc3008f291ee6387c72c403f8bae374469687c704a500f61c487aa8013002c207802700061e2492a8aa701a2034c3398451001100d65c78863108607843aa8b511c1a366a005c00b009a402c065898501a6033c89a917706e21e240018451082222d422d8215175600f48c18cf3007e2a9c107803506120b8475a817505c23ae47508ea91d0e3a7473c81b100c500fe805918300124aa41b4403d8006013480580cb00160db42088bab116a0854102845101a644d48bb90a506e21e248c18cf300122a9c01e8d491e163ab473288991efa37f47c7400b86e21e24026800308a2116c007800b007e402c1b59183001100fe026845108b6003c01ec9d5154d002e026845108b6003c2ea841106e21e24001900b22ee44d48c1800b154e0da444182cb03b234a201ac5b11a51002e2e7800a801f00b40198b0c80170134805918306e22f141b4800980122cbc6d640038a6e461c81b86cb0e32000c0058e3d02b60d8a005c00319d61b2c29b800f001628ec92a400b8a6e33ac81b8411230e1bec0078f030dfe1c647b090a5002e0044026900b01960344067894f02be002c19f9117105e47d2008c5d708264954065894e801f000c29b8460800714dc8c386fd0d96000c0078c5924c600446c640159b9e243c70240118006461c37e800f0d9614dc62c9263024248ec81b833f105e171c45a400fa30e000c37f86cb001e32fc008850b02b6349445a4011a30e1bfc65f831b0a6e1bec80a801100421cca009cac9005500468c386ff0df61c643658ceb0a6e145c72a901509b2175c005904b222e00ac957400fa30e1c6429b8363206d002e6e98984800b304c22b8c768007000c28384290d9614dc81b91870dfe1bec38c84130b9e1acc0ab83631ba6233a001c507085210ac8c386ff0dfa1bec6758003129a103c20986af000a312c2c94005995639740b980388007171c4a64001800600047ad40038016003c7ab800508fe392c02a847b00263bf41018eeb0012372407b80110a860052000c0131dfa001423d80030016003c7ab847f1c9601540048dc901ee080c775844f1eba00942488001039612ac073850f05820a92002c0091b92002c21b80051d2e00fc00180f700ea1d0c402800f1eae12442278f5d00223d640098efd098e165c7ad81cb00f90046005844d0005002e0028e970012372402f800300263bf40078f57011e000400580c11ebe127407b801109f6140c7ad8ec700e2043c0e08767218e4b043a88b110e8e0b041648f531e8a3d2c1e5830b050e0a744b08e4a802300440048dc91eb2111c05080091b923d6422380350022000c1f980131dfa003c7ab80050002072c2838a6903f625bc02b4035802200246e480f7001e3d5c001800b01823d7c24e80051d2e00fc0098efd000211ec01a8f59088e01d43a188050d06131c7a585971eb6072c25588a5053d00d60048dc901ee003c7ab849d000a3a5c02f800300263bf4047800109f6140c7ad8ec700e2043c0e090c725821d4458882c105923d4c7a28f4b079622ac18581251aa50046008800b001e00d42e89016806b0014008856b0b2a003c7ab8003001603047af849d00263bf474b8055091600d40bb819f0316169c7758b071eb500d62ca80091b92004c77e940d006a0e2422392970b563d62008c003001603047af83f3001e3d5c00290e51b12015c2e9802719c5002e7ae800300263bf40058ec7038e00f2005c0091b923d7422480051d2e00fc07b80750e721d9439e80250006004c77e8001056646c40e08eeb1eb612ac0088b60801301ec001c9f70016004c77e81770006392c004804301ee0102021c00f1eae3d546a387ed0e86002c0098efd02ee000c7258009000a3a5c5ff80419fb63722005c0091eaa004c77e800f1eae001474b8041202237246df803f01ee002a020c0131dfa00240e38f55001e3d5c00085950082010c72580f108fe443421b80c8808719bc24481968083003c7ab8f55093237246df803580263bf40078f57000a3a5c01f80f700ea1d0c40284c708f611fc3f38e4a8013010401a80051d2e3b1c087800f1eae3d541f6849900ca004c77e808f0096351c02287670fde1d1c23384690a8200247ad85431dd6011c0bb818b1c96010c04f80ef014a1c847a58287040a09cc8358f44808f004c77e81c5086e01fc0ba40099eaa003c7ab83ed09323b1c01a804b084e00242ec833480133d540078f5707da126476380350096109c02287670fde11a42dd84670eda0f9c6a384370082001474b810f00ca023c0008d431a8a3d7c9b2866b0bc618dc33491731e2e011c390820b00121514775400980ca003c7ab808f000a3a5c08783ed008e1c840098efd039600041bc8f53037e013c02881ff0b4a0022028c0051d2e011c3af874700263bf40bb818b0272392c11580a4809f0ecc1cf4045801e3d5c7aa8ec7006a012c6a3843707da126402080051d2e043c032808f000207748d890ff1eb63bac7a991731e2e011c02284690fe21c8c104880e808b000404985e7001e0112025c0051d2e) (ReplayFast.packedGroup 6 0xee323861f007500d601a8a72807f193c01f403581ee010c5108121019a291c0898a57006a29da089c1130c32010c08d8a2082270334523812101ee010c510866d10a61eec8c28090819b048408f81130d9a03dc0218a2105f2191c08b86192802295c04886b9045a50f47f48861072609c418d80cd20ba0df45378329071614ec27e411f808628840898117031a295c04886b90e25010e0898043031a047a090c65d14ed047e52380910d72191c07b81131186045c08e8a711062115a08ec62d0061010e021861901ee295c17f86470226045c3168a710cb61a2c42994250121010e07b8a5705fe191c089811d14e2187c2dd865b0d16214c42a87bb108a20f431f845704e2291c3668091043e0e4c6568043044e2bac19240438caa370423c86ad0f26010a08ec8c30061033607b8a571442165401580cd180a203208dc64b01ee044c08b9401012200fc523411394ea045c53b864709e5044617f84bc821f2ebc07b40bd8de220dc44587d710c21f241ca8b2707720c0c05e410d90e21bf483e40f781ee104420a8a0d0976283a07bc0f71432083c0868ef881ef284435b810d01ee33ac3168a150006283425d8a0f0ad632dc50d85750d8616ca086c647142d03de50980f70006130450640f9882203b456f40f781f203dc6578411141903de07b8a1881f3286447d80f781ee283c01382270c9a286443b809081ef284c260840f141903d65fd933a806b1b1401a400f803e003a079c3410be103c62e58d1281df170c50240ed8822149a075c3d11d6503a626b83fc81af0cf44e440cb8c9e4972018c5c30caa31fc03d8b8119360c6c01840c990e21bf443f40c58d6a2bca061c38b06f9030635c8639045a3e3205fcd4921d902f618c92111b26221c82884a3036e063a05dc647266d02e617f8937147d02ce49a87f6814b0be41168c19245d025620a8026812302442088415012902460528003140e024451a864d14861bc47828a40814b024404aca35097628ca048c091012a28cc001c63300050256048905717aa290c51f865d0ca61bc42b58ceb0c32281c3aa80a52461024623d8a3714861bc452086bd012228cc04a91a510d22df451f40a587122872051c36d0011028637c87df077e076c79f409f8ad619c204ec3891b1d025620a84c88123103c51a407f826a0c9a03ece71155501ee02d85d680f30c6c76c40778ca2218203aca831ef62802038c3a9279d01ae3698c4080d3277c3de4065870e09fc1d3838080c70c6c9c692a902e60a0420b8c6a80c3194c014802b1b2a275418d846b12b5017611f800080af1afc6fd85ea8083352402040558ad648c2029cf230ed6016c8e74051889a1daa027c64710ad01362e18732808f08c4022c23318d501063e590ed10e61f7c1db403f8d72054a01dc65b05fe265a01ac2f7004b0e5493440118c8e193c5d3400980221e240058009000610dc195831f0002009402080471a92328455385df008a00fc01a8e511ab23984847804d216600e439c803b00f100d6008831f001600940048789008e32845648d4900062bf40008aa70bbe177401a8de71bae37c4215828b1ff2376a01ac0470022000400187891a922a9c2ee832b086e00d419a8f7e809b1b4c10b8e230431011e020801100020cac00484371bde00fc0228e65006a3df2020c0090022002c012831f0da6014c4a78985210608d4467821900820d6a022c0110f12002c01282150eb500fe008800b001222cc14d803e808314142858460807f0094008831f130a004400488b325520c3201ad1b91135009604a8025012e00d444c88e4806b036406b80110f1219da008c00b001210dc10980110bb210bc55c832b11a600d404980950122025c0128e651bde3df47d88fad1dea03ac7cc84990fd2434481590b71da60d447d281bb1e5d00d600885c30016084c55c8bc5116900460058b2525fa035c109875a8017000c2078027006a2d440088aa70de6002c57e8b3108222ce435b803f008a2af40ae84630081011626a856702e2397201fcb3116a2196c2dd8afd1686011470684cb05760f8404c8e631b3615d40b08847109a202c3ef84e5097e04b45a581a319f6076c3d48b1c8023000c2078027006a2d44598801100121b3c4e984130b861e241738405007e13545a18b55132635b45a540358006103c0138011006a1b3c4e984130b861e241738405007e1354023404b9d1a3a8c1328d6e808f00d42078003004e004436784130b861e244e982e7080a00fc26c86b10016107c21780090c1a44ac4248d6d09f2147410686b1096a00ac7ea403f92c61de201ac40f004e0024001803509aa179419a8241007e34bc16c86d30941010e2f08373007d00d62078027000617940048035066a00fa01ac40f004e000c9ee8aa700160044004913722ae3fe41208d2f22b61e4c16c86d302121bec38084a1082213d4392861f006900fe01f80431c1209947a1404384d6099c6e1403f9f42378c1348f348017000c20780270022002463f83891b8219542098411116a16e42e18aa71afa00fc04c80431c4e20b40058045997a2d445988e0d0cb61fd431e4043813232f4138829d0bc22d44598815510961fec24084631c1a010625f9221169500fe32a8c7f071237042e18d7d004e16e465e82bd04e2002c59c86b716a23924553400b8bca386a004c0030016)) (q (ReplayFast.packedGroup 6 0x13a41ff88df066a39a41288e4e81f302b406ec47501c6129c0bc40ad80ce0e442b3817103524eac07c8029010e03740b88b330c82492466f8567072205c40d480dd170a156c96386b1057e20cc9da4067815a019c055c18b13ad019e03380ad0116023c04680ab136605f44e540ab811e12fc4c78ded1339019e0ba8067015602b42b38087105a100c0a584db2876062425f8968831306240c5c4bf13450626047808d097e26744a986c5072a3ee2033c56702ea02ac056808f011a25c44eb818900ce100c4e58c150cba49eca1d884312b2223c9084189810e157c26e84db029505d60b8808b011e02340ba89cb13ae26cc0bed27b1096208c92380f9151105d6056817482f719246bf417990b211da0bac4bf011e268c4ce8ded02e2263a0b2c38b174905061c5814082bb022404680cb0c9e3f9a0a0c641174904f609e814102b714d400f4141828223fc4f0815b135a250c32386f30116022476b415b827a19042b482ca828327840a0813d0e36022c047808d078e033c6bf89bc828324ac4f089171286192c044808d045a05043d682968283023c046883924f6279a09ec13d0282279c09e88d9028226f4045808f24e215dc4f0808f1b5d050600f88d1028214c44654141803e147c045808f20c904f607f8719027a19040eb88a6827b0e1c38c864120f20244465801f0a3e022c044813524b61dfc40584e681ff250c35c89e70de2023c0468eff13c100e601c86cf0ae20e2409e947f0b86261a01cc0f902460da40a080390ae20e2409e8411099a25bc34f80ff034e03e409186550c6a31fc1ee8253116603da0a0c15b027b1334277813d071200e434f8571024605040f888f3081623140a591b307524cc464c8c5a82830e24410814b07e62d143558d1717ee269a07cc57110e2048c26686cb0a6212c41f9813d003e046438b88a90f9a03bc07c40398ae2048c26680931b1a057409f813d0322059429886cb0a320fcc08c80390f9a1bec0a0416582ca024c0ae813f027a13a40918547012604fc36788c909de093a0b2c15d09de024c2088d5504ed057e091836881ff402404080ff0359057601490e5082225720adc57110e24394627411987124a5a016c02f005a04620a6c3291249052e01c88c91ea1050611083568247050432a83891b8a048c0ad83ba82470e2432a831b270e10440a081230b8e133494786d3168e13b494b8d7d213a0d7a0a0c31b0b9e4e1a091c31b270e17142e384cd251e0e24091841907a5048e32a85cf1b89046601c9489028103a6770800a81b7141494240d98b4600aa067ccbd00524fda058c6cf049d021678c8d2f056d01660a290a52212294200fc0f702ca007a01ec65d115d007e403815d0e321b2c37480590ba600f40678389003e040c1578c930295007e06c803d019e1c6436586e927ce0e24838801f07ca425c26c80da803f0e2408081a5201e007c04280b1054e015206cc0cf07121c64365803d20e20464170809122de08fc18c86c701b2210439a8337252e0e4c1f284890fcd0366365811905c241c4048916f08ae43f2067c03d025a41c406782e113d20244136916e819f50a49b3403d8d9641c401e80d9019e046417089e90122057c13893e7078a31b418b8e55245e15d43dc8fd7224e22ba067c0d927ce00f41e283d10d9641c46c6838106fe1ac40918b45019e4b6a06cd3e7007a0f141e886cb20e219541ab80e91b1a0a041bf86b102462d1406c8bf881d31b2c08c905705c219541ab827103e643f201ec03d0d9641c40748271029a04640afc9e9012208b414987bf230a45ba0a6c71927ce41c40a681a5212e4f3a0a6d071070e3634019812328b103a69f3907101d236341c38383079a0e02074c6cb023227a462384fd01d21ac472a8519180e008c041844712e903a636593e70e320e1c9cf8071070603a45a986b3024f13547ea4119899a14645e8851680b34f9c83880591fa232cc1728c6c810b02bc0588389231101660ae811900b205d4042907127ce1b2c0938cad029a0f441e28179168a1ac40af85150aaa0dfa0afc14d27ce0f4438c907102be0384081830f19264a5a0bcc1030e32007c8d080af0cae487a042d07127ce1b2c0938cad010a05d41e283d707a205ec32a8307057a05f45a2817909aa24544a291a3189905f60198e3d02463634305417ba0e24f9c3658127195a02140ba83d70e321ba489b81790b9a059a0bccb4509aa3f544a2891482eb1b2c38c85d30dd1059e26c8b8c810b41c43658cad0e321ba409385d302990166042815d00b1033e06780d32302057a06cc01f00462f940af40598e321b2c37493e720e2484c1f980d901c612ac02c816702be145c72a8c591faa174c0a683d1078a0dfa0b3c4d90a2e036e09180da80b32c5402c82b482331b2c0ae816707e605d408c8fc282eb32b46b58e9b02d7111c01a4167995a1b2c83881271ad63a6c74c84410069049e0938144810b021404180d313c5059638c868082c70e3c38c811482bb201c38c838f022a1d044ae41578de21d3208cc11916a62e8a0a9c6150cd905460829254829b23746b4826504be3a220a1c2f905fe2dda09dc2651e6d04e611f8c24824f1334258412593da287c0ef8a268243168452d411f978a1b4c39986050071046e2608034822f1a64089cd490db1033643589728087346c35e820f2315) (q (ReplayFast.packedGroup 6 0x12fc5504061810e022c06180cb00fa01845168075017e277c0a280b500d2034406980b7020611d40108ea51d220a141448e9e80c301845328ef701962a640618a8f13be019c4058c82819715840308a650e360f5430380c3011601d45418a0101221ae455586490de61be43c28ed7030a2a3c09684cf09c6023a061c08b00c229942b681f5018620b4232806114ca0e3c19140c3953202fc547808b00fa01845328a83155633ec2ba8b831b5e2aba05fc08b150602b6208808f897600d2046c38f0e360452045c06114ca02261c38950810f021c2ea806114ca0b2c6ca856913bd021e11380911f1a019e0488aab0c8e1ae42698aae80c3018454c86f50122019c0438aab0c8e02248118699062e1a8435c8863108620dc4458aaf120e33dc9504089805210544ef408780ce1954555864700c22a6437a80910d7223ac541807d181e1be441c87df1b362a9c07b90e709760e4c53a8b950822089c11885e905a6277a033ca2d05f62aac323806115321bd404883b30d72021c37c8e370bd23fa43ef87b30f860e4c13887a905320c940bf8066810f021c048406794020c5c0614061955e0ecc03080670e3a0f1c0154067938201861d98067011201842b28dc680c3280403086f101221ae4430880b075a1574547408980ce0e2403086f101221ae45418c0f15563f5c41c8a6d14a60c6ca368585154d021e1168a1880cf28b40488a010de2018403383ad00fe2a3a033c09107661ae4712886480c7187c0ca40618c8e2aaa011c02300c60ecc4ea808913ca02fc43487af00ce02b44948061024626a2033c08711be008c044899d00c6279435e820f00ce193439782ff1221021e0118089004e267403183b313aa279405f886906361ebc43586b5010e1b442e180ad0c9a24a4119823115f639344dc40898046018c1d989d5041e022c0448847109621ac41180bf02261b7434b86bf0a3e237c04689a31fc2270c25f8db713ad0236011840f082a263429289ae81131bcc01180630766275435a808f011a191c321869521e6044a031c02300c625cc01186bd11dd018e03180cb10d2037451f886901fe1df404580890c9a03e447e925b135210544ce40ff90d6008c35a84d311dd03e6014899c81bb1bcc323949f0045032e43480cb108a0234047927b0f7624bc4a5891d230a2592065c02310d21ebc044808d1252193c14b8227004e018420a89a880c3023c045881d248e26e43be8023011228fc92d806111f902ae43486b52619018e0558869019621a440e89e5070e03746ae892900c6272c38d8ebb027d018e40e80870116023c25f9271133a018c4dc40dd90d21ebc044808d0c9e0a5417c89108197211440e87bb0efa008c043808b011e022404686470866032c32188df0d42252c48e922f125e0c6c95483a505024f8c26889af24b6491c480895b1385032e011808f011a3bc405f40ab811e02340558869108a25f493d89768157008c05580bf12f902ae4ea8023827a22f40558023116102ae45680cb01560242065c22d012102ae35c82fb011202340ac869d02b9008e05580230116023c04480cb1386240407c89af248e20943c280dc81f303fc07c80cb13ae1c5c08c40cb81f2236405580ff0e2e357c065884b104604fc3fd81410256027c4c74141815603fc38b8d5f0196212c411813f1072022c047854d0d22191c43c40cb81fe1c5c055808f011a032c93d813f8116023c4dc92470a96307c4d440cb903603fc38b8655027e0e2493088d70ad2267406589a8827f023c046927a823315a408c40f9804604fc48088fd004602ac07c88f6827f23bc0558d5f0116023c09f81830ef61e1440d927112721ae437c8647137104fe09e88bc81f3023c6f640ab8156252c09f80ab01fe04f44be80f90e2e275c0c181df0f061f749fd891c81f302ac1c4813d12fa04fc0a089d7030603e43bf89af20ba202c09a8eda82830e240a080fe827f02ac011890081f3190483c40dda4b6252a055c0ff00460e2406e80f9015604fc4e581418ac21904918413f811e023493d884b0ff6231c095c647011e022424040ab8de204ac32384bf015623d2095c4bf133902ae047808d03061e043c28843015503e606e813d12d204f407f84bf124625c206ec6f1027a023c04680dd12ee191c93d8843252a24ca06ec4d5025603742ba80ff0aca0e2432b92310046023c046813f069249ea06ec0ff0aca008c1c486572462156407c812b01ba04fe47e89cb03be060c3bd87831fae1f743ae870e8257023434686950d861b1446f812b0cba0f62095c0ff010e16344af40f98aca008c1c480ff0cae48c404780f90e161c4447e89cb03be41bc0c140f98aca156447180dd88da023c0468fb90726105c4b340cb8d6e303a011c8e9027a0504011802a815b022404680cb12ed02ae321868f0df1019e330865b13c9008e01480ad01ba019c0448023015a0e44045808f01564eac0d68e3f0ae203e446888c71196238c324812a81f3022c047808d0b3626544d9817b139502ae0338089011e2ccc0468e5306f2399c0b480ad0155008e0568067011e022404680f91ca62ccc1bc81691cce008c055c089011e0234729913f0b2639bc736870d0155008e0338b330326023c04480ad05220234729837902da09fc140837b010e008c43e813f0c82247c38f40238112023c04380231c66) (ReplayFast.packedGroup 6 0x24403f89f8800f01dc53d80ad13f201dc53d809b050e051451c9367000d01de026800500c214d4002804d00c215ac03b8a5d05f6193c04886b915b20282026c0b9001621a435a804d191e2b82026c04d001601e443486b5191e33b203ccd4900f24d8c0458525044e24fc01a40b980ee275203cca9b045e01dc5e4807917720e540638b0480f32494052404d81221054013822714f6083c089403b85fe2d0a002c04d017e032c0028b3d00ee31cc0488079277246141138b9d01de341c01d8d0480f301dc63987bb0fae2244873400595361bc403c80cb017e013403b80b90d72033458c803f16e603e463a800518ee323c41d40f980ee25b408e40cda4ee05743ea8fd70cf6484205cc077179202e458240cb80f2013403b8bb9182630e458986b917521f5c6478c3c817f01dc3e78079009a27546888c3f18f2342432381df11122a6a03cc04d00ee2b4c55a82ff15962b8449b8a9a809b27e454d8077017e032c048804d18f22dcc03c839318ee1ae437880770c8e197466086990a72030e0918a5a809b02fc065804d173a342404886b915361bc403c83931a0e191c66d8b3c809b024435c80bf01962a6c37880770636077c066804d07260e641cb93b51a160584138807913763444323865d191e2ca40c080c311161a542df85c1026604bc181857901f101e618d8d0b05024ed48d1865513ba0e24366807906b2035c79193e3025225fa026c65513ba077c378831b1126467c3238d111a1a03a4316804c819b077c06683bf0fae323c5cf40cd80ee02d2065ca9b01221bc432786b9106e1f5c03b80cb0f52297205fc0cd014a249400588690d6a323c09180be819b2a6c378800b10d21ad4a07883680ef03340be87cf00ce002c54d886b0de205fc0c180770c722e7203bc07702fa019c066800b10d21f3c6474185842a309c46d40778112060c0be806715361bc4066800b10d61f3c5cf8077199d060e0be806715361bc4066800b10d61f3c0c1871b013e06140668183255205f4033800b10d21eec54d86f10f9e009c11382a30652384c51c8ac1106d06169458be0830705fc0be87cf019a019c0058869191e341a0bfc17f0b2a046c0be8067019a002c43487cf014a323c327864d019a060c09185c8830705f405f806682ff05f40338a9b0d7a1bc40668d49124a0d9a0bec18d019905ee3238a96819b2a6c0bd80cd02fe33445fe8ae302fa04d40568cee82ff05ec0668ae317fa05fc0be8a9a82ff04d420a8cee82fb1bc40bd80cd187e2ff45918d10819b024454d86bd0de205ec3e7817d02fe189c59580cd251505f60c1817d15363f9410786bd0de20d9c32380be83072a6c35e86f1041e10540bfc027044e0d9c3268be122ba308a0bec20f15361bc4512864f02f61f3c7ba417b803e14c428f809113f22a1c52683191601015e2de805682f32a247b2809082eb096c000416582ca00aa0b9c6610f2905a611f805d0dce3a720aec6b906ba008a0acc38f022905465728d15188901ae1c9806a8297002c434813f8d6a20dc37b86f3027e28fa08fcb2d1419021e62b80871a3a3962008c0110a46225208bc9250c8e08b42974075a39e01d2089c64d027903f649292ab1d2903ee36a8c7a814f102c0534047808e09c407d80fd0b72276408b8113147d045e4ec89c5108a20dc31f86b917de19a45fa40fd8c0603f2023c0fd0636277481d8173008e342c1c48655056e0af448f83ae82271ae46d940fd86360ef407d838914b6271471688370d7227345f78a3f17ea0bfc03140fb93ba003c07d811d17e503ee00786b901f608cc07789c5195233fa07dc31b01d2170c4ee8c9a801f03a42e1831b13ba003c57a40ab8156002a070c0fd092a0382078c0f1073901f681186a30741005603e801481d308c418e40a5801621a46a486b5106e38ec37a8a9a8017002c20a8095044e002c0918d4921da02945b28345027902960898df902261a4c35a81170c71002e08986bf1a9243b45548d490dba43b40058ab6801f08cc20b8026801710bc05283890016352436e851f0caa24fc00784051ba62b22052cd4921da267c0748d4902261a4c34c86dd21da04f411386b510c2417449f80fb0a4a111c5cd80a5167503ee5c3922f141903a66a490ed133e1ad4089869309c2002c19580e9179e251c51f83650e261ea432f81b5092e03ec1d180f187ce0382074cd4921da2d92005c00b1a921b74876858a8017352436e851f02261afc876814b156e2aa421781510c5e170c005841301d203c42ea811e82a3044c0a586bb2379052e4ee8d4921da1b7455b81130d7e2aa43178d4921da044c35f86dd15522adc38d851f255209fc0a5802705fa07dc0f791350859052e3f581511ad9050602d8d5a827f352409e4117a0ba21ac08b8324827b0314349869d21b902f62608a888047008c05e412b80462c7a08cc023238d03fe011833881f3008c85740e180461d62004c62f00110216592808481bb2ac457440cb94ba077c54940c39a1215bc63c40bf9a0e2b849b78cec816f187c33640b58e4e1b7c5b9408b826a0ca41179308810f315c198828d1e5101f603e825f04d63dba03ece8f1f3901d636793c080e3103c31a4069871e03841d4816900e2069c0d481e925d63752033c061231e105403389df151e2aac0488647064d019e03380610055019e0148a8300c2)))) (q (q (ReplayFast.packedGroup 6 0x21146728ce11236055417f827125523192020c00b10d200e435a8041191e3392020c64d014900e6020804d007200144ea8b79015500e601c806b004e1b540448417030e0254020804d061a275407b808306da05140638baf0096173431a824d119a32ea044c93f00d7016c02689d500823b848418c27119e253c417404d80821af4378820f070e25445c78366808300e410790ed10d21eec32a80411fca009c1138e13009a022471d404d841e271471d4047841e081c2078034808303dc01c89d5001e0c6c1c48047017a013432380a70fb2298c36a89d500d60102026c20f21da21a43788f6d041e296c7168de4808f275410790ed10d21eec35e86f1004e089c02680350822011c1b38089829a249409a8ac0809b275410786bd0de2032c5c48366807303dc02680890caa0e4406f8dd3014600d406f89d502ee083c87688690b2a027406580bf0a4a00e402340cb8222188c25d800f18c102fe0138227041e02fc25d8c62817f43b443987df10de1e8c35e82ff27f6508c1cb8c6f04de125c2cc805e813b037c4ea8027046608c41c882270ada05dc10790ed10e61f7c43787a310d2207440487bb0b2a0534323864d025a318c04e82ff00824fec1cb8d31138a09bc1cc81db00be0014292857b0a91028e04480df13aa013401386d501be174c0514089809a03dc5c78f0c809b103c01a804d0c9e0e12026c40f006a00a404484150ca615b42ca80f7059600140bb820f21da21cc3ef88671fae21a440e8809009a1fe40a18b9916ee0efc29281db07161522026c0bf13aa0cac002857d0af6013408884bd12420c0417980f0809b02fc2bd857d041e43b443987df124e050c5bb83bf072e013205fc20f21da219c7eb86bd2542050ca118b76811302fc04489d4817f103c2b080bf030e105c06385cd0fa22382063c6530ac2175c6e886ad0d4e32ac19d88b880bf017c09540bf89aa309c3699221043225ea05ec40d02460182038c07114f902e600880fc816b075c00240ad8d6a20dc71d8a08814f19541c4831b04620a04a3e92a90b3d027632a80a7029d026e35c8b6c811b1b4c5f686b280f3018403986d5006a275407b862b011a01e4048809d01f614fc2ea862b044e026a04ec5d300e5026e40f8d9522ba27ba03cc09100c200d407b8073044e18ac03c408d806a01cc3128061044e14942648079a2ba292a030c073048e1b541b4841500e6174c10780351bde111c03982270122083c36e88690f764aac0308b59159a0d9a039c02700e600a403c802a8117225441b407993aa02340134077806a1494714836e80e7009c20a820f006a01cc03b86f30a4a1b745be886880ef00d4107807300ee369459d4077806a009c03989d500ee30dc68780bd1fca2da203bc035041e2d3c039c9d5004e083c51f946f0db221a43dd8073186a2cdc8c28b991fca02f2039c20f28de1b6443487bb13aa009c292881f15a22aec8c2852f1fca1304572406d8aca0012030c6990d7a1b041928bc2809b131408c403b8d9a1baa012cfad04c6379a003c03500ea473c5f44005804a2974002800708f601344ae400782b6001a002c007003e14d400280070e321e6c53d402581220094512803b000e1b6c002403b804a28940268035000a00a4489804d000a00a45b84025804a00ea026c003000d00ee143802b0009009600380050ada2a6c01286190c5a193c17d800501ee2a54116866102e601b40a9885303b604b43d7838b12ad00966758006801b08b417b86b915b5001e0068007000a05dc4ea820f001621bc43987a30fbe00940148027044e2a6c35e803b18ee26dc6678b410c9a0bfc9fd84bf0476439c637826f036a0b44332812a80772a6c3238025000e00140148027046608c400683910caa374c4ea800b10ce3f5c43488450656083c35e83f70ff24a841c9803b02220c6ca36887d12922cfa01dc2c7038625ac1ce83e701c100960128007001a275400588691a36001c00689d5001621cc3ef88690f5e001463b8b9f22a23f3c1c5831b25610096012800d016a001c54d84bd1a6a2e7a012c007001a2f2451f8b5d05f612f454d400d800e2a6c10790ed10d6003435a940f09a5003632a80051b2a001c54d820f21da219c7eb80050052009c11982310d7a00346658991199e4a841c9825916e100360038a9b041e43b44338fd7000a00a4013823304621af425f89b51a0e4a8425d839304b200d2003c007000a01346688655001a365425f8d08801b2a6c63c8d110cba003461f86c500760092006c00d000e0014688865d18f2033c9ee87cf0caa20dc43c888b107202745538dd1168618645b6400d800e0014688865d18f2033c5fe8391137e089c118823310a22d0c61f82ff0636018c55385c31935001e5d0800515364f74688865d00c2001c0068c7905f649a43468364801b0e94006400780c22a6c6888c3f0d8a4a8444587bb000e2e82030c00527ba2e841c98061001a30fc5fe803f16850036015819d00e636841c5831b25524e34075800d02da1cac57b406187265194002838b06360df420f8ba118f20bec54d8d110cba013412b8061154e018c5a140618da23102026c40f006a013400280291536194c20a802b1b2a31e467786b71a2219745d086f10e2501363148b42800f314c5fe400582f600140268061000e289432a871700ee2a1c2b4926080ef) (q (ReplayFast.packedGroup 6 0x1be43238a8c800b00e403983610122002c37886f5003e011409680f7071e013402b800503560264517876914a90116005801f0de20064457401f80721a7434d80912336007a005c09100320144005813500a601144fa8178808b019432a8053017201a401c807306c2292432a804514fe1b1c04883190996007c28f86a50b762a02034c03900ca195405c801f0a3e1934905400580721c6405a8701071a01cc02b8005034e06ac35882a7273d019602880f7001600ac03240538072014407b871900a60564032c039003201cc1b08091146200fc4f4405380720144048813508fa01b42658039012201cc1b08019079e28c418c88cd01ee1ae408e90fd122a27f430f86c710b5014601c807306c20144327864700a62dbc01c8645003e024428f80f5171e01b40534053807201cc00c801f0dce1914927851f0122191c326805301ea01340a2806d06c231fc022825319ba02b43f940538072024400f851f00a601b499588110f860ca41138061807201cc00f86e70e32103c0b74053807201cc1b08c2880a300e400f851f00fa0242022c03900e60d8400c8053007201cc1b08051003d001601c804d01161c641e78057008a01940f88069000a018407340738072201c01c80f7003201cc00f85350176030e08d8178817700e40398019028a007c05d8cad1ade1c6436586eb015613dc90985d301ca3a342508174817f362401c40bb9c1600e2039c039017601cc0fa838f0e3218cc08a895c81774f8401c4073817e037c03980bb12b902fe01c8719071e0f8c1f480bb00e6425400f843f017b48d401540bb82c600e205cc0390e3202d2058c15b007102b630f8168815735bc03a8eaa814f4e8c01c4073900e00e201ac0351bce00d40398fac814b0e241c58124814700e436486eb0df6404c2e18009089a184c07990d6804b000401a80248127049c4d3408b8126022a046cda700ee36a201ac03500ea37ba002c06919be001200cc019007100b60198321209a08540e78fc68033006420886cb0a6202342668add0a62007c0468363021900663658531003e0234340862d0b8602c437d86ff0e2e032420c85d7005a006204ec23902d65052046c0390a620274208862d0906007c2668419081617346ad802f276202343849315021a1bfc016409d807214c400f86d30246133467586e901921bec37e86ff1aae102c78e802d27c603b204ac8cf0d65022e04b806881130bec1c1837f04e20e4c2a7400b890a02240ad800a811300e429a874080f301e403a80351b6101e66d480731e21009e3698026806b10ec01a4077887200d203ac43d006901ce224803480e3148401a406b8c5200d2002c55b000901a62af800480cf154c002406188de001202bc171000901362b3800480971354002404781d2029a022c1eb00d1010e0a28ac680833c1c3738f0e8017002c4ef40398016019a013c31b0d65004678c825305ca4202007c6d1000e486419e8074801700e40058041001e0042005c00b004e004401c86d50056057c02340278022002c091800b004e025400593230022309c8418140804f004400581230022002c020831b25520e1c0c280948023002c2088060801702440058011004e011432a8043044e083c323813c808b19540218227041e51bc51f86d910d21eec09e915d065230d4566813500522b42021cb9500e5009e00580110072009c0228073147e089c10780b90279009e3798011001600e410786470086009c022c93f1572084c3c440278daa2f047664011801622dc1078011008a00a4013822700962b348ae8924808b083c01c823710d21eec022800b01ee1ad46478a3f02a2083c11b88670f8a22dc29192f526de04dc0988ad115ce0b5c955823f063208a402b80fe8023002c01c820f01ee08dc434802b041e1ad402688370022045c05c404d8f761bc4026404b841e0d9c09e8ec0808b083c35a823710d201144ec808a808b083c01c823710de20fc544800b01ee38b40258045005212fc6618b911989012e61b8c330c4630d2022c20f046e21bc41f83351c5a002c10780f70daa05141b48eaf05c243f445786211461002e01c80410016003e18d85c3001e0872005c04125520c6c39480450016009c02586a7047a105c4a7400b8daa09c40f6800b10d21eec113814d0295012e36a8071004d011601c804100560c6c954938d0e5200a4140816d008a009a023c041071e00e4015831b014e1f6461740418daa00e44ea871d00821954023806b014a15949304047808200e4492804b13aa191c0238ad518fa4dbc061404b808200e44ea800b10e61f7c07b864727f62464023c64d0c8e1b5438e89d50016219c7eb83c7005200146728cd70aee41dc8d784c10cb236044e9803480832de456b89d5001621a43dd80f70d6a267c03b40398082105401c8047133e010407b86b5009621a43dd8077906e013634e86f3176648bc760404b841e002c36c86dd081e1a4c03b404780823f944ea800b10d2083c05680411fca27540058869017a00e401486b5130624940238c8f1a0101060268079001e0104026803901ee012c701808e80f300e44d0804d00d7002c4348027044e04fa026c0410ac227547f68027210627542c480788083009c113803901ee2b64020806b0c9a013499b8bc2809b1934026406b985a02ec672404d841e0312025c00b10d2) (ReplayFast.packedGroup 6 0x293a00dd0a500b2054a008c00b02360314051400b800a044c00580bf0042006c0088000804303dc00a800b017e00143cd8011014e0094459840902be10d200dc08f023e046c09c8cd4802b4244002400b803202fc00a813f018604fc035800501f6051428f800b1d5a024c029816d0122046c52780f500ba012c6c34015817e05140708989026e3a0a009c1430121001608c86fb0dfe004c00a800502aa0212002c013002a3c640ae80bf003202e409f8021003601c42e980050046021c0b880771f0d00162fe800504a5008e024802c8037004c05c80151e32006c62a90bf17e1006e0ae8013002a0d047da80b91f16006c01180b10cba4562011c0b900263e2c0ae801506823ed401086b7003619f417f866115da008c5774021803202fc544813f0235005609f8155002a004c00c800504a1005608c86ff00260b7ca234013827e32b4009815d0ba6043a009c13f023200540af8155002500560af80148037057403680bf00b5005e09d8f86802b041c801804902c1004e0098deb00ea1e647d4401382d601dc3cc8de6800b004c0028037002a10d407280e301d2057c00b8021010200bc02280b300ca00e47c54015802600842e38033005e03e402981630df61bfc69685d70446183c10b837d0dfe073c08b4013800a005c01085c7006e00bc07e88cf002a044437d8d2d0d66004c00d8c81095a26ac1af4013802a03f408886fb1a5a008401b802f119e00142e38013004d00560108037005e233c07e80050b8e014c21a80e30026086c0134013800a008401b8435180e004c07180fd002e00cc1c98d25008e005402581270dea02bc040814701ce02cc04e809116f2090c067402781fa0d7c28586b2802b011c015401381fe16b42b6816e800b004c05c8005002e0084040802701ee005403b8ac2804f001400980b90042005c04085d3004d004e0028017004202042e38037006600bc63f8ac900a6004c467822504fa03ac013c04d01ed001600b802101022f6c3298d2d00a6004c019804702ca05240028151011900160198021002e02045ed86531a5a014c009804702ca052412580eb0426043406b87050296038400240138042005c0408051004e0b9403386ff01fe053401b8021005e2324019894f01f62fdc692888500260102033c01700420204028802717b600cc84c814902d20194600808c80a32f6c329839300ce005c0108081006e00cc37f80ff120a03641118149021a023201cc16b1bb5009e013816b00ee37ca013cdf500ea3eea00bc0170042020a00bc019004e17442e98bdb00e6034c01b8051086a005c019810b00f2271c2448129011a04343838005807202440028137045a0be408d81791d15023606180aa80e7009c08185d30ba202e41c4944a805b05ac03b8de6804f009c00c8bda804f01cc01980210ca631fc017894f01a2059445c803711921bfc01681590096009a03cc029015202e4085405180a6014201cc619011a05ac03a803880cf019408c405181a603440288675003501460328114802f034c2da803701a6005c21a805300a1016e08d8aa280a300dc0698017206210d4019802f004201cc30786fb1a59005e082810100a203ec08880190dfa1bec1828bdb1a5a005c246405180b6034c00c85d1004200bc019894f17b6040401b80fb1476019c46786b301c2014402540678066069202dc05301a6034408280190ba2174c010802f0066253c5ed8101021200dc07f90170ad616b41968037005e0084033805b01fa025202dc25500ca043a026c04d1a99005e1fa805b012e174c2e7801901f601840b392930222239c56482190172012c1968bab024601e400b81370122024c308811b1ec9016637e86ff00b1001600280a4812700140904041800a024a01cc04100710236046803882e300144cd403b807600e20b7c00503f105960b2803882db001458440dd81ba00e20b4c00523fd058e3408038816700140594125800a0492050c0a1007103be077803882c30014505415f800a247a0aed0370071056e002893482b300146734155960600e20a9c005114505463768038829f2ba401c414d800a38d20a5c00513d5050e00289a482831b6c01c413f991200e209ec0050f3904de0028678826700144544131800a3b22097cf23007104ae0028ece82533cfc01c4123800a4eaa08ec9b10071046698a8038822f00148a64115a02600e2089c537007104463748038821b1b8c01c40ff8e2e00e207ec6cd007103ee365803881f31b2401c40f3800a22fa078c00514b503b60028c5e81d7001418940e9800a0ec2073c0050401038600281fc81bf001452c40cf800a27c2066c00514bd032e0028a628193001453340c7800a2982062c631007102ee0028a448173001418640b58dce00e2058c00515e102b60028a1e814f1b8401c408b8dca00e2039d01f007101b6319803880d3461c01c4065800a0d8a030cceb007101561c480050b3e0212029c62d007101461969340808b00dc46482811a1500fe29a80388007000c01c401f807203dc001803f0c5a007c0478044809b01dc0d740458072415c5488a8b14f2055c32980550712288a01fc03919d6007e08d8a88801700e40028d891119001600c8005001629e405884bf1511002e01c865300e60d840028019149603dc04886b9014e01b437a803f1446018411393b90f86))) (q (ReplayFast.packedGroup 5 0x1d54056400f80260002006c6f30cb6215a005c3351d6d0026378865d009d000603080090002191c556400180320004004800b20ae03dc17f8a091dde04ac0148a850006023a005c019012228bc327800f14aa03dc003822d06360e2c006800b0111003e00c8a2f05f62a8c54890330056280a005c6f500ad002600c80090de20244000905701ee02cc05c800b02ee000c0358cad1bc2003c1218eef16da06d41cb86650236017a007cb7900130004004801920ae2a7c0078cc90052051407090fd027a1a14743400f91ca1bc44318731006203dc55282ff2545002600c86f120ae197432380f7000601ac5b640018012003c1c480f3019202ec07b831b01961974323803100060004063833500d632b47b8806304be3822007c019015a193c06486f120ae024443187b101ee08b40ad81570182001c14c80c7025a02641c5800f0179005e08d808f01d9005607f809e80130cac004400181ae0002009c10d0001004605a8000801f014c0008011011601a400c800100ca004c2e180150caa03bc014807b001d005600a802b0025005601f80108027004401f80e080230004032801101f2044407f80e10032006c4244011803203e408880ff01c2004437d8029025e08cc007401181f2044407f80e101f2044437d8164801703840a28007024a27a47438e810016099c73d400b9d0e2744740837104c239f2004c0650001001e0488287000e03dc00482f7028a02e469f80c08013001c07b809101921bc40604007802600044c4905700ca001c87e86f30c960244116831b00124d5441b800d0d461f5c37f910f0126058c28f930e801343f43799057023a01ac01e8712800f2624170905702ae22ba002c65b016d000605f80090002002c07e800500a6001c28193c08013000400593ef000f00040058053001200540038001006a18240084015802a000400b801d001600841a785c30016036c0024021801603f400280d50a06185a00ec001002a005c029800b01fa0d64645803b12761bec099843100f625e200bc00100a600540008017001603f41aa8004802f000400380050c12044c01a4015800a044c00580070002001400b8035002a0d2c28193ee802b005c00380150069005e0298000802b13dc0024007800a044c000800b01fa00140a785c300a6037437d807b06e23864003801d0e290046002851f00320514021811b01222a240bc807d0cf63aba000c001002a001408983351be2046c36b400181ee001400580fd000213dc281831b08010006002811300ea01bc01a85d10ba63cdc00b825b0172015400040078032001a005c0f7017e0044048800b01ba089c55180cd159e) (q (ReplayFast.packedGroup 3 0x3c07880710712033446b80df0c9a01fa006c0cf001303dc002800d01221ae400780010c32195400182ff011e002493089ff0ae62a02006c019012203dc00285d90d7205dc00f813500021864008814505fe00240068ea702623adc3308aac801b1ae4000861905fe00245568019001e1ae400f80010c320bfc004800300e22a7c37886610136027c66440098c8e0032002c0f70032001400380010c32024435c815b145e00245154005802628bc048801301ee08b4327800501221efc192869d2529001639880051559004e07b800f0cc21bc404886b90026000430c9099171e2db2009c0010c32198437880910d72) (ReplayFast.packedGroup 2 0x600240008053000a001c047801514fd001e0028aa90de2024407b80c705fe000400886b91452193c003856d014100260008053000a046c54e40078032001a002c005001600a400180090282005a005c00d0032024400480f1026a00040088005000617640a2800f00161984064400f8032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37041 : (runProg 6 (evenMask 217) (s37041,get4 s37041 0) p37041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h64 h76 h84 h90 h93 h98 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z809 u76 76),(R (R Z4749 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1703 65),(R (R Z5399 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z6868,Z2652,Z2652⟩⟩,⟨⟨(R Z190 u84 84),Z3877,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1054 93),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1949 u34 34) u46 46),(R Z5637 u127 127),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u56 Z2885 56),Z7071,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4119 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1201 56),(R (R Z5076 u84 84) u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u107 Z2223 107),(R (R Z5785 u117 117) u127 127),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3207 126),Z7427,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4485,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5251,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2423 u43 43),Z6749,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3455,Z7667,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z4772 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u43 43),Z5454,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2674,Z6897,Z2674,Z2674⟩⟩,⟨⟨Z270,Z3967,Z270,Z270⟩,⟨Z1108,(R (R Z4887 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z5670,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z7116,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4201,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5128 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2253,(R Z5852 u127 127),Z2253,Z2253⟩,⟨Z3319,Z7501,Z3319,Z3319⟩⟩,⟨⟨Z695,(R Z4550 u127 127),Z695,Z695⟩,⟨Z1578,Z5290,Z1578,Z1578⟩,⟨Z2481,Z6779,Z2481,Z2481⟩,⟨Z3506,Z7732,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3792,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R (R (R Z4797 u12 12) u76 76) u90 90),Z935,Z935⟩,⟨Z1827,(R Z5487 u127 127),Z1827,Z1827⟩,⟨Z2743,Z6942,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4002 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,Z4926,Z1129,Z1129⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5710,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u57 Z3022 57),Z7195,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4306 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1372,(R (R Z5168 u84 84) u117 117),Z1372,Z1372⟩,⟨Z2295,(R Z6131 u28 28),Z2295,Z2295⟩,⟨Z3357,Z7563,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),(R Z4646 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1633,(R Z5325 u90 90),Z1633,Z1633⟩,⟨(R u57 Z2525 57),Z6804,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3569,Z7822,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3839,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,(R (R Z4833 u12 12) u76 76),Z977,Z977⟩,⟨(R Z1869 u104 104),Z5603,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u56 Z2830 56),(R Z6994 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4034 u12 12) u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5032 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u34 34) u46 46),(R Z5746 u127 127),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z3114,Z7295,Z3114,Z3114⟩⟩,⟨⟨Z599,Z4364,Z599,Z599⟩,⟨Z1427,(R (R Z5204 u90 90) u117 117),Z1427,Z1427⟩,⟨(R u126 Z2377 126),Z6729,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,Z7598,Z3415,Z3415⟩⟩,⟨⟨(R Z779 u12 12),(R Z4715 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1654,(R Z5365 u90 90),Z1654,Z1654⟩,⟨Z2629,Z6837,Z2629,Z2629⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 (R u98 Z1744 98) 114),(R Z5410 u90 90),(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨Z2658,Z6883,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R (R Z4861 u12 12) u76 76),Z1077,Z1077⟩,⟨(R u98 Z1968 98),(R (R Z5649 u117 117) u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u56 (R u40 Z2897 40) 56),Z7082,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4138 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R (R Z5083 u84 84) u90 90),Z1222,Z1222⟩,⟨(R u107 Z2228 107),Z5821,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3228,(R Z7449 u28 28),Z3228,Z3228⟩⟩,⟨⟨Z679,Z4508,Z679,Z679⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5258,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2429,Z6753,Z2429,Z2429⟩,⟨Z3470,(R Z7691 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,(R (R Z4779 u12 12) u76 76),Z866,Z866⟩,⟨(R u107 Z1793 107),(R Z5460 u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u56 Z2685 56),Z6910,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z288,(R (R Z3976 u12 12) u76 76),Z288,Z288⟩,⟨Z1114,(R (R (R Z4897 u12 12) u76 76) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5685,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z7126,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4239 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5138 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2264 u12 12) u43 43),(R (R Z5871 u117 117) u127 127),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3326,(R Z7512 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z702,(R Z4575 u117 117),Z702,Z702⟩,⟨(R u93 Z1582 93),Z5296,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2493,Z6786,Z2493,Z2493⟩,⟨Z3521,(R Z7750 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3806,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R (R Z4802 u12 12) u76 76),Z943,Z943⟩,⟨(R u40 Z1837 40),(R Z5493 u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u62 Z2780 62),Z6957,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4010 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z4955,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z5716 u127 127),Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z7220,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4310 u90 90) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1376,(R (R Z5174 u84 84) u117 117),Z1376,Z1376⟩,⟨(R Z2318 u46 46),Z6713,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3375,Z7577,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),(R Z4658 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1639,(R Z5344 u90 90),Z1639,Z1639⟩,⟨(R u121 Z2547 121),(R Z6808 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,Z7849,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,(R (R Z4838 u12 12) u76 76),Z986,Z986⟩,⟨Z1894,Z5610,Z1894,Z1894⟩,⟨Z2836,Z7016,Z2836,Z2836⟩⟩,⟨⟨Z334,(R (R Z4043 u12 12) u76 76),Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z5050 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u98 Z2164 98),Z5761,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3118 u122 122),Z7313,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u93 Z628 93),Z4427,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5212,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z6734,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,Z7616,Z3425,Z3425⟩⟩,⟨⟨(R Z784 u12 12),(R Z4732 u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1658,(R (R Z5372 u90 90) u127 127),Z1658,Z1658⟩,⟨Z2634,(R Z6842 u28 28),Z2634,Z2634⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3715,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u114 (R u98 Z1752 98) 114),(R (R Z5417 u90 90) u127 127),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨Z2662,Z6887,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),(R (R (R Z4867 u12 12) u76 76) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5656,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z2936 57),Z7089,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4175 u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u120 120),(R Z5090 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u107 Z2234 107),(R Z5833 u117 117),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3233 u64 64),Z7472,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z683,Z4524,Z683,Z683⟩,⟨(R u126 Z1546 126),Z5266,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2440 107),Z6760,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3488,(R Z7696 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u114 Z897 114),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u107 Z1805 107),Z5466,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2700,Z6925,Z2700,Z2700⟩⟩,⟨⟨Z295,(R (R Z3983 u12 12) u76 76),Z295,Z295⟩,⟨Z1119,(R Z4906 u84 84),Z1119,Z1119⟩,⟨(R Z2024 u104 104),(R Z5692 u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2963 121),Z7154,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z450,(R Z4262 u90 90),Z450,Z450⟩,⟨Z1358,(R Z5146 u84 84),Z1358,Z1358⟩,⟨(R u107 Z2271 107),Z5959,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3335,Z7518,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z707 7),Z4622,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u127 127),(R Z5308 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2503,Z6791,Z2503,Z2503⟩,⟨Z3531,(R Z7757 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4809 u12 12) u76 76) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u98 Z1848 98),(R (R Z5505 u117 117) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u62 Z2792 62),(R Z6972 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4019 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z4962 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5730,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),(R Z7253 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4322,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1384,(R (R Z5188 u84 84) u117 117),Z1384,Z1384⟩,⟨Z2330,Z6717,Z2330,Z2330⟩,⟨Z3382,Z7586,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),Z4667,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,(R Z5352 u90 90),Z1643,Z1643⟩,⟨(R u114 (R u98 Z2598 98) 114),Z6816,(R u114 (R u98 Z2598 98) 114),(R u114 (R u98 Z2598 98) 114)⟩,Z3611⟩⟩,⟨⟨⟨Z160,Z3863,Z160,Z160⟩,⟨Z1023,(R (R Z4844 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1919,(R Z5616 u127 127),Z1919,Z1919⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7054,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4056,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1187,(R Z5060 u84 84),Z1187,Z1187⟩,⟨(R u98 Z2180 98),(R Z5767 u127 127),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7346,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u93 Z635 93),Z4443,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1476 93),Z5237,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u126 Z2393 126),Z6739,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,Z7632,Z3441,Z3441⟩⟩,⟨⟨Z798,(R (R Z4738 u12 12) u76 76),Z798,Z798⟩,⟨(R u1 Z1675 1),(R (R Z5378 u90 90) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2643,(R Z6847 u28 28),Z2643,Z2643⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u114 (R u98 Z1758 98) 114),Z5444,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨Z2666,(R Z6891 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z247,Z3915,Z247,Z247⟩,⟨(R Z1102 u30 30),(R (R Z4881 u12 12) u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5662 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z7100,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4184 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z5119 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2239 107),Z5845,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3303 126),Z7494,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z689,Z4536,Z689,Z689⟩,⟨Z1563,(R Z5273 u117 117),Z1563,Z1563⟩,⟨Z2461,(R Z6769 u28 28),Z2461,Z2461⟩,⟨Z3500,Z7715,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z919,(R (R (R Z4791 u12 12) u76 76) u90 90),Z919,Z919⟩,⟨(R u40 Z1823 40),Z5481,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2731,Z6933,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3990 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,(R Z4916 u84 84),Z1125,Z1125⟩,⟨(R u40 Z2041 40),(R Z5703 u117 117),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7172,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4283 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1365 u28 28),(R Z5155 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2279,Z6001,Z2279,Z2279⟩,⟨Z3351,(R Z7527 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R Z4635 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5319 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6795,Z2507,Z2507⟩,⟨Z3563,Z7776,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3830,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z971,(R (R Z4827 u12 12) u76 76),Z971,Z971⟩,⟨(R u98 Z1858 98),(R Z5597 u127 127),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2825,(R Z6982 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4023 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z4998 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5736,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7274,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z531,Z4343,Z531,Z531⟩,⟨Z1390,(R Z5196 u90 90),Z1390,Z1390⟩,⟨(R Z2342 u125 125),(R Z6721 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,(R Z7593 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z754,(R Z4672 u127 127),Z754,Z754⟩,⟨Z1650,(R (R Z5359 u90 90) u117 117),Z1650,Z1650⟩,⟨Z2613,Z6822,Z2613,Z2613⟩,Z3616⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3873,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1047 u29 29),(R (R Z4849 u12 12) u76 76),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z1923 u117 117),Z5630,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7066,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4094,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1195 56),(R Z5066 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 Z2219 107),(R Z5773 u127 127),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7377,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z653,Z4462,Z653,Z653⟩,⟨(R u93 Z1487 93),Z5245,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2409,Z6745,Z2409,Z2409⟩,⟨Z3447,Z7641,Z3447,Z3447⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4743 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5392 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2647,Z6863,Z2647,Z2647⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5401 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z6870,Z2655,Z2655⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3878,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1060 93),(R (R Z4857 u12 12) u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u98 Z1955 98),(R Z5643 u117 117),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z7072 u28 28),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4127 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1202 56),(R (R Z5078 u84 84) u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u107 Z2224 107),(R Z5788 u127 127),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 Z3208 126),(R Z7434 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4487,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5254 u117 117),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2425,Z6750,Z2425,Z2425⟩,⟨Z3456,Z7672,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z4774 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z5456,Z1788,Z1788⟩,⟨Z2675,Z6898,Z2675,Z2675⟩⟩,⟨⟨Z271,(R Z3971 u127 127),Z271,Z271⟩,⟨Z1109,(R (R (R Z4888 u12 12) u76 76) u127 127),Z1109,Z1109⟩,⟨(R u7 Z1997 7),(R Z5671 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z7118 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4226,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5131 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2254,(R Z5864 u117 117),Z2254,Z2254⟩,⟨Z3321,(R Z7502 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z699,(R Z4551 u127 127),Z699,Z699⟩,⟨(R Z1579 u29 29),(R Z5291 u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2486,Z6780,Z2486,Z2486⟩,⟨Z3512,(R Z7734 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z938,Z938⟩,⟨Z1828,Z5489,Z1828,Z1828⟩,⟨Z2744,Z6948,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4004 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z4933 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2048 40),Z5712,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u57 Z3029 57),Z7204,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4307 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1373,(R Z5170 u84 84),Z1373,Z1373⟩,⟨Z2310,(R Z6409 u28 28),Z2310,Z2310⟩,⟨Z3359,Z7566,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),(R Z4647 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1634,(R (R Z5326 u90 90) u127 127),Z1634,Z1634⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6805,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3570,Z7827,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,(R (R (R Z4834 u12 12) u76 76) u117 117),Z980,Z980⟩,⟨Z1871,(R Z5604 u117 117),Z1871,Z1871⟩,⟨(R u56 Z2832 56),(R Z6997 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4035 u12 12) u76 76) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5034,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2159 u46 46),(R Z5748 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3115,Z7300,Z3115,Z3115⟩⟩,⟨⟨(R Z620 u29 29),(R Z4366 u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5206 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),Z6731,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3420,Z7612,Z3420,Z3420⟩⟩,⟨⟨(R Z780 u12 12),(R Z4716 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1655,(R Z5366 u90 90),Z1655,Z1655⟩,⟨Z2630,Z6838,Z2630,Z2630⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z819 1),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u114 (R u98 Z1746 98) 114),(R (R Z5411 u90 90) u127 127),(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨Z2659,Z6884,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R Z4863 u12 12) u76 76),Z1079,Z1079⟩,⟨(R u98 Z1969 98),(R Z5652 u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7084,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4146 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1229 u84 84),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2230 107),(R Z5822 u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3230,(R Z7451 u28 28),Z3230,Z3230⟩⟩,⟨⟨Z680,(R Z4510 u127 127),Z680,Z680⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5260,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2431,(R Z6754 u28 28),Z2431,Z2431⟩,⟨Z3471,(R Z7693 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3753,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z869,(R (R (R Z4780 u12 12) u76 76) u117 117),Z869,Z869⟩,⟨(R u107 Z1796 107),Z5462,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2686,Z6918,Z2686,Z2686⟩⟩,⟨⟨Z290,(R (R (R Z3978 u12 12) u76 76) u84 84),Z290,Z290⟩,⟨Z1115,(R (R (R Z4899 u12 12) u76 76) u117 117),Z1115,Z1115⟩,⟨(R u71 Z2021 71),(R Z5686 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R Z7130 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,Z4247,Z436,Z436⟩,⟨Z1341,(R Z5140 u84 84),Z1341,Z1341⟩,⟨(R (R Z2267 u12 12) u43 43),Z5953,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3327,Z7513,Z3327,Z3327⟩⟩,⟨⟨Z703,Z4582,Z703,Z703⟩,⟨Z1584,(R Z5297 u127 127),Z1584,Z1584⟩,⟨Z2499,Z6787,Z2499,Z2499⟩,⟨Z3524,(R Z7751 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3808,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z954,(R (R Z4803 u12 12) u76 76),Z954,Z954⟩,⟨Z1838,(R Z5499 u117 117),Z1838,Z1838⟩,⟨(R u62 Z2781 62),(R Z6961 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4011 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z4958,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z5725,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7238 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4311 u90 90) u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1378,(R Z5176 u84 84),Z1378,Z1378⟩,⟨(R Z2319 u46 46),Z6714,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3376,(R Z7578 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z740 71),(R Z4659 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,(R Z5345 u90 90),Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z6811,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,Z7851,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z989,(R (R Z4839 u12 12) u76 76),Z989,Z989⟩,⟨Z1899,Z5612,Z1899,Z1899⟩,⟨Z2838,Z7018,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4044 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R (R Z5053 u117 117) u127 127),Z1182,Z1182⟩,⟨(R u98 Z2171 98),Z5763,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z3119 u122 122),(R Z7322 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z629,Z4437,Z629,Z629⟩,⟨(R (R Z1445 u76 76) u84 84),Z5214,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2388 126),Z6735,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,Z7617,Z3427,Z3427⟩⟩,⟨⟨Z787,(R (R (R Z4733 u12 12) u76 76) u84 84),Z787,Z787⟩,⟨Z1659,(R Z5374 u90 90),Z1659,Z1659⟩,⟨Z2635,(R Z6844 u28 28),Z2635,Z2635⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 (R u98 Z1754 98) 114),Z5435,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨Z2663,Z6888,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z4876 u12 12) u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5658,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z2938 57),Z7093,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4176 u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5094 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2236 107),(R (R Z5834 u117 117) u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3234 u64 64),Z7484,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z685,Z4526,Z685,Z685⟩,⟨Z1553,(R Z5267 u127 127),Z1553,Z1553⟩,⟨(R Z2451 u127 127),Z6762,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3489,Z7698,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z909 114),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u107 Z1808 107),Z5468,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u114 Z2706 114),Z6926,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z296,(R (R Z3984 u12 12) u76 76),Z296,Z296⟩,⟨Z1121,(R Z4910 u84 84),Z1121,Z1121⟩,⟨(R u40 Z2031 40),(R Z5698 u117 117),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7156,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z457,(R Z4263 u90 90),Z457,Z457⟩,⟨Z1359,(R Z5150 u84 84),Z1359,Z1359⟩,⟨(R u107 Z2273 107),Z5961,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3337,Z7520,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),Z4623,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,(R (R Z5309 u117 117) u127 127),Z1606,Z1606⟩,⟨(R Z2504 u104 104),Z6792,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3534,(R Z7764 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R (R Z4811 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1852,(R Z5508 u127 127),Z1852,Z1852⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6976,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4020 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z4983,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z5731 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7255 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4327,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1387,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1387,Z1387⟩,⟨Z2332,Z6718,Z2332,Z2332⟩,⟨Z3384,(R Z7588 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),(R Z4669 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1644,(R Z5353 u90 90),Z1644,Z1644⟩,⟨(R u114 (R u98 Z2602 98) 114),Z6817,(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,Z3613⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3864,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1030,(R (R (R Z4845 u12 12) u76 76) u117 117),Z1030,Z1030⟩,⟨(R Z1920 u117 117),Z5625,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7055,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4058 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1189 56),(R Z5062 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2185 u122 122),Z5769,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7355 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u93 Z644 93),Z4450,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1481 93),Z5239,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u126 Z2394 126),Z6741,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,(R Z7633 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z799,(R (R Z4739 u12 12) u76 76),Z799,Z799⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5380 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2644,Z6849,Z2644,Z2644⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1760 98),Z5446,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u56 Z2671 56),Z6892,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z267,Z3923,Z267,Z267⟩,⟨Z1103,(R (R (R Z4882 u12 12) u76 76) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5664,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),Z7103,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4186 u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5120 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2240 107),(R Z5846 u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3306 126),Z7497,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z690,(R Z4538 u117 117),Z690,Z690⟩,⟨Z1571,(R Z5276 u127 127),Z1571,Z1571⟩,⟨(R u40 Z2463 40),Z6772,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3501,Z7716,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3786,Z35,Z35⟩,⟨Z922,(R (R (R Z4792 u12 12) u76 76) u90 90),Z922,Z922⟩,⟨(R u40 Z1824 40),Z5483,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2735,Z6934,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3997 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,(R (R Z4917 u84 84) u117 117),Z1126,Z1126⟩,⟨(R u56 (R u40 Z2042 40) 56),(R (R Z5704 u117 117) u127 127),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3018,Z7179,Z3018,Z3018⟩⟩,⟨⟨(R Z462 u12 12),(R Z4286 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1368,(R (R Z5156 u84 84) u127 127),Z1368,Z1368⟩,⟨Z2280,Z6029,Z2280,Z2280⟩,⟨Z3352,(R Z7529 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),Z4641,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5320 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6796 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,Z7778,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3833,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z973,(R (R Z4828 u12 12) u76 76),Z973,Z973⟩,⟨(R u98 Z1859 98),Z5598,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u56 Z2826 56),Z6985,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4024 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z5005,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z5737 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7276,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4350,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1391,(R Z5197 u90 90),Z1391,Z1391⟩,⟨(R Z2344 u125 125),Z6724,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3390,(R Z7594 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z758,(R Z4696 u117 117),Z758,Z758⟩,⟨Z1651,(R Z5361 u90 90),Z1651,Z1651⟩,⟨Z2619,(R Z6829 u28 28),Z2619,Z2619⟩,Z3617⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3874,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1049 u29 29),(R (R Z4851 u12 12) u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1924,Z5633,Z1924,Z1924⟩,⟨(R u56 (R u40 Z2881 40) 56),Z7068,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4104,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u56 Z1197 56),(R (R Z5069 u84 84) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2220 107),(R Z5779 u117 117),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3201 126),Z7404,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z654,(R Z4466 u127 127),Z654,Z654⟩,⟨(R u93 Z1490 93),Z5247,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2415,Z6746,Z2415,Z2415⟩,⟨Z3451,(R Z7648 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4744 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1698 65),(R (R Z5393 u90 90) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,Z6865,Z2648,Z2648⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R (R (R Z4751 u12 12) u76 76) u84 84),Z811,Z811⟩,⟨(R u114 (R u98 Z1741 98) 114),(R (R Z5402 u90 90) u127 127),(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨Z2656,Z6879,Z2656,Z2656⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3879,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1072 u117 117),(R (R (R Z4858 u12 12) u76 76) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u98 Z1956 98),(R Z5646 u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u56 (R u40 Z2890 40) 56),Z7078,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4130 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1203,(R (R Z5080 u84 84) u90 90),Z1203,Z1203⟩,⟨(R u107 Z2225 107),Z5818,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3209 126),Z7437,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4494,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5256,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2426 u43 43),Z6751,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3458,(R Z7688 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z859,(R (R Z4776 u12 12) u76 76),Z859,Z859⟩,⟨(R Z1790 u43 43),Z5457,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2683 56),Z6899,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z272,(R (R Z3974 u12 12) u76 76),Z272,Z272⟩,⟨Z1110,(R (R (R Z4894 u12 12) u76 76) u117 117),Z1110,Z1110⟩,⟨(R u71 Z2016 71),Z5680,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2948 57),Z7122,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4236,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5133 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2256,(R (R Z5865 u117 117) u127 127),Z2256,Z2256⟩,⟨Z3322,Z7508,Z3322,Z3322⟩⟩,⟨⟨Z700,(R Z4552 u127 127),Z700,Z700⟩,⟨(R u93 Z1580 93),Z5293,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2487,Z6782,Z2487,Z2487⟩,⟨Z3517,(R Z7739 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R (R Z4800 u12 12) u76 76),Z940,Z940⟩,⟨(R u40 Z1835 40),(R Z5490 u117 117),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2772,(R Z6949 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4006 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z4937 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5713 u117 117),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u57 Z3031 57),Z7208,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4308 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1374,(R (R Z5171 u84 84) u127 127),Z1374,Z1374⟩,⟨Z2313,(R Z6411 u28 28),Z2313,Z2313⟩,⟨Z3372,(R Z7568 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),Z4654,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,(R Z5340 u90 90),Z1637,Z1637⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6806,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3572,Z7828,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R (R Z4836 u12 12) u76 76),Z982,Z982⟩,⟨Z1879,(R Z5607 u127 127),Z1879,Z1879⟩,⟨(R u56 Z2833 56),(R Z6999 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4036 u12 12) u76 76) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z5038 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u34 34) u46 46),(R (R Z5749 u117 117) u127 127),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z3116,Z7303,Z3116,Z3116⟩⟩,⟨⟨Z621,(R Z4367 u127 127),Z621,Z621⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5207 u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),Z6732,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,Z7614,Z3422,Z3422⟩⟩,⟨⟨Z782,(R (R Z4719 u117 117) u127 127),Z782,Z782⟩,⟨Z1656,(R (R Z5369 u90 90) u117 117),Z1656,Z1656⟩,⟨Z2632,(R Z6839 u28 28),Z2632,Z2632⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1749 98),(R (R Z5413 u90 90) u117 117),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2660,Z6885,Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R (R (R Z4864 u12 12) u76 76) u117 117),Z1082,Z1082⟩,⟨(R Z1974 u104 104),Z5653,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2933 57),(R Z7085 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z387,(R Z4162 u84 84),Z387,Z387⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5086 u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2232 107),(R Z5828 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3231,Z7454,Z3231,Z3231⟩⟩,⟨⟨Z681,(R Z4511 u127 127),Z681,Z681⟩,⟨(R u126 Z1541 126),Z5261,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2432 107),Z6757,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3472,(R Z7694 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z875,(R (R Z4782 u12 12) u76 76),Z875,Z875⟩,⟨Z1797,(R Z5463 u127 127),Z1797,Z1797⟩,⟨(R u114 Z2694 114),Z6919,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z293,(R (R (R Z3979 u12 12) u76 76) u84 84),Z293,Z293⟩,⟨Z1116,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),Z1116,Z1116⟩,⟨(R u71 Z2022 71),(R Z5689 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z7135 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,Z4248,Z440,Z440⟩,⟨Z1352,(R Z5141 u84 84),Z1352,Z1352⟩,⟨(R u107 Z2269 107),Z5955,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3328,Z7515,Z3328,Z3328⟩⟩,⟨⟨Z704,Z4583,Z704,Z704⟩,⟨(R u93 Z1590 93),(R Z5303 u117 117),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2501 u104 104),Z6789,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3527,(R Z7752 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3809,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R (R Z4805 u12 12) u76 76),Z958,Z958⟩,⟨(R u98 Z1846 98),(R Z5502 u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6964,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4012 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z4959,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5727,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3048 121),Z7241,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,(R (R Z4312 u90 90) u127 127),Z493,Z493⟩,⟨Z1379,(R (R Z5177 u84 84) u127 127),Z1379,Z1379⟩,⟨(R Z2320 u46 46),Z6715,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3378,Z7581,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z742 71),Z4665,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,(R (R Z5348 u90 90) u117 117),Z1641,Z1641⟩,⟨(R u114 (R u98 Z2589 98) 114),Z6812,(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z992 u28 28),(R (R Z4841 u12 12) u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1902,(R Z5613 u117 117),Z1902,Z1902⟩,⟨Z2839,Z7024,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4046 u12 12) u76 76) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1183,(R (R Z5057 u84 84) u90 90),Z1183,Z1183⟩,⟨(R u98 Z2173 98),(R Z5764 u117 117),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R Z3120 u122 122),Z7325,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u93 Z631 93),Z4440,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5215,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z6737,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3428,Z7622,Z3428,Z3428⟩⟩,⟨⟨Z788,(R (R Z4734 u12 12) u76 76),Z788,Z788⟩,⟨(R u1 Z1672 1),(R Z5375 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R Z6845 u28 28),Z2640,Z2640⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 (R u98 Z1755 98) 114),Z5436,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z2664,Z6889,Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3895 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z4878 u12 12) u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5659 u117 117),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z2939 57),Z7096,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4182 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5095 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2237 107),(R Z5837 u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3235 u64 64),Z7490,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z686,Z4527,Z686,Z686⟩,⟨Z1560,Z5269,Z1560,Z1560⟩,⟨Z2454,Z6764,Z2454,Z2454⟩,⟨Z3491,Z7712,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1814,(R Z5469 u117 117),Z1814,Z1814⟩,⟨(R (R Z2717 u84 84) u120 120),Z6928,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z297,(R (R (R Z3986 u12 12) u76 76) u90 90),Z297,Z297⟩,⟨Z1123,(R Z4913 u84 84),Z1123,Z1123⟩,⟨(R u56 (R u40 Z2036 40) 56),Z5700,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7161,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z459,(R Z4266 u90 90),Z459,Z459⟩,⟨Z1361,(R Z5152 u84 84),Z1361,Z1361⟩,⟨(R u107 Z2274 107),Z5963,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3339,Z7521,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),Z4624,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z5315 u90 90),Z1614,Z1614⟩,⟨(R Z2505 u104 104),Z6793,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3547,(R Z7765 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3828,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z968 u84 84),(R (R (R Z4812 u12 12) u76 76) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1853,Z5587,Z1853,Z1853⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6978,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4021 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z4987 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5733,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3071,Z7262,Z3071,Z3071⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4338,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1388,(R (R Z5192 u84 84) u127 127),Z1388,Z1388⟩,⟨Z2334,Z6719,Z2334,Z2334⟩,⟨Z3385,(R Z7590 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),(R Z4670 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1646,(R Z5355 u90 90),Z1646,Z1646⟩,⟨(R u114 (R u98 Z2605 98) 114),Z6818,(R u114 (R u98 Z2605 98) 114),(R u114 (R u98 Z2605 98) 114)⟩,Z3614⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3866,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1044 u29 29),(R (R Z4847 u12 12) u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1921 u117 117),Z5627,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7056,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4079,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1191 56),(R Z5063 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u107 Z2216 107),(R Z5770 u117 117),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7360 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z647,Z4452,Z647,Z647⟩,⟨(R u93 Z1484 93),Z5240,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2401,Z6742,Z2401,Z2401⟩,⟨Z3445,Z7636,Z3445,Z3445⟩⟩,⟨⟨Z800,(R (R Z4740 u12 12) u76 76),Z800,Z800⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5381 u90 90) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2645,Z6852,Z2645,Z2645⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5447,Z1765,Z1765⟩,⟨(R u56 Z2672 56),Z6894,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z268,Z3931,Z268,Z268⟩,⟨Z1105,(R (R Z4884 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5665,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),Z7105,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4187 u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5125 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2241 107),(R Z5848 u117 117),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7499,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z692,(R Z4539 u117 117),Z692,Z692⟩,⟨(R Z1574 u29 29),Z5285,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u40 Z2472 40),Z6775,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3503,Z7728,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3787,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R (R (R Z4794 u12 12) u76 76) u90 90),Z924,Z924⟩,⟨(R u40 Z1825 40),(R Z5484 u117 117),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2740,Z6939,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3999 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,(R Z4919 u84 84),Z1127,Z1127⟩,⟨(R u40 Z2043 40),(R Z5707 u127 127),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u57 Z3019 57),Z7181,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z473,(R (R Z4298 u90 90) u117 117),Z473,Z473⟩,⟨Z1369,(R Z5165 u84 84),Z1369,Z1369⟩,⟨Z2285,Z6031,Z2285,Z2285⟩,⟨Z3353,Z7548,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),Z4643,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5322 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2521 57),Z6799,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3566,Z7780,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,⟨Z974,(R (R Z4830 u12 12) u76 76),Z974,Z974⟩,⟨(R u98 Z1860 98),Z5600,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u56 Z2827 56),Z6988,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4030 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z5007,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R Z5743 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7293,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4352,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1392,(R Z5200 u90 90),Z1392,Z1392⟩,⟨(R Z2345 u125 125),Z6725,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3412,(R Z7595 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z761,Z4704,Z761,Z761⟩,⟨Z1652,(R (R Z5362 u90 90) u127 127),Z1652,Z1652⟩,⟨Z2620,Z6832,Z2620,Z2620⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3875,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1050,(R (R Z4852 u12 12) u76 76),Z1050,Z1050⟩,⟨(R u40 Z1927 40),(R Z5634 u117 117),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u56 Z2882 56),Z7069,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4107 u117 117),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u56 Z1198 56),(R Z5071 u84 84),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u107 Z2221 107),(R Z5782 u127 127),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3202 126),(R Z7413 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z657,(R Z4467 u127 127),Z657,Z657⟩,⟨(R (R u93 Z1495 93) u125 125),Z5248,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2417,Z6747,Z2417,Z2417⟩,⟨Z3452,(R Z7650 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4746 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5395 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6866,Z2649,Z2649⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1743 98),(R (R Z5408 u90 90) u117 117),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2657,Z6880,Z2657,Z2657⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1076,(R (R Z4860 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u98 Z1957 98),(R Z5648 u117 117),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z7080,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4131 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,(R (R Z5081 u84 84) u90 90),Z1210,Z1210⟩,⟨(R u107 Z2226 107),(R Z5819 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),(R Z7446 u28 28),(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4496,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5257 u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u107 Z2428 107),Z6752,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3469,(R Z7690 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z4777 u12 12) u76 76),Z864,Z864⟩,⟨(R Z1791 u43 43),Z5459,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2684 56),Z6900,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z287,(R (R Z3975 u12 12) u76 76),Z287,Z287⟩,⟨Z1112,(R (R Z4896 u12 12) u76 76),Z1112,Z1112⟩,⟨(R u71 Z2018 71),(R Z5683 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z7124,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4237 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5134 u84 84) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2259,(R Z5868 u127 127),Z2259,Z2259⟩,⟨Z3323,Z7510,Z3323,Z3323⟩⟩,⟨⟨Z701,Z4562,Z701,Z701⟩,⟨(R u93 Z1581 93),(R Z5294 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2490,(R Z6783 u28 28),Z2490,Z2490⟩,⟨Z3519,(R Z7740 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3805,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z942,(R (R Z4801 u12 12) u76 76),Z942,Z942⟩,⟨(R u40 Z1836 40),Z5492,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6955,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4007 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z4954,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2052 40),Z5715,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z3033 57),(R Z7217 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4309 u90 90) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1375,(R Z5173 u84 84),Z1375,Z1375⟩,⟨(R Z2316 u46 46),Z6519,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3373,Z7571,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),Z4656,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,(R Z5341 u90 90),Z1638,Z1638⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6807,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3574,Z7830,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,(R (R (R Z4837 u12 12) u76 76) u127 127),Z983,Z983⟩,⟨Z1893,Z5609,Z1893,Z1893⟩,⟨(R u56 Z2834 56),Z7003,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4042 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5047 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z5752 u127 127),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z3117,Z7309,Z3117,Z3117⟩⟩,⟨⟨(R Z625 u29 29),Z4422,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5210,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2384 126),Z6733,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,Z7615,Z3424,Z3424⟩⟩,⟨⟨(R Z783 u12 12),(R Z4731 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1657,(R Z5371 u90 90),Z1657,Z1657⟩,⟨Z2633,(R Z6841 u28 28),Z2633,Z2633⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u114 (R u98 Z1750 98) 114),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨Z2661,Z6886,Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3884,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R (R Z4866 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1977,Z5655,Z1977,Z1977⟩,⟨(R u57 Z2935 57),Z7088,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4172 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2233 107),Z5830,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3232 u64 64),Z7470,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z682,Z4523,Z682,Z682⟩,⟨(R u126 Z1542 126),(R Z5264 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2438 107),Z6758,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3475,(R Z7695 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u50 50),(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u107 Z1799 107),Z5465,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u114 Z2695 114),Z6920,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z294,(R (R (R Z3980 u12 12) u76 76) u84 84),Z294,Z294⟩,⟨Z1118,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1118,Z1118⟩,⟨(R u71 Z2023 71),Z5691,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z7136 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z446,(R Z4251 u127 127),Z446,Z446⟩,⟨Z1355,(R (R Z5144 u84 84) u117 117),Z1355,Z1355⟩,⟨(R u107 Z2270 107),Z5957,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3333,Z7516,Z3333,Z3333⟩⟩,⟨⟨Z705,(R Z4587 u127 127),Z705,Z705⟩,⟨(R u93 Z1591 93),(R Z5306 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2502 u104 104),Z6790,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3528,(R Z7753 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3823,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z964 u84 84),(R (R Z4806 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1847 98),(R Z5504 u117 117),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6965,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4018 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z4961,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z5728 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7250 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4318,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1381,(R (R Z5183 u84 84) u117 117),Z1381,Z1381⟩,⟨Z2326,Z6716,Z2326,Z2326⟩,⟨Z3380,Z7584,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z745 71),Z4666,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1642,(R (R Z5351 u90 90) u127 127),Z1642,Z1642⟩,⟨(R u114 (R u98 Z2596 98) 114),Z6814,(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩,Z3609⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R Z996 u28 28),(R (R Z4842 u12 12) u76 76),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1908,Z5615,Z1908,Z1908⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7026,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,(R Z5058 u84 84),Z1184,Z1184⟩,⟨(R u98 Z2177 98),Z5766,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z3121 u122 122),Z7336,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z632,Z4442,Z632,Z632⟩,⟨(R u93 Z1475 93),(R Z5218 u117 117),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u126 Z2391 126),(R Z6738 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,Z7628,Z3430,Z3430⟩⟩,⟨⟨Z794,(R (R Z4736 u12 12) u76 76),Z794,Z794⟩,⟨(R u1 Z1674 1),(R Z5377 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2642,(R Z6846 u28 28),Z2642,Z2642⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 (R u98 Z1757 98) 114),Z5443,(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨Z2665,Z6890,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z4879 u12 12) u76 76) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5661,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z2940 57),(R Z7097 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4183 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,(R Z5097 u84 84),Z1235,Z1235⟩,⟨(R u107 Z2238 107),(R Z5843 u117 117),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3302 126),(R Z7491 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z687,Z4528,Z687,Z687⟩,⟨Z1562,Z5270,Z1562,Z1562⟩,⟨(R u40 Z2459 40),Z6768,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3498,Z7714,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R (R Z4789 u12 12) u76 76) u90 90),Z917,Z917⟩,⟨Z1818,(R Z5472 u127 127),Z1818,Z1818⟩,⟨Z2722,Z6932,Z2722,Z2722⟩⟩,⟨⟨Z298,(R (R (R Z3988 u12 12) u76 76) u90 90),Z298,Z298⟩,⟨Z1124,(R Z4914 u84 84),Z1124,Z1124⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5701 u127 127),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7169,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z460,(R Z4274 u90 90),Z460,Z460⟩,⟨(R Z1363 u28 28),(R (R Z5153 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2276 107),Z5977,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3341,(R Z7524 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R Z4633 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5316 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u104 104),Z6794,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3550,(R Z7768 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R (R Z4826 u12 12) u76 76),Z969,Z969⟩,⟨Z1854,(R Z5594 u117 117),Z1854,Z1854⟩,⟨(R u126 Z2818 126),Z6980,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4022 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z4991,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5734 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3092 u64 64),Z7272,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4342,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1389,(R Z5193 u90 90),Z1389,Z1389⟩,⟨Z2336,Z6720,Z2336,Z2336⟩,⟨Z3386,(R Z7591 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),(R Z4671 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,(R Z5356 u90 90),Z1649,Z1649⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6819 u28 28),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3615⟩⟩,⟨⟨⟨Z164,Z3868,Z164,Z164⟩,⟨Z1046,(R (R (R Z4848 u12 12) u76 76) u127 127),Z1046,Z1046⟩,⟨(R Z1922 u117 117),(R Z5628 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7064,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4091,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1193,(R Z5065 u84 84),Z1193,Z1193⟩,⟨(R u107 Z2217 107),Z5772,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u62 Z3181 62),Z7367,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z652,(R Z4455 u117 117),Z652,Z652⟩,⟨(R u93 Z1485 93),(R Z5243 u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2404,Z6744,Z2404,Z2404⟩,⟨Z3446,Z7639,Z3446,Z3446⟩⟩,⟨⟨Z804,(R (R Z4741 u12 12) u76 76),Z804,Z804⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5390 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2646,Z6855,Z2646,Z2646⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R Z4771 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,(R Z5453 u127 127),Z1771,Z1771⟩,⟨(R u56 Z2673 56),Z6895,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z269,Z3947,Z269,Z269⟩,⟨Z1106,(R (R (R Z4885 u12 12) u76 76) u117 117),Z1106,Z1106⟩,⟨(R u7 Z1995 7),(R Z5668 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z7112,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4191 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5127 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R (R Z5849 u117 117) u127 127),Z2242,Z2242⟩,⟨Z3318,Z7500,Z3318,Z3318⟩⟩,⟨⟨Z693,(R Z4540 u117 117),Z693,Z693⟩,⟨(R Z1577 u29 29),(R Z5288 u117 117),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6776,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3505,Z7729,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z926,Z926⟩,⟨Z1826,Z5486,Z1826,Z1826⟩,⟨Z2741,Z6940,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4000 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1128,Z4922,Z1128,Z1128⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5709,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u57 Z3020 57),Z7185,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,(R (R Z4299 u90 90) u117 117),Z484,Z484⟩,⟨Z1370,(R Z5167 u84 84),Z1370,Z1370⟩,⟨(R Z2294 u76 76),Z6127,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3355,Z7562,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),Z4644,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5323 u90 90) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z6802,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3568,Z7792,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R (R Z4831 u12 12) u76 76),Z976,Z976⟩,⟨Z1864,Z5601,Z1864,Z1864⟩,⟨(R u56 Z2829 56),Z6990,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4031 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5008 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z5745,Z2136,Z2136⟩,⟨Z3102,Z7294,Z3102,Z3102⟩⟩,⟨⟨(R Z540 u76 76),(R Z4355 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1393,(R Z5201 u90 90),Z1393,Z1393⟩,⟨(R Z2346 u125 125),Z6727,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3413,(R Z7596 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z774,(R Z4708 u127 127),Z774,Z774⟩,⟨Z1653,(R Z5363 u90 90),Z1653,Z1653⟩,⟨Z2623,Z6835,Z2623,Z2623⟩,Z3619⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3876,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1051 93),(R (R Z4854 u12 12) u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u40 Z1928 40),Z5636,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u56 (R u40 Z2884 40) 56),Z7070,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4115,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1200 56),(R (R Z5073 u84 84) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 Z2222 107),(R Z5784 u117 117),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3203 126),Z7416,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z663,Z4474,Z663,Z663⟩,⟨(R (R u93 Z1496 93) u125 125),Z5250,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2422 u43 43),Z6748,(R Z2422 u43 43),(R Z2422 u43 43)⟩,⟨Z3454,(R Z7651 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z808,(R (R (R Z4747 u12 12) u76 76) u117 117),Z808,Z808⟩,⟨(R u65 Z1701 65),(R Z5398 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z6867,Z2651,Z2651⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37041 ok37041)
